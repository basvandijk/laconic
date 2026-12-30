import IC.Import
import IC.PocketIC
import IC.Sha256

/-!
What is inside of a test. From here, tests need `TestM`, the type of functions for them, and `fail` and `replica`. All other words are in
`IC.Test.Basic` and `IC.Test.Commands`. The rest is what the library has to know during a test.

What tests do not use themselves is in the namespace `Internal`, so that `open IC.Test` brings only the words of tests.
-/

namespace IC.Test

namespace Internal
end Internal
open Internal

/-! ## What goes wrong -/

namespace Internal

/-- The name in a principal that `user` has made. -/
def nameOf? (principal : Principal) : Option String := do
  let bytes := principal.bytes
  guard (bytes.size == 29 && bytes.extract 24 28 == "user".toUTF8)
  String.fromUTF8? ⟨bytes.data.extract 0 24 |>.takeWhile (· != 0)⟩

/-- The text for somebody in a failure. At the end of the test, `withNames` replaces the principals of users by their names. -/
def nameOf (user : Principal) : String := if user == .anonymous then "the anonymous user" else user.toText

/-- A place in a file, which is named by its module: a compiled file must not depend on where the project is. -/
structure Place where
  module : String := ""
  line : Nat := 0
  deriving BEq, Inhabited

/-- The names and values of some variables. They are made into text only if a test fails. -/
abbrev Values := Unit → Array (String × String)

end Internal

/-- Why a test ends, or a part of it. -/
inductive Failure where
  /-- A check failed. `try` and `attempt` do not catch this. -/
  | check (place : Place) (text : String) (values : Values)
  /-- The test itself says so, with `fail`, or a word of this library does. `try` and `attempt` do not catch this either, but `expectFailure` does. -/
  | failed (text : String)
  /-- A call was rejected, for example because its method trapped. -/
  | rejected (method : String) (sender : Principal) (response : PocketIC.RejectResponse)
  /-- Something else has thrown an error, such as a file that is not there. -/
  | other (error : IO.Error)

namespace Internal

/-- What the nodes say if their responses differ is long, and does not say why that is so in a test. -/
def shortened (text : String) : String := match text.splitOn "Replicas had different responses. Details: " with
  | [before, _] => before ++ "Replicas had different responses. (Each gets another `date`, as from a real server: `transform` has to leave out what differs.)"
  | _ => text

/-- Why a call was rejected, and whether its method trapped. For a trap this is the message of the canister, without what the replica says
around it. -/
def explainReject (response : PocketIC.RejectResponse) : Bool × String := match (toString response).splitOn "Canister called `ic0.trap` with message: '" with
  | [_, text] => (true, shortened (if text.endsWith "'." then (text.dropEnd 2).toString else text))
  | _ => (false, shortened (toString response))

end Internal

instance : ToString Failure where
  toString
    | .check _ text _ => s!"{text} does not hold"
    | .failed text => text
    | .rejected method sender response => match explainReject response with
      | (true, text) => s!"`{method}` trapped, called by {nameOf sender}: {text}"
      | (false, text) => s!"the call of `{method}` by {nameOf sender} failed: {text}"
    | .other error => toString error

instance : Inhabited Failure := ⟨.other default⟩

/-! ## Canisters -/

/-- The code of a canister that tests can install, and its interface. `import_canister Counter from Main` declares one, which `deploy Counter` installs,
and also `Counter.wasm32` and `Counter.wasm64`. `Program.load` reads one from a directory. -/
structure Program where
  /-- What a failure calls the canister. -/
  name : String
  /-- The main module, if the canister is a part of this project. -/
  main? : Option String := none
  /-- Whether it has 64-bit addresses. Without a value the environment says so, with `WASM64=1`. -/
  wasm64? : Option Bool := none
  /-- If the canister is no part of this project: the module that imports it, and the path of its code from the folder of that. Without a module it is
  the path from the current folder. -/
  file : String × String := default
  /-- If it is no part of this project: the path of its `.did` file, and a hash of all that belongs to that. -/
  description? : Option (String × Nat) := none
  /-- The text of its `.did` file. -/
  did : String := ""
  /-- The files that this imports, by their names. -/
  files : List (String × String) := []
  deriving Inhabited

namespace Internal

/-- The text of a `.did` file, the files that it imports, and a hash of all that. -/
def describe (file : System.FilePath) : IO (String × List (String × String) × Nat) := do
  let (text, files) ← Import.readFiles file
  return (text, files, (hash (text, files)).toNat)

/-- Do canisters have 64-bit addresses, unless a test wants something else? -/
initialize wasm64 : Bool ← return (← IO.getEnv "WASM64") == some "1"

/-- By this the runner finds the code: what Lake has to build, or a file. -/
def _root_.IC.Test.Program.key (program : Program) : String := match program.main? with
  | some main => s!"+{main}:{if program.wasm64?.getD wasm64 then "canister64" else "canister"}"
  | none => s!"{program.file.1} {program.file.2}"

/-- A canister that a test has made. -/
structure Installed where
  program : Program
  id : Principal
  /-- Who has installed it. -/
  installer : PocketIC.Sender

/-! ## What the library knows during a test -/

/-- The step of a test that runs: where it is, how it is written, and the variables in it. -/
structure Here where
  place : Place := {}
  text : String := ""
  values : Values := fun _ => #[]
  /-- Its number, if it is a check. -/
  check? : Option Nat := none

/-- A message that a test has submitted. -/
structure Submitted where
  /-- The step that did it. -/
  here : Here
  /-- Looks for the answer and keeps it. Is there one? -/
  look : IO Bool
  /-- What is wrong at the end of the test, if anything is. -/
  complaint? : IO (Option String)

/-- What the runner gives to a test, and what it can see afterwards. -/
structure Env where
  /-- Where the code of a canister is. -/
  codeOf : Program → IO System.FilePath
  /-- The file of a module. -/
  sourceOf : String → BaseIO String
  /-- The instance that the test uses, made when it is needed first. -/
  pic : IO PocketIC
  /-- The same, if it has been made. -/
  pic? : IO (Option PocketIC)
  /-- Whom `as` has named. -/
  sender? : Option PocketIC.Sender := none
  canisters : IO.Ref (Array Installed)
  /-- The port of its HTTP gateway, if it has one. -/
  gateway? : IO.Ref (Option UInt16)
  /-- What a browser has got last. -/
  page? : IO.Ref (Option PocketIC.Http.Response)
  /-- Whether the clock has moved since the last round. -/
  moved : IO.Ref Bool
  /-- All messages that were submitted. -/
  submitted : IO.Ref (Array Submitted)
  /-- Those of them that had no answer when somebody last looked, by their numbers. -/
  waiting : IO.Ref (Array (Nat × Submitted))
  /-- The texts of all rejections that it has seen, and what it has read of the logs of canisters. -/
  seen : IO.Ref (Array String)
  /-- What the steps have come to: a name, the time it took, and why it failed. -/
  steps : IO.Ref (Array (String × Nat × Option String))
  here : IO.Ref Here
  /-- How many checks there have been. -/
  checks : IO.Ref Nat
  /-- The test's own checks that it has not come to yet: their numbers and lines. -/
  ahead : IO.Ref (List (Nat × Nat))

end Internal

/-! ## The monad -/

/-- What a test does. Functions for tests have a result of this type too:

    def Counter.addTwice (counter : Counter) (n : Nat) : TestM Nat := do
      counter.add n
      counter.add n

It is `EIO Failure` with an instance of the Internet Computer, and all of `IO` can be used in it. -/
-- It is not an abbreviation: then the messages of Lean would show what is inside.
structure TestM (α : Type) where
  /-- Runs it. This is for the runner. -/
  runIn : Env → EIO Failure α

namespace TestM

/-- One step after another. The compiler does not write this out at each line, or it would take ever longer for longer tests. -/
@[noinline] protected def bind (x : TestM α) (f : α → TestM β) : TestM β := ⟨fun env => do (f (← x.runIn env)).runIn env⟩
instance : Monad TestM where
  pure a := ⟨fun _ => pure a⟩
  bind := TestM.bind
/-- `try` catches calls that were rejected, and errors of `IO`, but no failed checks. -/
instance : MonadExceptOf Failure TestM where
  throw e := ⟨fun _ => throw e⟩
  tryCatch x handle := ⟨fun env => try x.runIn env catch
    | e@(.rejected ..) | e@(.other _) => (handle e).runIn env
    | e => throw e⟩
instance : MonadFinally TestM where
  tryFinally' x f := ⟨fun env => do
    let result ← (x.runIn env).toBaseIO
    let here ← env.here.get
    let after ← ((f result.toOption).runIn env).toBaseIO
    match result with
    | .ok a => return (a, ← EIO.ofExcept after)
    -- What is shown is where it has failed first, and not what came of that while the test cleaned up.
    | .error e => env.here.set here; throw e⟩
instance : MonadReaderOf Env TestM := ⟨⟨pure⟩⟩
instance : MonadWithReaderOf Env TestM := ⟨fun change x => ⟨fun env => x.runIn (change env)⟩⟩
instance : MonadLift (EIO Failure) TestM := ⟨fun act => ⟨fun _ => act⟩⟩
instance : MonadLift IO TestM := ⟨fun act => ⟨fun _ => act.toEIO .other⟩⟩
/-- A function whose errors are texts is a step too: `let price ← parsePrice "5"`. If there is an error, the test fails with it. -/
instance : MonadLift (Except String) TestM := ⟨fun result => ⟨fun _ => match result with
  | .ok a => pure a
  | .error text => throw (.other (.userError text))⟩⟩
instance : Inhabited (TestM α) := ⟨throw default⟩

/-- A loop runs in `EIO`. Otherwise each round would be a part of the one before it, and after some 100,000 of them the stack would be full. -/
instance (priority := high) [ForIn (EIO Failure) ρ α] : ForIn TestM ρ α where
  forIn xs init f := ⟨fun env => forIn xs init fun a b => (f a b).runIn env⟩
instance (priority := high) {d : Membership α ρ} [ForIn' (EIO Failure) ρ α d] : ForIn' TestM ρ α d where
  forIn' xs init f := ⟨fun env => forIn' xs init fun a h b => (f a h b).runIn env⟩

/-- What comes of it, or why it failed. -/
def outcome (act : TestM α) : TestM (Except Failure α) := ⟨fun env => (act.runIn env).toBaseIO⟩

end TestM

/-- Ends the test, which has failed. -/
def fail (message : String) : TestM α := throw (.failed message)

/-- The Internet Computer of this test, for what this library has no word for, such as `(← replica).post`. The client `IC.PocketIC` says what it can do.
What is submitted with it is no concern of this library, so its answer can get lost, and nobody asks for it. -/
def replica : TestM PocketIC := do (← read).pic

namespace Internal

/-- What `test` puts before each step. -/
def atStep (here : Here) : TestM Unit := do
  (← read).here.set here
  if let some check := here.check? then (← read).ahead.modify (·.filter (·.1 != check))

/-! ## Rounds

By the clock of the instance, which a test can move by days, PocketIC forgets a message that had no round five minutes after it was sent, and an answer
five minutes after it came. So before the clock moves there is a round for what has been submitted, and this looks for all answers that are there. -/

/-- Looks for the answers of these messages, and keeps those that it finds. -/
private def lookFor (messages : Array (Nat × Submitted)) : TestM Unit := do
  let answered ← messages.filterMapM fun (number, message) => return if ← message.look then some number else none
  unless answered.isEmpty do (← read).waiting.modify (·.filter fun (number, _) => !answered.contains number)

/-- One round. All rounds of the library are made with this, except for those that PocketIC makes itself while it waits for an answer. -/
def round : TestM Unit := do
  (← replica).tick
  (← read).moved.set false

/-- Moves the clock, when the messages have had a round, and their answers are safe. -/
def moveClock (move : PocketIC → IO Unit) : TestM Unit := do
  let env ← read
  unless (← env.waiting.get).isEmpty do
    round
    lookFor (← env.waiting.get)
  move (← replica)
  env.moved.set true

/-- The Internet Computer as it is now. If the clock has moved since the last round, the canisters do not know it yet, and a query would see the old
time. So then there is a round first. -/
def settled : TestM PocketIC := do
  if ← (← read).moved.get then round
  replica

/-- After 100 rounds PocketIC gives up. This says so in the words of a test. -/
private def orNoAnswer (method : String) (act : TestM α) : TestM α := do
  match ← act.outcome with
  | .ok a => return a
  | .error (.other e) =>
    unless (toString e).contains "after 100 rounds" do throw (.other e)
    fail s!"`{method}` has given no answer after 100 rounds"
  | .error e => throw e

/-- Waits for the answer to a message that has none yet. PocketIC makes the rounds that this needs. -/
def waitFor (method : String) (message : PocketIC.Message α) : TestM (Except PocketIC.RejectResponse α) := do
  let answer ← orNoAnswer method ((← replica).tryAwait message)
  (← read).moved.set false
  return answer

/-! ## Running a test -/

/-- What `test` makes of a test. -/
structure TestCase where
  config : PocketIC.Config := {}
  run : TestM Unit
  /-- The numbers and lines of its checks. -/
  checks : List (Nat × Nat) := []

/-- What the runner knows about a test before anything runs: this is read from the compiled file. -/
structure TestInfo where
  /-- The definition. -/
  decl : Lean.Name
  name : String
  line : Nat
  /-- The canisters that it uses. -/
  programs : Array Program
  deriving Inhabited

/-- What has become of a test. -/
structure Outcome where
  milliseconds : Nat
  failure? : Option String
  /-- Names, times in milliseconds, and why they failed. -/
  steps : Array (String × Nat × Option String)
  /-- How many checks there were. -/
  checks : Nat
  /-- The lines of the checks that it never came to, such as those in a loop over nothing. -/
  missed : List Nat
  /-- What went wrong in canisters without a failure of the test. -/
  traps : Array String
  output : String

/-- What a failure calls these canisters. The second one with the same name gets the number 2. -/
private def namesOf (canisters : Array Installed) : Array String := canisters.mapIdx fun i { program := { name, .. }, .. } =>
  let before := ((canisters.extract 0 i).filter (·.program.name == name)).size
  if before == 0 then name else s!"{name} {before + 1}"

/-- Writes the names of users and canisters instead of their principals. -/
def withNames (canisters : Array Installed) (text : String) : String := Id.run do
  let mut text := text
  for ({ id, .. }, name) in canisters.zip (namesOf canisters) do
    -- `Repr` writes a principal as `principal! "…"`.
    text := (text.replace s!"principal! \"{id}\"" name).replace id.toText name
  -- What is left are principals of users: 63 characters, in groups of five.
  let mut result := ""
  let mut word := ""
  for c in text.toList ++ ['\n'] do
    if c.isLower || c.isDigit || c == '-' then word := word.push c
    else
      let name? := if word.length == 63 then Principal.ofText? word >>= nameOf? else none
      if let some name := name? then
        if result.endsWith "principal! \"" then result := (result.dropEnd 12).toString ++ "user \""
        result := result ++ name
      else result := result ++ word
      result := result.push c
      word := ""
  return (result.dropEnd 1).toString

/-- For a failure in which a text looks right because of that. -/
def namesInTexts : String := "(Names stand for principals here. In a text, `{alice}` writes the one of alice, as in `s!\"{alice} has paid\"`.)"

/-- The beginning of a text, up to this length, or all of it if it is no longer. A word that would be cut is left out, unless it is very long: a part
of a principal could not be replaced by a name. -/
def beginning (text : String) (length : Nat) : String :=
  if text.length ≤ length then text else
  let part := (text.take length).toString
  let word := (part.takeEndWhile (!·.isWhitespace)).toString
  if word.length < 80 then ((part.dropEnd word.length).trimAsciiEnd).toString else part

/-- What a page says. If the gateway could not get one from the canister, it says at the end of a long text why that is so. -/
def textOf (page : PocketIC.Http.Response) : String :=
  let reason? := do (← (Lean.Json.parse page.text).toOption).getObjValAs? String "details" |>.toOption
  let text := (if page.status ≥ 400 then reason? else none).getD page.text
  s!"{beginning text.trimAscii.toString 1000}{if text.length > 1000 then s!" … ({text.length} characters)" else ""}"

/-- What the canisters have written, with their names. -/
private def linesOf (env : Env) (pic : PocketIC) : BaseIO (Array (String × Array String)) := do
  let canisters ← env.canisters.get
  (canisters.zip (namesOf canisters)).mapM fun ({ id, installer, .. }, name) => do
    let .ok (.ok answer) ← (pic.tryQuery (Management.fetchCanisterLogs { canister_id := id }) installer).toBaseIO | return (name, #[])
    return (name, answer.canister_log_records.map fun record => (String.fromUTF8? record.content).getD "")

/-- What often says why something failed: the requests that nobody has answered, a page that a browser could not show, and what the canisters have
written. -/
private def logsOf (env : Env) (failures : String) : BaseIO String := do
  let .ok (some pic) ← env.pic?.toBaseIO | return ""
  let mut text := ""
  if let .ok requests ← pic.outcalls.toBaseIO then unless requests.isEmpty do
    text := text ++ "\nnobody has answered these requests of canisters, which the test can do with `outcall`, after `submit`:"
    for request in requests do text := text ++ s!"\n  {request.method} {request.url}"
  if let some page ← env.page?.get then if page.status ≥ 400 && !failures.contains s!"status {page.status}: " then
    text := text ++ s!"\nthe last page had the status {page.status}: {(textOf page).replace "\n" "\n  "}"
  for (name, lines) in ← linesOf env pic do
    -- A trap that is the failure is there already, at the end of a line.
    let lines := (lines.map shortened).filter fun line => !(line.startsWith "[TRAP]" && (failures ++ "\n").contains s!"{line.drop 6}\n")
    let last := lines.extract (lines.size - 20)
    let which := if last.size < lines.size then s!", the last {last.size} of {lines.size} lines" else ""
    unless lines.isEmpty do text := text ++ s!"\nthe logs of {name}{which}:\n  {("\n".intercalate last.toList).replace "\n" "\n  "}"
  return text

/-- The traps in canisters that the test does not know of: no call was rejected with this text, and it has not looked at the logs. Mostly it was
a timer. -/
private def silentTraps (env : Env) : BaseIO (Array String) := do
  let .ok (some pic) ← env.pic?.toBaseIO | return #[]
  let seen := "\n".intercalate (← env.seen.get).toList
  let mut found := #[]
  for (name, lines) in ← linesOf env pic do for line in lines do
    let text := (line.drop 8).toString
    if line.startsWith "[TRAP]: " && !seen.contains text then
      let text := shortened ((text.splitOn "\n").headD "")
      found := found.push s!"{name} has trapped, and the test has not seen it: {beginning text 300}{if text.length > 300 then " …" else ""}"
  return found.toList.eraseDups.toArray

private def explained (env : Env) (e : Failure) : BaseIO String := do
  let here ← env.here.get
  let (place, text, values) := match e with
    | .check place text values => (place, "check " ++ text, values ())
    | _ => (here.place, here.text, #[])
  let more := (here.values ()).filter fun (name, _) => !values.any (·.1 == name)
  let canisters ← env.canisters.get
  -- The check does not mention these itself, so their beginning has to do.
  let more := more.map fun (name, value) =>
    let value := withNames canisters value
    (name, if value.length ≤ 300 then value else s!"{beginning value 300} … ({value.length} characters)")
  let values := values ++ more
  let width := values.foldl (fun width (name, _) => max width name.length) 0
  let mut lines := #[s!"{← env.sourceOf place.module}:{place.line}: {text}"]
  if e matches .check .. then
    if here.place.module != place.module || here.place.line > place.line then
      lines := lines.push s!"called at {← env.sourceOf here.place.module}:{here.place.line}: {here.text}"
  else lines := lines.push (toString e)
  if let ("left", left) :: ("right", right) :: _ := values.toList then
    if left != right && withNames canisters left == withNames canisters right then lines := lines.push namesInTexts
  for (name, value) in values do
    let indent := "\n" ++ "".pushn ' ' (width + 4)
    lines := lines.push s!"  {name}:{"".pushn ' ' (width - name.length)} {value.replace "\n" indent}"
  return "\n".intercalate lines.toList

/-- What is wrong at the end of the test with messages that it has submitted, and whose answers it has not asked for. Those that have none yet get up to
100 rounds for that. -/
private def complaints : TestM (Array String) := do
  let env ← read
  for _ in [0:100] do
    lookFor (← env.waiting.get)
    if (← env.waiting.get).isEmpty then break
    round
  (← env.submitted.get).filterMapM fun { here := { place, text, .. }, complaint?, .. } => do
    let some complaint ← complaint? | return none
    return some s!"{← env.sourceOf place.module}:{place.line}: {text}\n{complaint}"

/-- A thing that is made when it is needed first, and the same thing if it has been made. -/
private def lazily (make : IO α) : BaseIO (IO α × IO (Option α)) := do
  let made ← Std.Mutex.new (none : Option α)
  return (made.atomically do
    if let some a ← get then return a
    let a ← make
    set (some a)
    return a, made.atomically get)

/-- What `act` prints, in pieces, each with whether it went to the standard output for errors. That is where Lean writes panics. -/
def withPieces (act : BaseIO α) : BaseIO (Array (Bool × ByteArray) × α) := do
  let pieces ← IO.mkRef #[]
  let stream (isError : Bool) : IO.FS.Stream := {
    flush := return
    read := fun _ => return .empty
    getLine := return ""
    isTty := return false
    write := fun bytes => pieces.modify (·.push (isError, bytes))
    putStr := fun text => pieces.modify (·.push (isError, text.toUTF8)) }
  let a ← IO.withStdin (stream false) <| IO.withStdout (stream false) <| IO.withStderr (stream true) act
  return (← pieces.get, a)

/-- Pieces as one text, with a character for each byte if that is none. -/
def joined (pieces : Array (Bool × ByteArray)) : String :=
  let bytes := pieces.foldl (· ++ ·.2) .empty
  (String.fromUTF8? bytes).getD (bytes.foldl (·.push <| Char.ofNat ·.toNat) "")

/-- A failure with its place, and with the values of the variables there. A value that cannot be calculated is not another failure. -/
def explain (env : Env) (e : Failure) : BaseIO String := return (← withPieces (explained env e)).2

/-- The line of a panic in what a program has written. -/
def panicIn? (output : String) : Option String :=
  (output.splitOn "\n").find? fun line => line.contains "PANIC at " || line.contains "Error: index out of bounds"

/-- Runs a test. `limit` is in milliseconds, and `sourceOf` gives the file of a module. -/
def runOne (server : IO PocketIC.Server) (codeOf : Program → IO System.FilePath) (sourceOf : String → BaseIO String) (limit : Nat) (test : TestCase) :
    BaseIO Outcome := do
  let start ← IO.monoMsNow
  let whileWaiting (operation : String) : IO Unit := do
    if (← IO.monoMsNow) > start + limit then throw <| .userError s!"the test takes longer than {limit / 1000} s; it was at {operation}"
  let (pic, pic?) ← lazily do PocketIC.new (← server) test.config whileWaiting
  let env : Env := {
    codeOf, sourceOf, pic, pic?, canisters := ← IO.mkRef #[], gateway? := ← IO.mkRef none, page? := ← IO.mkRef none, moved := ← IO.mkRef false
    submitted := ← IO.mkRef #[], waiting := ← IO.mkRef #[], seen := ← IO.mkRef #[], steps := ← IO.mkRef #[], here := ← IO.mkRef {}
    checks := ← IO.mkRef 0, ahead := ← IO.mkRef test.checks }
  -- What a test prints comes with its result. A panic in Lean only prints something, and goes on.
  let (pieces, result) ← withPieces (test.run.runIn env).toBaseIO
  let panicked := panicIn? (joined (pieces.filter (·.1)))
  let steps ← env.steps.get
  let mut failures := steps.filterMap fun (name, _, failure?) => failure?.map fun text => s!"{name}: {text}"
  match result with
  | .error e => failures := failures.push (← explain env e)
  | .ok () => match ← (complaints.runIn env).toBaseIO with
    | .ok found => failures := failures ++ found
    | .error e => failures := failures.push (toString e)
  if let some message := panicked then failures := failures.push s!"in line {(← env.here.get).place.line} or before, a panic: {message}"
  let failure? ← if failures.isEmpty then pure none else
    let text := "\n".intercalate failures.toList
    -- The test may have used up its time. This needs some more, but an instance that has a panic gives no answer at all.
    let last := (← IO.monoMsNow) + 3000
    let pic? := return (← env.pic?).map ({ · with whileWaiting := fun _ => do if (← IO.monoMsNow) > last then throw (.userError "no logs") })
    let logs ← logsOf { env with pic? } text
    pure (some (withNames (← env.canisters.get) (text ++ logs)))
  let traps ← if failure?.isSome then pure #[] else silentTraps env
  -- The main process waits for only ten seconds more than the limit.
  if let .ok (some pic) ← pic?.toBaseIO then discard <| (pic.delete (limit := 5000)).toBaseIO
  return {
    milliseconds := (← IO.monoMsNow) - start, failure?, traps, checks := ← env.checks.get, missed := (← env.ahead.get).map (·.2)
    steps := steps.map fun (name, time, failure?) => (name, time, failure?.map fun _ => ""), output := if panicked.isSome then "" else joined pieces }

end Internal
end IC.Test

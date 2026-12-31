import Candid.Did.Check
import IC.Test.Interface
import IC.Test.Monad
import Std.Sync.Semaphore

/-!
The words that tests are written with. The commands `test` and `import_canister`, and `check`, are in `IC.Test.Commands`, and in `IC.Test.Monad`
there are `TestM`, the type of functions for tests, `fail`, which ends a test, and `replica`, the client for PocketIC. `open IC.Test` also brings
`Principal`, `seconds`, `minutes`, `hours` and `days` from `IC`.

    import_canister Counter from Main

    test "a visitor is counted once" do
      let counter ← deploy Counter
      check (← counter.add 5) == 5
      check (← counter.get) == 5

In a test, a call of a method is a message of a user. `as alice do …` says of whom. Without it, the message comes from the
anonymous user, who has no rights, while canisters are installed by a `developer`. So a test that forgets to say who
calls a method that not everybody may call fails.

Each test has an Internet Computer of its own. Canisters go on in rounds. A call that the test waits for makes those that it needs, and `tick`, `wait`
and `tickUntil` make others, for timers and for calls that nobody waits for. In a round only a nanosecond passes. `wait` and `advanceTime` move the clock
further.
-/

namespace IC.Test

export IC (Principal seconds minutes hours days)

open Internal

/-! ## Users -/

/-- Somebody with this name. A failure shows the name instead of the principal, unless it has more than 24 bytes. -/
def user (name : String) : Principal :=
  let bytes := name.toUTF8
  -- `nameOf?` reads the name again, if it is short enough to be there.
  let (bytes, kind) := if bytes.size ≤ 24 then (bytes ++ .mk (.replicate (24 - bytes.size) 0), "user") else ((sha256 bytes).extract 0 24, "hash")
  (Principal.ofBytes? (bytes ++ kind.toUTF8 ++ .mk #[2])).get!

/-- Who installs canisters, and so controls them, unless `as` says something else. -/
def developer : Principal := user "developer"

/-- All calls in `act` are those of this user:

    as alice do
      vault.deposit 5
      check (← vault.balance) == 5

`as alice (info := info) do …` attaches the same `info` to each of them, which `callerInfo` gives to the callee. -/
def as (user : Principal) (act : TestM α) (info : Option PocketIC.SenderInfo := none) : TestM α :=
  withReader ({ · with sender? := some { principal := user, info? := info } }) act

/-- Who sends the messages here: whom `as` has named, or the anonymous user. -/
def sender : TestM PocketIC.Sender := return (← read).sender?.getD .anonymous

/-- The canister as this test has installed it. -/
private def installed? (canister : Principal) : TestM (Option Installed) := do
  return (← (← read).canisters.get).find? (·.id == canister)

private def installerOf (canister : Principal) : TestM PocketIC.Sender := return ((← installed? canister).map (·.installer)).getD developer

/-- Who does what only a controller of this canister may do: whom `as` has named, or who has installed it. -/
private def controllerOf (canister : Principal) : TestM PocketIC.Sender := do
  if let some sender := (← read).sender? then return sender else installerOf canister

/-! ## Calls -/

private def outcome (method : String) (sender : PocketIC.Sender) (reply : Except PocketIC.RejectResponse α) : TestM α := do
  match reply with
  | .ok a => return a
  | .error e =>
    (← read).seen.modify (·.push e.rejectMessage)
    throw (.rejected method sender.principal e)

/-- The methods of the management canister that no user can call, by the interface specification. For most of them PocketIC only says that it cannot
decode Candid. -/
private def onlyForCanisters : List String :=
  ["canister_metadata", "create_canister", "deposit_cycles", "ecdsa_public_key", "flexible_http_request", "http_request", "node_metrics_history", "raw_rand",
    "schnorr_public_key", "sign_with_ecdsa", "sign_with_schnorr", "subnet_info", "subnet_metrics", "vetkd_derive_key", "vetkd_public_key"]

/-- Fails if a user cannot make this call. -/
private def checkCallable (call : Call α) : TestM Unit := do
  if call.callee == .managementCanister then
    if call.method == "list_canisters" then fail "PocketIC does not offer `list_canisters` of the management canister"
    if onlyForCanisters.contains call.method then
      let instead := if call.method == "create_canister" then ". `deploy` makes a canister" else ""
      fail s!"only canisters can call `{call.method}` of the management canister, and a test calls it as a user{instead}"
  match ← call.cycles.toBaseIO with
  | .ok 0 => return
  | .ok _ => fail s!"only canisters can send cycles, and a test calls `{call.method}` as a user"
  | .error e => fail e

/-- Sends a message to a canister and waits for its answer. A method that is a query by its interface is called as one. -/
def Internal.run (call : Call α) : TestM α := do
  checkCallable call
  let sender ← sender
  if call.isQuery then return ← outcome call.method sender (← (← settled).tryQuery call sender)
  let pic ← replica
  outcome call.method sender <| ← match ← pic.trySubmit call sender with
    | .ok message => waitFor call.method message
    | .error e => pure (.error e)

/-- The same message as an update call, if its method is a query. -/
def _root_.IC.Call.asUpdate (call : Call α) : Call α := { call with isQuery := false }

/-- Calls of methods are steps of a test: `let sum ← counter.add 5` waits for the answer, and the test fails if the call is rejected. -/
instance : MonadLift Call TestM := ⟨run⟩

namespace Internal

/-- A value as a failure shows it: at most 2000 characters. -/
def shown [Repr α] (a : α) : String :=
  let text := (repr a).pretty 100
  if text.length ≤ 2000 then text else s!"{beginning text 2000} … ({text.length} characters)"

/-- What a failure shows of a variable. The type of a variable is often not known when Lean comes to a step, so this is a class. -/
class Shown (α : Type u) where
  text? : α → Option String
instance (priority := low) : Shown α := ⟨fun _ => none⟩
instance [Repr α] : Shown α := ⟨fun a => some (shown a)⟩
instance (priority := high) : Shown PocketIC.RejectResponse := ⟨fun response => match explainReject response with
  | (true, text) => some s!"trapped: {text}"
  | (false, text) => some text⟩

instance (priority := high) : Shown PocketIC.Http.Response := ⟨fun page => some s!"status {page.status}: {textOf page}"⟩

/-- Lean has none for a part of a text, such as `trimAscii` gives. -/
instance : Repr String.Slice := ⟨fun text => reprPrec text.toString⟩
open scoped IC in
/-- Bytes are shown as `hex! "00ff"`. `IC` has this instance too, but only after `open IC`. -/
instance : Repr ByteArray := inferInstance

/-- A variable with its value, if that can be shown. -/
def Shown.value? [Shown α] (name : String) (a : α) : Option (String × String) := (text? a).map (name, ·)

end Internal

/-- The error in an answer that is an `.error`. -/
class Internal.Answer (α : Type) where
  error? : α → Option String
instance (priority := low) Internal.Answer.none : Answer α := ⟨fun _ => Option.none⟩
instance Internal.Answer.except [Shown ε] [Answer α] : Answer (Except ε α) :=
  ⟨fun | .ok a => error? a | .error e => some ((Shown.text? e).getD "one that has no instance of `Repr`")⟩
instance Internal.Answer.option [Answer α] : Answer (Option α) := ⟨(·.bind error?)⟩
instance Internal.Answer.array [Answer α] : Answer (Array α) := ⟨(·.findSome? error?)⟩
instance Internal.Answer.list [Answer α] : Answer (List α) := ⟨(·.findSome? error?)⟩
instance Internal.Answer.args [Answer α] : Answer (Args α) := ⟨fun args => error? args.values⟩
instance Internal.Answer.prod [Answer α] [Answer β] : Answer (α × β) := ⟨fun (a, b) => error? a <|> error? b⟩

/-- A call on a line of its own, whose answer nobody looks at: `counter.add 5`. If it is an `.error`, the test fails. -/
instance [Answer α] : CoeOut (Call α) (TestM Unit) := ⟨fun call => do
  if let some error := Answer.error? (← run call) then
    fail s!"the answer of `{call.method}` to {nameOf (← sender).principal} is an error, and the test does not look at it: {error}"⟩
/-- The same for other steps, such as a function of the test's own. `discard <| …` drops an error on purpose. -/
instance [Answer α] : CoeOut (TestM α) (TestM Unit) := ⟨fun act => do
  if let some error := Answer.error? (← act) then fail s!"this gives an error, and the test does not look at it: {error}"⟩
/-- And for a function whose errors are texts. -/
instance [Answer α] : CoeOut (Except String α) (TestM Unit) := ⟨fun result => (liftM result : TestM α)⟩

/-- A message that `submit` has sent. -/
structure Sent (α : Type) where
  private mk ::
  private method : String
  private sender : PocketIC.Sender
  private message : PocketIC.Message α
  /-- The answer, once somebody has seen it. -/
  private kept : IO.Ref (Option (Except PocketIC.RejectResponse α))
  /-- Whether the test has asked for the answer. -/
  private asked : IO.Ref Bool

private def Sent.look (sent : Sent α) (pic : PocketIC) : IO (Option (Except PocketIC.RejectResponse α)) := do
  if let some answer ← sent.kept.get then return some answer
  -- With `concurrently`, somebody else may have found the answer meanwhile, and that has to stay.
  let some answer ← pic.status sent.message | return none
  sent.kept.set (some answer)
  return some answer

/-- What is wrong if the test ends and has not asked for the answer. -/
private def Sent.complaint? [Answer α] (sent : Sent α) : IO (Option String) := do
  if ← sent.asked.get then return none
  return match ← sent.kept.get with
    | none => some "nobody has asked for the answer, and there is none, also after 100 more rounds. (To leave a call open, submit it with \
        `(← replica).submit`.)"
    | some (.error e) => some s!"nobody has asked for the answer: {Failure.rejected sent.method sent.sender.principal e}"
    | some (.ok a) => (Answer.error? a).map fun e =>
        s!"nobody has asked for the answer of `{sent.method}` to {nameOf sent.sender.principal}, which is an error: {e}"

/-- Sends a message as an update call, and does not wait for its answer. Its canister gets the message in the next round, with all others that were
submitted since the last one. Which of them it gets first is chance, as on the Internet Computer:

    let calls := #[← submit (vault.withdraw 5), ← submit (vault.withdraw 5)]
    let answers ← calls.mapM fun call => attempt call.result
    -- The lock has kept one of them out.
    check (answers.filter (· matches .error _)).size == 1

If the test never asks for the answer, it fails at its end if that is an error, or if the call is still open then, which may take up to 100 rounds. -/
def submit [Answer α] (call : Call α) : TestM (Sent α) := do
  checkCallable call
  let (pic, sender) := (← replica, ← sender)
  let message ← outcome call.method sender (← pic.trySubmit call sender)
  let sent : Sent α := { method := call.method, sender, message, kept := ← IO.mkRef none, asked := ← IO.mkRef false }
  let submitted : Submitted := { here := ← (← read).here.get, look := return (← sent.look pic).isSome, complaint? := sent.complaint? }
  let number ← (← read).submitted.modifyGet fun all => (all.size, all.push submitted)
  (← read).waiting.modify (·.push (number, submitted))
  return sent

/-- Waits for the answer. If the call is rejected, the test fails. -/
def Sent.result (sent : Sent α) : TestM α := do
  sent.asked.set true
  let pic ← replica
  let answer ← match ← sent.look pic with
    | some answer => pure answer
    | none => waitFor sent.method sent.message
  sent.kept.set (some answer)
  outcome sent.method sent.sender answer

/-- The answer, if there is one already. This makes no rounds. -/
def Sent.result? (sent : Sent α) : TestM (Option α) := do
  let some answer ← sent.look (← replica) | return none
  sent.asked.set true
  return some (← outcome sent.method sent.sender answer)

/-! ## Time -/

/-- In nanoseconds since 1970. A test begins in May 2021. -/
def time : TestM Nat := do (← replica).time

/-- Makes rounds, one if you do not say how many: canisters work on messages, and their timers run if they are due. The time that passes is hardly any. -/
def tick (rounds : Nat := 1) : TestM Unit := for _ in [0:rounds] do round

/-- Lets time pass, and makes no round: `advanceTime (seconds 5)`. Timers that are due then run in the rounds that follow, which `tick` makes, and calls too.
What was submitted before still gets a round in the time before that. -/
def advanceTime (nanos : Nat) : TestM Unit := do
  -- Nobody means so little: it is a number without its unit.
  if 0 < nanos && nanos < 1_000_000 then
    fail s!"these are only {nanos} nanoseconds: `seconds {nanos}`, `minutes {nanos}`, `hours {nanos}` and `days {nanos}` are longer"
  moveClock (·.advanceTime nanos)

/-- Lets time pass, and then makes ten rounds, in which timers run: `wait (days 1)`. The clock jumps, so a timer that repeats runs once, however long
this is, or not at all if its last run still waits for an answer. `for _ in [0:30] do wait (days 1)` gives it 30 days. If its work takes more `rounds`,
say so, or use `tickUntil`. -/
def wait (nanos : Nat) (rounds : Nat := 10) : TestM Unit := do advanceTime nanos; tick rounds

/-- Makes rounds until this holds: `tickUntil do return (← counter.get) > 5`. The test fails if it does not hold after 100, or after as many as `rounds`
says. -/
def tickUntil (holds : TestM Bool) (rounds : Nat := 100) : TestM Unit := do
  for _ in [0:rounds] do
    if ← holds then return
    tick
  unless ← holds do fail s!"this does not hold after {rounds} rounds"

/-! ## HTTP requests of canisters -/

/-- The HTTP request that a canister is waiting for: any, or the first one for `url`. This makes up to 20 rounds until there is one. The method that makes
the request has no answer before the test has given one, so submit the call:

    let price ← submit shop.price
    (← outcall).answer "12.50"
    check (← price.result) == "12.50"

If nobody answers a request for a minute, it fails: `wait (minutes 1)`. `(← (← replica).outcalls)` are all that are open. -/
def outcall (url : String := "") : TestM PocketIC.Outcall := do
  let pic ← settled
  for _ in [0:20] do
    if let some request := (← pic.outcalls).find? fun request => url.isEmpty || request.url == url then return request
    round
  let others := (← pic.outcalls).map (·.url)
  fail <| if others.isEmpty then "no canister has made an HTTP request in 20 rounds"
    else s!"no canister has made an HTTP request to {url}, but there are those to {others.toList}"

/-- Gives the nodes their responses to a request, and lets the canister go on, which it does in the second round after that. -/
private def respond (request : PocketIC.Outcall) (responses : Array PocketIC.HttpResponse) : TestM Unit := do
  -- A request that has timed out is gone after a round. Without one, PocketIC would take the answer, and drop it.
  let pic ← settled
  match request.replication with
  | .flexible .. => pic.answerFlexible request responses
  | _ => pic.answer request responses
  tick 2

/-- How many nodes make a request. -/
private def nodesOf (request : PocketIC.Outcall) : TestM Nat := do
  match request.replication with
  | .full =>
    let isIt (subnet : PocketIC.Subnet) := subnet.id == request.subnet
    let pic ← replica
    let some subnet := pic.subnets.find? isIt <|> (← pic.subnetsNow).find? isIt | fail s!"there is no subnet {request.subnet}"
    return subnet.nodes
  | .single => return 1
  | .flexible nodes .. => return nodes

/-- A response with this text. -/
instance : Coe String PocketIC.HttpResponse := ⟨fun text => .reply text.toUTF8⟩

/-- A response with a `date`, which is another one for each node. -/
private def withDate (node : Nat) : PocketIC.HttpResponse → PocketIC.HttpResponse
  | .reply body status headers =>
    let date := s!"Thu, 06 May 2021 19:{17 + node / 60}:{if node % 60 < 10 then "0" else ""}{node % 60} GMT"
    .reply body status (if headers.any (·.1.toLower == "date") then headers else headers.push ("date", date))
  | response => response

/-- Answers a request with a response of its own for each node, which are counted from 0:

    (← outcall).answerEach fun node => if node < 5 then "12.50" else "12.51"

`.reply "…".toUTF8 404` has another status, and `.reject "…"` is for a node that gets none. More on that is in `answer`. For a flexible request it can be
fewer nodes that have one: `(nodes := some 3)`. -/
def _root_.IC.PocketIC.Outcall.answerEach (request : PocketIC.Outcall) (responseOf : Nat → PocketIC.HttpResponse) (nodes : Option Nat := none) :
    TestM Unit := do
  let all ← nodesOf request
  let count := nodes.getD all
  unless count == all || request.replication matches .flexible .. do fail s!"this request needs a response for each of its {all} nodes"
  respond request ((Array.range count).map fun node => withDate node (responseOf node))

/-- Answers a request as a web server does: `request.answer "12.50"`. The status is 200, and there are no `headers`, if you do not say something else.
`bytes` are for a body that is no text. The canister goes on at once.

Each node that makes the request gets a header `date` with another time, as from a real server, since they ask one after the other. So if a canister
does not remove this header with `transform`, the request fails here too. (If the test gives a `date`, all of them get that.) It also fails if the
response is larger than `max_response_bytes` of the request. -/
def _root_.IC.PocketIC.Outcall.answer (request : PocketIC.Outcall) (body : String := "") (status : Nat := 200) (headers : Array (String × String) := #[])
    (bytes : ByteArray := body.toUTF8) : TestM Unit := request.answerEach fun _ => .reply bytes status headers

/-- No node gets a response to the request, for example because the server cannot be reached. -/
def _root_.IC.PocketIC.Outcall.reject (request : PocketIC.Outcall) (message : String := "the server cannot be reached") : TestM Unit := do
  respond request (.replicate (← nodesOf request) (.reject message))

/-! ## Canisters -/

/-- The types that `import_canister` declares. -/
class Canister (C : Type) where
  program : Program
  /-- What the `.did` file says of its methods. It is read when somebody asks. -/
  methods : Thunk (Except String (List Method)) := .mk fun _ => methodsIn program.did program.files
  ofId : Principal → C
  id : C → Principal

/-- A canister can be written where its principal is expected. -/
instance [Canister C] : CoeOut C Principal := ⟨Canister.id⟩
/-- A failure names a canister wherever it can, so its principal would say nothing more. -/
instance (priority := high) [Canister C] : Shown C := ⟨fun _ => none⟩

/-- A canister whose interface the test has not imported: `deploy Principal (program := …)`. `remote` calls its methods. -/
instance (priority := low) : Canister Principal := { program := default, ofId := id, id := id }
/-- So a principal is a canister too. But it can also be that of a user. -/
instance (priority := high + 1) : Shown Principal := ⟨fun principal => some (shown principal)⟩

/-- The canister in a directory that `lake exe ic build` has written. The test fails if the description of its interface is not correct. -/
def Program.load (directory : System.FilePath) : IO Program := do
  let did ← IO.FS.readFile (directory / "main.did")
  discard <| IO.ofExcept (_root_.Candid.Did.checkDescriptionIn [] did)
  return { name := directory.toString, file := ("", (directory / "main.wasm").toString), did }

/-- Where the module of a canister is. -/
def Program.path (program : Program) : TestM System.FilePath := do (← read).codeOf program

/-- The module of a canister. -/
def Program.code (program : Program) : TestM ByteArray := do
  let wasm ← program.path
  unless ← wasm.pathExists do fail s!"{wasm} does not exist"
  IO.FS.readBinFile wasm

/-- 32 or 64, by the file `build-info.json` that is next to the module of a canister of this library. -/
def Program.addressBits (program : Program) : TestM Nat := do
  let info ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile ((← program.path).withFileName "build-info.json")))
  IO.ofExcept do (← info.getObjVal? "link").getObjValAs? Nat "addressBits"

/-- What a canister is installed with: a `Unit`, the type of its parameter, or that of a tuple if it has several. -/
class Installation (C : Type) (Arguments : outParam Type) where
  encode : Arguments → ByteArray

instance : Installation Principal ByteArray := ⟨id⟩

/-- The argument of an installation without values. -/
def Internal.noValues : ByteArray := encodeCandid ()

open Lean Elab Term Meta in
/-- What is there if nothing is written: an error, if the canister needs something. -/
elab "no_arguments%" : term <= type => do
  let type ← instantiateMVars type
  if ← isDefEq type (mkConst ``Unit) then return mkConst ``Unit.unit
  if ← isDefEq type (mkConst ``ByteArray) then return mkConst ``noValues
  throwError "this canister is installed with a value of the type `{type}`, which comes after its name"

/-- `Unit`, as the result of something that is done with a canister. Since this type mentions the canister, Lean looks for the types of the arguments
as soon as it knows the canister, and so another canister can be one of them. Otherwise it would take that for a type of its own. -/
abbrev Internal.Nothing {C : Type} (_ : C) : Type := Unit
@[app_unexpander Internal.Nothing] private def showNothing : Lean.PrettyPrinter.Unexpander := fun _ => return Lean.mkIdent ``Unit

/-- Installs a program, and notes which one the canister has now. -/
private def install (id : Principal) (program : Program) (arguments : ByteArray) (mode : Management.CanisterInstallMode)
    (sender : PocketIC.Sender) : TestM Unit := do
  outcome "install_code" sender (← (← replica).tryInstallCode id (← program.code) arguments mode sender)
  (← read).canisters.modify (·.map fun canister => if canister.id == id then { canister with program } else canister)

/-- Makes a canister and installs its code. If the canister takes arguments, they come after its name, several of them as a tuple:

    let counter ← deploy Counter
    let vault ← deploy Vault ledger
    let token ← deploy Token ("Gold", 8)

Unless `(cycles := …)` says something else, the canister gets a quadrillion of them. Its controller is the `developer`, or whom `as` has named, unless
the `settings` have other `controllers`. Then the first of them installs it.

With `(id := …)` it gets this id of mainnet, for another canister that has the id in its code. For that of the ICP ledger and others of the NNS, the test
needs their subnet: `test "…" (replica := { nns := true }) do`. With `(replica := { applicationSubnets := 2 })` there is a second subnet, which is
`(subnet := 1)`. -/
def deploy (C : Type) [Canister C] [Installation C Arguments] (arguments : Arguments := by exact no_arguments%)
    (cycles : Nat := 1_000_000_000_000_000) (subnet : Nat := 0) (settings : Management.CanisterSettings := {})
    (id : Option Principal := none) (program : Program := Canister.program C) : TestM C := do
  let pic ← replica
  let subnets := pic.subnets.filter (·.kind == "Application")
  let some subnet := subnets[subnet]? | fail s!"there is no application subnet {subnet}: they are counted from 0, and this test has {subnets.size}"
  let controllers := settings.controllers.getD #[]
  let installer : Principal := if controllers.contains developer then developer else controllers[0]?.getD developer
  let sender := (← read).sender?.getD installer
  let id ← try (pic.createCanister cycles (some settings) sender (if id.isSome then none else subnet.id) id : IO _) catch e =>
    unless (toString e).contains "belongs to the NNS subnet" do throw e
    fail "this id belongs to the subnet of the NNS, which a test has with: test \"…\" (replica := { nns := true }) do"
  (← read).canisters.modify (·.push { program, id, installer := sender })
  install id program (Installation.encode C arguments) .install sender
  return Canister.ofId id

/-- Replaces the code of a canister by another program and keeps the state. `NewCounter` is the canister's new interface, from another
`import_canister`:

    let counter ← upgradeTo NewCounter counter

If `post_upgrade` takes arguments, give them as `(arguments := some …)`. They have the types that the interface gives for the installation, since it has
no others. If those are wrong, `(message := encodeCandid …)` is for any. -/
def upgradeTo (D : Type) [Canister D] [Installation D Arguments] [Canister C] (canister : C) (arguments : Option Arguments := none)
    (message : ByteArray := (arguments.map (Installation.encode D)).getD noValues) (options : Option Management.UpgradeOptions := none)
    (program : Program := Canister.program D) : TestM D := do
  let id := Canister.id canister
  install id program message (.upgrade options) (← controllerOf id)
  return Canister.ofId id

/-- Upgrades a canister to the program that it has already: its state goes through stable memory. Most canisters need no arguments for this, and for the
others it is as with `upgradeTo`.

The canister does not stop for it. If it can have open calls, one stops it first, and starts it again after that, with `startCanister`:

    as developer (IC.Management.stopCanister { canister_id := counter })
-/
def upgrade [Canister C] [Installation C Arguments] (canister : C) (arguments : Option Arguments := none)
    (message : ByteArray := (arguments.map (Installation.encode C)).getD noValues) (options : Option Management.UpgradeOptions := none) :
    TestM (Nothing canister) := do
  let program := ((← installed? (Canister.id canister)).map (·.program)).getD (Canister.program C)
  discard <| upgradeTo C canister (message := message) (options := options) (program := program)

/-- Installs a canister anew, with the program that it has already. Its state is gone after that, and it has the same id and cycles as before. -/
def reinstall [Canister C] [Installation C Arguments] (canister : C) (arguments : Arguments := by exact no_arguments%) :
    TestM (Nothing canister) := do
  let id := Canister.id canister
  let program := ((← installed? id).map (·.program)).getD (Canister.program C)
  install id program (Installation.encode C arguments) .reinstall (← controllerOf id)

/-- What a canister has written, and the messages of its traps, which begin with `[TRAP]`. The system keeps only the last 4 KiB, if the `settings` of
`deploy` have no other `log_memory_limit`. Whoever has installed the canister asks for this, also inside of `as`. -/
def logs [Canister C] (canister : C) : TestM (Array String) := do
  let id := Canister.id canister
  let sender ← installerOf id
  let answer ← outcome "fetch_canister_logs" sender (← (← settled).tryQuery (Management.fetchCanisterLogs { canister_id := id }) sender)
  let lines := answer.canister_log_records.map fun record => (String.fromUTF8? record.content).getD (toString record.content)
  (← read).seen.modify (· ++ lines)
  return lines

/-- How many cycles a canister has. -/
def cycles (canister : Principal) : TestM Nat := do (← settled).cycles canister

/-- The whole stable memory of a canister. -/
def stableMemory (canister : Principal) : TestM ByteArray := do (← settled).stableMemory canister

/-! ## Calls without Lean types

`IC.Candid` writes the messages of `counter.add 5` and also reads them in the canister, so a mistake that it makes on both sides would not show. Here
DFINITY's specification of Candid writes and reads them for the test. -/

/-- The methods of a canister, with their types. -/
def methodsOf (C : Type) [Canister C] : List Method := match (Canister.methods C).get with
  | .ok methods => methods
  | .error e => panic! s!"the interface of {(Canister.program C).name} cannot be read: {e}"

private def methodNamed [Canister C] (canister : C) (name : String) (call : Method → Call (List _root_.Candid.Value)) : Call (List _root_.Candid.Value) :=
  match (methodsOf C).find? (·.name == name) with
  | some method => call method
  | none => impossible (Canister.id canister) name s!"{(Canister.program C).name} has no method `{name}`"

/-- A call of a method with values that have no Lean types:

    check (← ask counter "add" [.nat 5]) == [.nat 5]

This is also for canisters that `import_canister` has imported with `(untyped := true)`. -/
def ask [Canister C] (canister : C) (method : String) (values : List _root_.Candid.Value) : Call (List _root_.Candid.Value) :=
  methodNamed canister method (·.call (Canister.id canister) values)

/-- As `ask`, with a message that is there already, whatever is in it. -/
def send [Canister C] (canister : C) (method : String) (message : ByteArray) : Call (List _root_.Candid.Value) :=
  methodNamed canister method (·.send (Canister.id canister) message)

/-! ## A web browser -/

/-- A web browser that shows a canister. -/
structure Browser where
  /-- The port of the HTTP gateway through which it speaks to the canister. -/
  gateway : UInt16
  canister : Principal

/-- Sets the clock to the time that it is outside. The HTTP gateway goes by that, and gets no answers if this one is three minutes ahead. -/
private def toPresentTime : TestM Unit := do
  let now := (← (Std.Time.Timestamp.now : IO _)).toNanosecondsSinceUnixEpoch.toInt.toNat
  let time ← time
  if time > now + minutes 2 then
    fail "a browser gets no answer if the clock is ahead of that outside, as it is if the test waits longer than two minutes after `browse`. A page \
      for which time has to pass can be tested without a browser, with a call of `http_request` or `http_request_update`"
  if time < now then moveClock (·.setTime now)
  tick

/-- Opens a canister in a web browser:

    let browser ← browse guestbook
    check (← browser.get "/").text.contains "Nobody has written anything yet"

This sets the clock to the time that it is outside, so everything is due that canisters wait for. A browser takes no page from the future: if the test
waits longer than two minutes after this, it gets none any more. -/
def browse [Canister C] (canister : C) : TestM Browser := do
  let env ← read
  toPresentTime
  let gateway ← match ← env.gateway?.get with
    | some port => pure port
    | none => (← replica).openGateway
  env.gateway?.set (some gateway)
  return { gateway, canister := Canister.id canister }

/-- Sends an HTTP request to the canister, through the gateway, and gives the response, which has a `status`, a `text` and `header?`. A browser would
follow a redirect, but this does not. -/
def Browser.request (browser : Browser) (method path : String) (headers : Array (String × String) := #[]) (body : ByteArray := .empty) :
    TestM PocketIC.Http.Response := do
  toPresentTime
  let host := ("host", s!"{browser.canister}.localhost:{browser.gateway}")
  let exchange : IO PocketIC.Http.Response := do
    let connection ← (PocketIC.Http.connect browser.gateway).block
    return (← (connection.request method path (#[host] ++ headers) body).block).1
  let response ← IO.asTask (prio := .dedicated) exchange
  -- The gateway may call the canister, and the answer needs rounds.
  while !(← IO.hasFinished response) do tick; IO.sleep 5
  let page ← (IO.ofExcept response.get : IO _)
  (← read).page?.set (some page)
  return page

/-- Asks for a page: `browser.get "/"`. -/
def Browser.get (browser : Browser) (path : String) : TestM PocketIC.Http.Response := browser.request "GET" path

/-- Sends something to a page, which is JSON if `contentType` does not say something else, as for a form:

    browser.post "/" "name=Ada" (contentType := "application/x-www-form-urlencoded")
-/
def Browser.post (browser : Browser) (path body : String) (contentType : String := "application/json") : TestM PocketIC.Http.Response :=
  browser.request "POST" path #[("content-type", contentType)] body.toUTF8

/-! ## Checks -/

namespace Internal

/-- What `check` becomes. `values` are the variables in it. -/
def checkThat (place : Place) (text : String) (values : Values) (holds : Bool) : TestM Unit := do
  (← read).checks.modify (· + 1)
  unless holds do throw (.check place text values)

/-- `check a == b` and the like, which show both sides. -/
def checkBinary [Repr α] [Repr β] (place : Place) (text : String) (values : Values) (relation : α → β → Bool) (a : α) (b : β) : TestM Unit :=
  checkThat place text (fun _ =>
    -- Of long ones it is the part in which they begin to differ.
    let (left, right) := ((repr a).pretty 100, (repr b).pretty 100)
    let same := ((left.toList.zip right.toList).takeWhile fun (x, y) => x == y).length
    let part (text : String) := if text.length ≤ 2000 then text else
      let rest := (text.drop (same - 100)).toString
      s!"{if same > 100 then "… " else ""}{beginning rest 400}{if rest.length > 400 then " …" else ""} ({text.length} characters)"
    #[("left", part left), ("right", part right)] ++ values ()) (relation a b)

/-- What a failure calls an answer, if there are several in a condition: the call. -/
def nameOfAnswer (call : String) : String := if call.length ≤ 40 then call else s!"{call.take 39}…"

/-- `check a matches p`. -/
def checkMatches [Repr α] (place : Place) (text : String) (values : Values) (holds : α → Bool) (a : α) : TestM Unit :=
  checkThat place text (fun _ => #[("it is", shown a)] ++ values ()) (holds a)

end Internal

/-- The same elements in ascending order, to compare arrays in which the order does not matter: `check sorted (← vault.owners) == sorted #[alice, bob]`. -/
def sorted [Ord α] (xs : Array α) : Array α := xs.qsort (compare · · == .lt)

/-- Does the text have these parts, in this order? There is a `…` between them: `mentions text "arguments…x: …record"`. -/
def mentions (text parts : String) : Bool := Id.run do
  let mut rest := text
  for part in (parts.splitOn "…").filter (!·.isEmpty) do
    let _ :: after@(_ :: _) := rest.splitOn part | return false
    rest := part.intercalate after
  return true

/-- For `expectFailure` and `expectReject`, before they do something: which failure do they expect? -/
private def checkParts (parts : String) : TestM Unit := do
  if (parts.splitOn "…").all (·.isEmpty) then
    fail "this needs a part of the text, or it accepts any failure. If any will do, write `check (← attempt (…)) matches .error _`"

/-- The text of what went wrong has to mention these parts. -/
private def expectText (parts text : String) : TestM Unit := do
  (← read).checks.modify (· + 1)
  -- In an `.error`, a text is written as in Lean, with `\"` for a quote.
  let asInLean := ((parts.quote.drop 1).dropEnd 1).toString
  if mentions text parts || mentions text asInLean then return
  let hint := if mentions (withNames (← (← read).canisters.get) text) parts then "\n" ++ namesInTexts else ""
  fail s!"it failed otherwise: {text}\n  expected: {parts}{hint}"

/-- Expects that a call is rejected, for example because its method traps, with a text that has this in it (more in `mentions`):

    expectReject "only a controller" counter.reset

An answer that is an `.error` does not do, since with that the canister keeps what the method has changed. This gives the whole response. If the text
does not matter, `attempt` will do: `check (← attempt counter.reset) matches .error _`. -/
def expectReject [Shown α] (parts : String) (act : TestM α) : TestM PocketIC.RejectResponse := do
  checkParts parts
  match ← act.outcome with
  | .error (.rejected _ _ response) => expectText parts (toString response); return response
  | .error (.other e) =>
    if mentions (toString e) parts then fail s!"no call was rejected, but this has failed: {e}\n  `expectFailure` is for all kinds of failures"
    throw (.other e)
  | .error e => throw e
  | .ok a => fail s!"the call should be rejected, with the text: {parts}{((Shown.text? a).map ("\n  the answer is: " ++ ·)).getD ""}"

/-- Expects that something fails, with a text that has this in it (more in `mentions`): a call is rejected, its method traps, its answer is an `.error`, or
there is an error of `IO`:

    expectFailure "InsufficientFunds" (ledger.icrc1_transfer { to, amount := 5 })

If it matters that the call is rejected, use `expectReject`. -/
def expectFailure [Answer α] [Shown α] (parts : String) (act : TestM α) : TestM Unit := do
  checkParts parts
  expectText parts (← match ← act.outcome with
    | .error (.rejected _ _ response) => pure (toString response)
    | .error (.other e) => pure (toString e)
    | .error (.failed text) => pure text
    | .error e => throw e
    | .ok a => match Answer.error? a with
      | some error => pure error
      | none => fail s!"a failure was expected, with the text: {parts}{((Shown.text? a).map ("\n  the answer is: " ++ ·)).getD ""}")

/-- The value in an answer that has to be `.ok`:

    let index ← expectOk (ledger.icrc1_transfer { to, amount := 5 })
-/
def expectOk [Repr ε] (act : TestM (Except ε α)) : TestM α := do
  (← read).checks.modify (· + 1)
  match ← act with
  | .ok a => return a
  | .error e => fail s!"the answer is an error: {(repr e).pretty 100}"

/-- What `act` gives, or how the call in it was rejected, whatever the reason:

    let .error response ← attempt counter.reset | fail "anybody can do this"
    check response.errorCode == "CanisterCalledTrap"
-/
def attempt (act : TestM α) : TestM (Except PocketIC.RejectResponse α) := do
  match ← act.outcome with
  | .ok a => return .ok a
  | .error (.rejected _ _ response) => return .error response
  | .error e => throw e

/-! ## Larger tests -/

/-- Does all of this at the same time, or at most so many of them:

    let counts ← concurrently (.replicate 10 (counter.add 1))

But one can end before another one begins. If calls have to be open together, `submit` them. -/
def concurrently (acts : Array (TestM α)) (atMost := acts.size) : TestM (Array α) := do
  let env ← read
  let slots ← Std.Semaphore.new (max 1 atMost)
  -- What they print belongs to this test, and so does a panic.
  let tasks ← acts.mapM fun act => BaseIO.asTask (prio := .dedicated) <| withPieces do
    discard <| IO.wait (← slots.acquire).result?
    -- Each of them is at a step of its own.
    let here ← IO.mkRef (← env.here.get)
    let result ← (act.runIn { env with here }).toBaseIO
    slots.release
    return (result, ← here.get)
  let results := tasks.map (·.get)
  for (pieces, _) in results do for (isError, bytes) in pieces do (← if isError then IO.getStderr else IO.getStdout).write bytes
  results.mapM fun (_, result, here) => match result with
    | .ok a => pure a
    | .error e => do env.here.set here; throw e

/-- A part of a test with a name of its own. It uses the same Internet Computer as the rest of the test, and what
was made before it. If it fails, the test goes on with the next step, and has failed at its end. -/
def step (name : String) (act : TestM Unit) : TestM Unit := do
  let env ← read
  let start ← IO.monoMsNow
  let failure? ← match ← act.outcome with
    | .ok () => pure none
    | .error e => pure (some (← explain env e))
  env.steps.modify (·.push (name, (← IO.monoMsNow) - start, failure?))

end IC.Test

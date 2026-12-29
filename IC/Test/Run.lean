import IC
import IC.Test.Commands
import IC.Test.System
import Std.Async.Process
import Std.Async.System

/-!
`lake test` for projects that use this library. In the lakefile:

    testDriver = "laconic/testRunner"

    [[lean_lib]]
    name = "Tests"
    needs = ["Main"]

The tests are in `Tests.lean` and in the files of the folder `Tests`. This program lets Lake compile them, and the canisters
that they use. Then it starts PocketIC, and one more process for each file, which it tells what tests to run. So two files can
use the same names, and a test that crashes or never ends takes only the other tests of its file with it, which then
run again.

`IC.Test.Main` is the program, which only calls this module.
-/

namespace IC.Test.Run

open Lean Internal

/-! ## The files with tests -/

/-- A path as a user would write it. -/
private def shorten (path : System.FilePath) : IO String := do
  let (path, current) := (path.normalize.toString, (← IO.currentDir).toString ++ "/")
  return if path.startsWith current then (path.drop current.length).toString else path

/-- The folder that has a module as `A/B.lean` or `A/B.olean`, from the path of this file. -/
private def folderOf (module : Name) (file : System.FilePath) : System.FilePath := module.components.foldl (init := file) fun path _ => path.parent.getD "."

/-- The file of a module, to which another file of the project belongs. -/
private def sourceOf (sources : System.FilePath) (module : String) : BaseIO String := do
  let find : IO String := do
    let file := modToFilePath sources module.toName "lean"
    if ← file.pathExists then return ← shorten file
    let paths := System.SearchPath.parse ((← IO.getEnv "LEAN_SRC_PATH").getD "")
    let some file ← SearchPath.findModuleWithExt paths "lean" module.toName | return module
    shorten file
  return (← find.toBaseIO).toOption.getD module

/-- The tests in a compiled file, without loading what it imports. -/
private unsafe def testsOf (file : System.FilePath) : IO (Array TestInfo) := do
  let (data, _) ← readModuleData file
  let some (_, entries) := data.entries.find? (·.1 == ``testInfos) | return #[]
  return entries.map unsafeCast

/-- `Tests`, if there is `Tests.lean`, and all modules in the folder `Tests`. -/
private partial def modulesOf (root : Name) (directory : System.FilePath := ".") : IO (Array Name) := do
  let here := directory / root.getString!
  let mut found := #[]
  if ← (here.addExtension "lean").pathExists then found := found.push root
  if ← here.isDir then found := found ++ (← go root here)
  return found
where
  go (root : Name) (directory : System.FilePath) : IO (Array Name) := do
    let entries := (← directory.readDir).qsort (·.fileName < ·.fileName)
    let mut found := #[]
    for entry in entries do
      -- Editors write such files while somebody changes one of these.
      if entry.fileName.startsWith "." then continue
      if ← entry.path.isDir then found := found ++ (← go (root.str entry.fileName) entry.path)
      else if entry.path.extension == some "lean" then found := found.push (root.str (entry.path.fileStem.getD ""))
    return found

/-! ## What the processes say to each other

The main process gives its orders on descriptor 3, and an answer comes on descriptor 4, each on a line of its own. So the programs that a test starts
can use the standard input and output. The first line of all says where the canisters are, and an empty one that nothing more has to be done. -/

/-- The files of the canisters, by the `key` of each. -/
private abbrev Codes := Array (String × String)

private structure Order where
  /-- The number of a test in its file. -/
  test : Nat
  /-- Its definition. If Lake has compiled the file again meanwhile, another test can have the number. -/
  decl : String
  /-- Where PocketIC is. -/
  port : Nat
  directory : String
  /-- How long the test may take, in milliseconds. -/
  limit : Nat
  deriving ToJson, FromJson

deriving instance ToJson, FromJson for Outcome

private inductive Message where
  /-- The file is loaded. -/
  | ready
  /-- The test begins. If the process ends before that, it was not this test. -/
  | begins (test : Nat)
  | ends (test : Nat) (outcome : Outcome)
  deriving ToJson, FromJson

/-! ## The process of a file -/

/-- Ends all programs that belong to the group of this process, and so this one too. Those are there that a test has started and does not wait for. -/
private def endGroup : IO Unit := do
  discard <| (← IO.Process.spawn { cmd := "sh", args := #["-c", "kill -s KILL -- \"-$0\"", toString (← IO.Process.getPID)] }).wait

/-- Loads a file, and runs its tests as it is told to. This ends the process, whatever happens. -/
private unsafe def runFile (module : Name) (compiled source : System.FilePath) : IO UInt32 := do
  let (orders, answers) := (← IO.FS.Handle.mk "/dev/fd/3" .read, ← IO.FS.Handle.mk "/dev/fd/4" .write)
  let turn ← Std.Mutex.new ()
  let say (message : Message) : IO Unit := turn.atomically do answers.putStrLn (toJson message).compress; answers.flush
  let infos ← testsOf compiled
  initSearchPath (← findSysroot)
  -- What Lake has built for this project comes first: other packages can have modules with the same names.
  searchPathRef.modify (folderOf module compiled :: ·)
  enableInitializersExecution
  let env ← importModules (loadExts := true) #[{ module }] {}
  let work : IO Unit := do
    say .ready
    let codes ← IO.ofExcept (Json.parse (← orders.getLine) >>= fromJson? (α := Codes))
    let codeOf (program : Program) : IO System.FilePath := do
      if program.main?.isNone && program.file.1.isEmpty then return program.file.2
      let some (_, file) := codes.find? (·.1 == program.key) | throw (.userError s!"the runner does not know the canister {program.name}")
      return file
    let mut server? := none
    repeat
      let line ← orders.getLine
      -- The main process has nothing more to do here, or has ended.
      if line.trimAscii.isEmpty then break
      let order ← IO.ofExcept (Json.parse line >>= fromJson? (α := Order))
      let some info := infos.find? (toString ·.decl == order.decl) | do
        let gone := "This test is not there any more: its file was compiled again while the tests ran"
        say (.ends order.test { milliseconds := 0, failure? := some gone, steps := #[], checks := 0, missed := [], traps := #[], output := "" })
        continue
      let server ← match server? with
        | some server => pure server
        | none => PocketIC.Server.attach order.port.toUInt16 order.directory
      server? := some server
      let test := match env.evalConstCheck TestCase {} ``TestCase info.decl with
        | .ok test => test
        | .error e => { run := do atStep { place := { module := module.toString, line := info.line }, text := "" }; fail e }
      say (.begins order.test)
      discard <| IO.asTask (prio := .dedicated) do
        say (.ends order.test (← runOne (pure server) codeOf (sourceOf (folderOf module source)) order.limit test))
  -- If the main process ends in a moment in which this one has something to say, that is an error. The tests that run must not go on then.
  if let .error e ← work.toBaseIO then discard <| (IO.eprintln s!"{e}" : IO Unit).toBaseIO
  endGroup
  return 0

/-! ## The main process -/

/-- Prints a line at once. Lean collects what goes to a pipe, and then a program that is ended or hangs has said nothing. -/
private def say (line : String) : IO Unit := do IO.println line; (← IO.getStdout).flush

private def indented (text : String) : String := "\n".intercalate ((text.splitOn "\n").map fun line => if line.isEmpty then line else "  " ++ line)

/-- The process that runs the tests of a file. It leads a group, so that `kill` also ends the programs that its tests have started. -/
private structure Worker where
  child : IO.Process.Child { stdin := .piped, stdout := .piped, stderr := .piped }
  /-- When it was started. -/
  begun : Nat
  /-- What it has answered, line by line, and nobody has looked at. -/
  answers : IO.Ref (Array String)
  /-- What it and the programs of its tests have printed, line by line, and nobody has looked at. -/
  printed : IO.Ref (Array String)
  /-- What reads both. -/
  readers : List (_root_.Task (Except IO.Error Unit))
  /-- Has it loaded the file? -/
  isReady := false
  /-- Has it run a test? -/
  isUsed := false
  /-- Was it told that there is nothing more to do, and when? -/
  leaving? : Option Nat := none
  /-- How many lines it has printed. -/
  lines := 0

/-- A test that runs. -/
private structure Run where
  test : Nat
  /-- When it was ordered. -/
  begun : Nat
  /-- Has the process said that it begins? -/
  hasBegun := false
  /-- Has a line said that it takes long? -/
  isLong := false

private structure File where
  module : Name
  source : System.FilePath
  compiled : System.FilePath
  /-- The source as it is shown. -/
  name : String
  tests : Array TestInfo
  /-- The tests that have to be started. -/
  todo : List Nat
  running : Array Run := #[]
  /-- Those that ran when a process has ended. They run again, one at a time, to see which one is to blame. -/
  suspects : List Nat := []
  /-- How that process has ended, until one of them has done it again. -/
  crash? : Option String := none
  worker? : Option Worker := none

private def File.isDone (file : File) : Bool := file.todo.isEmpty && file.suspects.isEmpty && file.running.isEmpty

private def File.place (file : File) (test : TestInfo) : String := s!"{file.name}:{test.line}"

/-- What the user has asked for. -/
private structure Options where
  modules : Array Name := #[]
  words : Array String := #[]
  /-- How many tests run at a time. -/
  jobs : Nat
  /-- How many seconds a test may take. -/
  limit : Nat := 120
  list := false
  help := false

private def usage := "lake test -- [word…] [+Module…] [--list] [--jobs <number>] [--limit <seconds>]

  word      runs the tests that have one of these words in their name, or in that of their file (capitals or not)
  +Module   runs the tests in this file, such as +Tests.Ledger
  --list    only says which tests there are
  --jobs    how many run at the same time (as the processors and the memory allow, and at most 8)
  --limit   how many seconds a test may take (120)

With WASM64=1 in the environment, canisters have 64-bit addresses."

private partial def Options.parse (o : Options) : List String → Except String Options
  | "--jobs" :: n :: rest => do parse { o with jobs := max 1 (← number n) } rest
  | "--limit" :: n :: rest => do parse { o with limit := ← number n } rest
  | "--list" :: rest => parse { o with list := true } rest
  | "--help" :: rest | "-h" :: rest => parse { o with help := true } rest
  | "--" :: rest => parse o rest
  | word :: rest =>
    if word == "--jobs" || word == "--limit" then .error s!"{word} needs a number"
    else if word.startsWith "--" then .error s!"There is no option {word}.\n\n{usage}"
    else if word.startsWith "+" then
      let file := (word.drop 1).toString
      -- The path of the file will do too, as failures show it. Its parts can be names that Lean would not read, such as `2-more`.
      let module := if file.endsWith ".lean" then ((file.dropEnd 5).toString.splitOn "/").foldl .str .anonymous else file.toName
      if module.isAnonymous then .error s!"{file} is not the name of a module, such as Tests.Ledger" else parse { o with modules := o.modules.push module } rest
    else parse { o with words := o.words.push word } rest
  | [] => .ok o
where number (text : String) : Except String Nat := match text.toNat? with | some n => .ok n | none => .error s!"{text} is not a number"

/-- How many tests run at a time, if nobody says it. More than eight are not faster on a computer with 16 processors, since PocketIC compiles
each canister with all of them. -/
private def usualJobs : IO Nat := do
  let processors := (← Std.Async.System.getCPUInfo).size
  -- macOS says that hardly any memory is free.
  let memory ← if System.Platform.isOSX then (· / 2) <$> Std.IO.Process.totalMemory else Std.IO.Process.availableMemory
  return max 1 (min 8 (min processors (memory.toNat / (700 * 2 ^ 20))))

/-- Lets Lake build these, and gives the file of each. -/
private def lakeQuery (targets : Array String) (build := true) : IO (Option (Array String)) := do
  if targets.isEmpty then return some #[]
  let child ← IO.Process.spawn {
    cmd := (← IO.getEnv "LAKE").getD "lake", args := #["query", "--quiet"] ++ (if build then #[] else #["--no-build"]) ++ targets
    -- With its artifact cache, Lake can leave a compiled file there, where Lean does not find it.
    env := #[("LAKE_RESTORE_ARTIFACTS", "true")], stdout := .piped, stderr := if build then .inherit else .null }
  let output ← child.stdout.readToEnd
  if (← child.wait) != 0 then return none
  let files := (output.splitOn "\n").filter (!·.isEmpty) |>.toArray
  unless files.size == targets.size do throw <| .userError s!"Lake has not said where these are: {targets}\n{output}"
  return some files

/-- The name of a process, and which one has started it. `/proc` says that on Linux, and `ps` on macOS. -/
private def process? (id : String) : BaseIO (Option (String × String)) := do
  let read : IO (String × String) := do
    -- The name is in parentheses, and can have some itself. After it there are the state and the number.
    let stat ← IO.FS.readFile s!"/proc/{id}/stat"
    let parts := stat.splitOn ")"
    let some parent := ((parts.getLastD "").splitOn " ")[2]? | throw (.userError "unreachable")
    return ((((")".intercalate parts.dropLast).splitOn "(").drop 1 |> "(".intercalate), parent)
  let ask : IO (String × String) := do
    let { stdout, .. } ← IO.Process.output { cmd := "ps", args := #["-o", "ppid=", "-o", "comm=", "-p", id] }
    let parent :: name := (stdout.trimAscii.toString.splitOn " ").filter (!·.isEmpty) | throw (.userError "no such process")
    return ((System.FilePath.mk (" ".intercalate name)).fileName.getD "", parent)
  return (← (read <|> ask).toBaseIO).toOption

/-- The Lakes above this process, from the lowest one up. If somebody ends only them, this program gets no signal. -/
private def lakes : BaseIO (List String) := do
  let some (_, parent) ← process? (toString (← IO.Process.getPID)) | return []
  go 10 parent
where
  go : Nat → String → BaseIO (List String)
    | 0, _ => return []
    | n + 1, id => do
      let some (name, parent) ← process? id | return []
      -- With Nix it is called `lake.orig`.
      if name.startsWith "lake" then return id :: (← go n parent) else return []

/-! ### Before the tests run -/

/-- Compiles the files with tests, and finds those that the user wants. Gives a status if there is nothing to run. -/
private unsafe def findFiles (options : Options) : IO (Except UInt32 (Array File)) := do
  let modules ← if options.modules.isEmpty then modulesOf `Tests else pure options.modules.toList.eraseDups.toArray
  if modules.isEmpty then
    IO.eprintln "There are no tests. Write some into Tests.lean, or into files in the folder Tests"
    return .error 1
  let some paths ← lakeQuery (modules.flatMap fun module => #[s!"+{module}:olean", s!"+{module}:lean"]) | do
    if (← lakeQuery (build := false) (modules.map fun module => s!"+{module}:lean")).isNone then
      for module in options.modules do
        let file := (System.mkFilePath (module.components.map toString)).addExtension "lean"
        unless ← file.pathExists do
          IO.eprintln s!"There is no file {file}"
          return .error 1
      IO.eprintln "The lakefile needs a library for the tests, which names the library of each canister that they use:\n\n\
        [[lean_lib]]\nname = \"Tests\"\nneeds = [\"Main\"]"
    return .error 1
  let mut files : Array File := #[]
  for h : i in [0:modules.size] do
    let (module, compiled, source) := (modules[i], paths[2 * i]!, paths[2 * i + 1]!)
    let (tests, name) := (← testsOf compiled, ← shorten source)
    let todo := (List.range tests.size).filter fun i => options.words.isEmpty || options.words.any fun word =>
      s!"{module} {name}: {tests[i]!.name}".toLower.contains word.toLower
    unless todo.isEmpty do files := files.push { module, source, compiled, name, tests, todo }
  if !files.isEmpty then return .ok files
  if options.words.isEmpty then
    IO.eprintln s!"There are no tests in {", ".intercalate (modules.map toString).toList}"
    return .error 1
  IO.eprintln s!"No test in the folder `{(← IO.currentDir).fileName.getD ""}` has such a name"
  return .error 3

/-- Compiles the canisters that these tests use, as the project has them now, and says where they are. -/
private def findCodes (files : Array File) : IO (Option Codes) := do
  let used := files.flatMap fun file => file.todo.toArray.flatMap fun i => (file.tests[i]?.map (·.programs)).getD #[]
  let programs := used.foldl (fun found program => if found.any (·.key == program.key) then found else found.push program) #[]
  let (own, foreign) := programs.partition (·.main?.isSome)
  let mut codes : Codes := #[]
  let mut paths? ← lakeQuery (build := false) (own.map (·.key))
  if paths?.isNone then
    say s!"Compiling {if own.size == 1 then own[0]!.main?.getD "" else "the canisters"}, which can take a minute"
    paths? ← lakeQuery (own.map (·.key))
  let some paths := paths? | return none
  for (program, path) in own.zip paths do
    codes := codes.push (program.key, path)
    unless (← IO.FS.readFile (System.FilePath.withExtension path "did")).trimAscii == program.did.trimAscii do
      let main := program.main?.getD ""
      IO.eprintln s!"The interface of `{main}` is not the one that the tests were compiled with. Their library needs the library that `{main}` belongs to, \
        and the lakefile has to say so, as in: needs = [\"{main}\"]"
      return none
  for program in foreign do
    let some file := files[0]? | return none
    let source : System.FilePath := ← sourceOf (folderOf file.module file.source) program.file.1
    let folder := source.parent.getD "."
    codes := codes.push (program.key, (folder / program.file.2).toString)
    -- Lake does not know that this file belongs to the test.
    if let some (file, hash) := program.description? then
      unless (← describe (folder / file)).2.2 == hash do
        let name := (System.FilePath.mk file).fileStem.getD ""
        let path := if folder == "." then file else (folder / file).toString
        IO.eprintln s!"{path} has changed since {source} was compiled. Lake compiles this again if the lakefile names both:\n\n\
          [[input_file]]\nname = \"{name}\"\npath = \"{path}\"\ntext = true\n\nand for the library with the tests: needs = [\"{name}\"]"
        return none
  return some codes

/-! ### While they run -/

private structure Context where
  options : Options
  codes : Codes
  server : PocketIC.Server

private structure State where
  files : Array File
  passed := 0
  /-- How many of those that have passed have no check. -/
  unchecked := 0
  failed : Array (File × TestInfo) := #[]
  /-- How often something has failed that belongs to no test. -/
  others := 0

private abbrev M := ReaderT Context (StateRefT State IO)

private def setFile (i : Nat) (file : File) : M Unit := modify fun s => { s with files := s.files.set! i file }

/-- Says that a test has failed. -/
private def failTest (file : File) (test : Nat) (milliseconds : Nat) (text : String) : M Unit := do
  let some test := file.tests[test]? | return
  say s!"✗ {test.name} ({milliseconds} ms)\n  {file.place test}: {text}"
  modify fun s => { s with failed := s.failed.push (file, test) }

/-- Says that something has failed that belongs to no test, and that the run has failed for that. -/
private def failFile (file : File) (text : String) : M Unit := do
  say s!"✗ {file.module}: {text}"
  modify fun s => { s with others := s.others + 1 }

/-- Shows what has become of a test. -/
private def showOutcome (file : File) (test : TestInfo) (outcome : Outcome) : M Unit := do
  -- A test without a check only shows that nothing has failed, and perhaps its author has forgotten something.
  let checksNothing := outcome.failure?.isNone && outcome.checks == 0
  let missed := if outcome.failure?.isSome || checksNothing then [] else outcome.missed.eraseDups
  let note := if checksNothing then "no check, " else match missed with
    | [] => ""
    | [line] => s!"never came to the check in line {line}, "
    | lines => s!"never came to the checks in lines {", ".intercalate (lines.map toString)}, "
  let mark (failure? : Option String) := if failure?.isNone then "✓" else "✗"
  let mut text := s!"{mark outcome.failure?} {test.name} ({note}{outcome.milliseconds} ms)"
  for trap in outcome.traps do text := text ++ s!"\n  Note: {trap}"
  for (name, time, failure?) in outcome.steps do text := text ++ s!"\n  {mark failure?} {name} ({time} ms)"
  for line in outcome.output.splitOn "\n" do unless line.isEmpty do text := text ++ s!"\n  | {line}"
  if let some failure := outcome.failure? then text := text ++ "\n" ++ indented failure
  say text
  modify fun s => if outcome.failure?.isSome then { s with failed := s.failed.push (file, test) }
    else { s with passed := s.passed + 1, unchecked := s.unchecked + if checksNothing then 1 else 0 }

/-- Starts the process of a file. -/
private def startWorker (file : File) : IO Worker := do
  -- After a panic, Lean writes which of its functions called each other. That says nothing about a test.
  let backtrace := (← IO.getEnv "LEAN_BACKTRACE").getD "0"
  let child ← IO.Process.spawn {
    cmd := "sh"
    args := #["-c", "exec \"$0\" \"$@\" 3<&0 4>&1 </dev/null >&2", (← IO.appPath).toString, "--file", file.module.toString, file.compiled.toString,
      file.source.toString]
    env := #[("LEAN_BACKTRACE", backtrace)], stdin := .piped, stdout := .piped, stderr := .piped, setsid := true }
  let (answers, printed) := (← IO.mkRef #[], ← IO.mkRef #[])
  let reader (handle : IO.FS.Handle) (lines : IO.Ref (Array String)) := IO.asTask (prio := .dedicated) do
    repeat
      let line ← handle.getLine
      if line.isEmpty then break
      lines.modify (·.push line.trimAsciiEnd.toString)
  let readers := [← reader child.stdout answers, ← reader child.stderr printed]
  return { child, begun := ← IO.monoMsNow, answers, printed, readers }

/-- Writes a line to the process of a file. If this has ended, `lookAt` finds that out. -/
private def Worker.tell (worker : Worker) (line : String) : BaseIO Unit := do
  discard <| (do worker.child.stdin.putStrLn line; worker.child.stdin.flush : IO Unit).toBaseIO

/-- Reads what a process has said, and changes its file accordingly. -/
private def listen (file : File) (worker : Worker) : M (File × Worker) := do
  let mut (file, worker) := (file, worker)
  for line in ← worker.answers.modifyGet fun lines => (lines, #[]) do
    match Json.parse line >>= fromJson? (α := Message) with
    | .ok .ready => worker := { worker with isReady := true }; worker.tell (toJson (← read).codes).compress
    | .ok (.begins test) =>
      worker := { worker with isUsed := true }
      file := { file with running := file.running.map fun run => if run.test == test then { run with hasBegun := true } else run }
    | .ok (.ends test outcome) =>
      file := { file with running := file.running.filter (·.test != test) }
      if let some test := file.tests[test]? then showOutcome file test outcome
    | .error e => failFile file s!"this makes no sense: {line} ({e})"
  for line in ← worker.printed.modifyGet fun lines => (lines, #[]) do
    if (panicIn? line).isSome then
      failFile file s!"a panic outside of the tests, or in a thread that one of them has started\n  {line}"
    else unless line.isEmpty do
      -- After a crash there can be thousands of lines.
      worker := { worker with lines := worker.lines + 1 }
      if worker.lines ≤ 40 then say s!"{file.module}: {line}" else if worker.lines == 41 then say s!"{file.module}: …"
  return (file, worker)

/-- Gives up on a file whose tests cannot run at all. -/
private def giveUp (file : File) (why : String) : M File := do
  say s!"✗ {file.module}: this file cannot be loaded. {why}"
  for test in file.suspects ++ file.todo do if let some test := file.tests[test]? then modify fun s => { s with failed := s.failed.push (file, test) }
  return { file with todo := [], suspects := [], crash? := none, worker? := none }

/-- The process of a file has ended, although there was something to do. -/
private def crashed (file : File) (worker : Worker) (status : UInt32) : M File := do
  let killed := if status == 137 then ". Something has killed it, as the system does when there is no memory left" else ""
  let ended := s!"has ended, with the status {status}{killed}"
  let begun := file.running.filter (·.hasBegun)
  -- What has not begun has nothing to do with it.
  let file := { file with worker? := none, running := #[], todo := (file.running.filter (!·.hasBegun)).toList.map (·.test) ++ file.todo }
  match begun with
  | #[] =>
    if worker.isUsed then
      failFile file s!"the program that runs these tests {ended}, while it ran none. A thread may have done it that one of them has started"
      return file
    giveUp file s!"The program that tries it {ended}"
  | #[run] =>
    failTest file run.test ((← IO.monoMsNow) - run.begun) s!"the program that ran this test {ended}"
    return { file with crash? := none }
  | several =>
    return { file with suspects := several.toList.map (·.test) ++ file.suspects, crash? := s!"a program that ran {several.size} tests at a time {ended}" }

/-- Looks at the process of a file: what it has said, whether it has ended, and whether something takes too long. -/
private def lookAt (file : File) (worker : Worker) : M File := do
  let status? ← worker.child.tryWait
  if status?.isSome then
    -- What it has written last is still on its way. A program that a test has started can keep that open, and ends with the others of its group. (So
    -- soon no other process has the same number.)
    for _ in [0:30] do unless ← worker.readers.allM (IO.hasFinished ·) do IO.sleep 10
    discard <| worker.child.kill.toBaseIO
  let (file, worker) ← listen file worker
  if let some status := status? then
    return ← if worker.leaving?.isSome then return { file with worker? := none } else crashed file worker status
  let (now, limit) := (← IO.monoMsNow, (← read).options.limit * 1000 + 10000)
  let stop : M Unit := do discard <| worker.child.kill.toBaseIO; discard <| worker.child.wait
  -- It has nothing to do any more, and may wait for a program that a test has started.
  if worker.leaving?.any (now > · + 5000) then stop; return { file with worker? := none }
  if !worker.isReady && now > worker.begun + limit then stop; return ← giveUp file s!"That takes longer than {limit / 1000} s"
  -- A thread cannot be ended, but a process can.
  let endless := file.running.filter fun run => now > run.begun + limit
  unless endless.isEmpty do
    for run in endless do failTest file run.test (now - run.begun) "it does not end, although it waits for nothing in PocketIC"
    stop
    let again := file.running.filter fun run => !(now > run.begun + limit)
    return { file with worker? := none, running := #[], todo := again.toList.map (·.test) ++ file.todo }
  let mut running := #[]
  for run in file.running do
    let isLong := now > run.begun + 30000
    if isLong && !run.isLong then if let some test := file.tests[run.test]? then say s!"… {test.name}: it runs for 30 s already"
    running := running.push { run with isLong }
  return { file with worker? := some worker, running }

/-- Gives the process of a file tests to run, up to so many in all files, or tells it that there are none left. -/
private def order (file : File) (worker : Worker) (free : Nat) : M File := do
  if !worker.isReady || worker.leaving?.isSome then return file
  let mut (file, free) := (file, free)
  while free > 0 do
    let alone := !file.suspects.isEmpty
    if alone && !file.running.isEmpty then break
    let test :: rest := (if alone then file.suspects else file.todo) | break
    let ({ server, options, .. }, decl) := (← read, (file.tests[test]?.map (toString ·.decl)).getD "")
    worker.tell (toJson {
      test, decl, port := server.port.toNat, directory := server.directory.toString, limit := options.limit * 1000 : Order }).compress
    file := { file with running := file.running.push { test, begun := ← IO.monoMsNow } }
    file := if alone then { file with suspects := rest } else { file with todo := rest }
    free := free - 1
  if file.isDone then
    worker.tell ""
    file := { file with worker? := some { worker with leaving? := some (← IO.monoMsNow) } }
  return file

/-- Runs all tests. `above` are the Lakes that have started this program. -/
private def runAll (above : List String) : M Unit := do
  let jobs := (← read).options.jobs
  let mut last ← IO.monoMsNow
  -- It looks for the Lakes at once, since they can have ended while the tests were compiled.
  let mut looked := 0
  repeat
    -- This program has stood still, as after Ctrl-Z, and the others have not. What they have said meanwhile counts before any limit.
    if (← IO.monoMsNow) > last + 1000 then IO.sleep 300
    last ← IO.monoMsNow
    for i in [0:(← get).files.size] do
      if let some file := (← get).files[i]? then if let some worker := file.worker? then setFile i (← lookAt file worker)
    let now ← IO.monoMsNow
    if now > looked + 1000 then
      looked := now
      unless (← lakes) == above do throw (.userError "the program that has started the tests has ended, and so the tests end too")
    for i in [0:(← get).files.size] do
      let running := (← get).files.foldl (· + ·.running.size) 0
      if let some file := (← get).files[i]? then
        if let some worker := file.worker? then setFile i (← order file worker (jobs - running))
        else if file.isDone then
          if let some crash := file.crash? then
            failFile file s!"{crash}. It did not when they ran one at a time"
            setFile i { file with crash? := none }
        -- Each process has the memory that Lean needs to load a file.
        else if ((← get).files.filter fun file => file.worker?.any (·.leaving?.isNone)).size < min 6 jobs then
          setFile i { file with worker? := some (← startWorker file) }
    if (← get).files.all fun file => file.isDone && file.worker?.isNone && file.crash?.isNone then break
    IO.sleep 5

/-- Runs the tests that the arguments ask for. -/
unsafe def main (args : List String) : IO UInt32 := do
  if let ["--file", module, compiled, source] := args then return ← runFile module.toName compiled source
  let options ← match Options.parse { jobs := ← usualJobs } args with
    | .ok options => pure options
    | .error e => IO.eprintln e; return 2
  if options.help then say usage; return 0
  if let some value ← IO.getEnv "WASM64" then unless ["", "0", "1"].contains value do
    IO.eprintln s!"WASM64 is {value.quote}, but only WASM64=1 gives canisters 64-bit addresses"
    return 2
  -- Before anything is compiled, or this would not notice if they end meanwhile.
  let above ← lakes
  let files ← match ← findFiles options with
    | .ok files => pure files
    | .error status => return status
  let all := files.flatMap fun file => (file.todo.toArray.filterMap (file.tests[·]?)).map (file, ·)
  if options.list then
    for (file, test) in all do say s!"{file.place test}: {test.name}"
    return 0
  let some codes ← findCodes files | return 1
  let begin ← IO.monoMsNow
  -- Tests without a canister need no server, but nothing says so before they run.
  let server ← PocketIC.Server.start
  let state ← IO.mkRef { files : State }
  try
    runAll above { options, codes, server } state
  finally
    -- Also if something has gone wrong here.
    for file in (← state.get).files do if let some worker := file.worker? then discard <| worker.child.kill.toBaseIO
    server.stop
  let { passed, unchecked, failed, others, .. } ← state.get
  if failed.size > 0 && all.size > 10 then
    say "\nFailed:"
    for (file, test) in failed.qsort fun (a, x) (b, y) => a.name < b.name || a.name == b.name && x.line < y.line do
      say s!"  {file.place test}: {test.name}"
  let count := passed + failed.size
  let withoutCheck := if unchecked == 0 then "" else s!" ({unchecked} without a check)"
  let besides := match others with
    | 0 => ""
    | 1 => ", 1 failure that belongs to no test"
    | n => s!", {n} failures that belong to no test"
  let (plural, addresses) := (if count == 1 then "" else "s", if wasm64 then ", with 64-bit addresses" else "")
  say s!"{count} test{plural}, {passed} passed{withoutCheck}, {failed.size} failed{besides}, {(← IO.monoMsNow) - begin} ms{addresses}"
  return if failed.isEmpty && others == 0 then 0 else 1

end IC.Test.Run

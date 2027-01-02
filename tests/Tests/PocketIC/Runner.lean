/-
The program behind `lake test`, and what it says of tests that are wrong. Those are in the folder `wrong`, a package of its own.
-/
import IC.Test
import Tests.Lake
open IC.Test System

/-- The folder with the tests that are wrong on purpose. -/
def wrong : FilePath := "wrong"

/-- Compiles them. -/
def compile : TestM Unit := prepare wrong #["laconic/testProgram", "Tests", s!"+Till:{facet}"]

/-! ## What comes of each test -/

/-- The words of a text, with one space between them. -/
def words (text : String) : String := " ".intercalate ((text.split Char.isWhitespace).toStringList.filter (!·.isEmpty))

/-- What the comments in a file say of its tests: the name of each, whether it passes, and what the runner says. -/
def expectations (file : String) : TestM (List (String × Bool × String)) := do
  let text ← IO.FS.readFile (wrong / "Tests" / s!"{file}.lean")
  let found := (text.splitOn "\n/-- ").tail.filterMap fun piece => match piece.splitOn " -/\ntest \"" with
    | [comment, rest] => some ((rest.splitOn "\"").head!, comment.startsWith "✓", words (comment.drop 1).toString)
    | _ => none
  check found.length == (text.splitOn "\ntest \"").length - 1
  return found

/-- What the runner says of each test: from the line with its mark up to the next line that is not indented. -/
def reports (printed : String) : List String := Id.run do
  let mut found := #[]
  let mut isOne := false
  for line in printed.splitOn "\n" do
    if line.startsWith "✓ " || line.startsWith "✗ " then
      found := found.push line
      isOne := true
    else if isOne && (line.isEmpty || line.startsWith "  ") then found := found.modify (found.size - 1) (s!"{·}\n{line}")
    else isOne := false
  return found.toList

/-- Runs the tests in these files, and compares what comes of each with its comment. Gives all that the runner has printed. -/
def compare (files : List String) (options : List String := []) : TestM String := do
  compile
  let (status, printed) ← lake wrong (#["test", "--"] ++ (files.map (s!"+Tests.{·}")).toArray ++ options.toArray)
  let expected ← files.flatMapM expectations
  let reports := reports printed
  let mut problems := #[]
  for (name, passes, text) in expected do
    let mark := if passes then "✓" else "✗"
    let [report] := reports.filter (·.startsWith s!"{mark} {name} (") | fail s!"this should have one report that begins with {mark} {name}:\n{printed}"
    -- What nobody expects is wrong too: a test that has seen a trap needs no note about it.
    unless mentions (words report) text && (text.contains "Note:" || !report.contains "Note:") do problems := problems.push s!"{report}\n  expected: {text}"
  unless problems.isEmpty do fail ("\n".intercalate problems.toList)
  let passed := (expected.filter (·.2.1)).length
  check mentions printed s!"{expected.length} tests, {passed} passed… {expected.length - passed} failed"
  check status == 1
  return printed

/-- What it says of some of them, with all lines and spaces. -/
def toTheLetter : List String := ["✗ both sides, and the variables
  Tests/Checks.lean:23: check (← till.add 5) == n + 1
    left:  5
    right: 6
    n:     5", "✗ what a round of a loop has calculated
  Tests/Checks.lean:101: check sum < 10
    left:   12
    right:  10
    amount: 3
    twice:  6", "✗ a call that traps
  Tests/Answers.lean:17: till.subtract 100
  `subtract` trapped, called by the anonymous user: there are only 0"]

test "what the runner says of tests that are wrong" do
  let printed ← compare ["Answers", "Canisters", "Checks", "Panics", "Programs", "Web"]
  -- Some of them to the letter, but for the times.
  let found := (reports printed).map fun report => (withoutTimes report).trimAscii.toString
  for report in toTheLetter do check found.contains report
  -- They end in any order, but the list of failures has that of the files.
  let list := ((printed.splitOn "\nFailed:\n").getLast!.splitOn "\n").filterMap fun line => match (line.splitOn ":").take 2 with
    | [file, line] => line.toNat?.map (file, ·)
    | _ => none
  check list.length > 60
  -- What a failure shows can go wrong too, and that is not another failure.
  check !printed.contains "to no test"
  check list == list.mergeSort fun (a, i) (b, j) => a < b || a == b && i ≤ j

test "tests that take too long, or whose process ends" do
  discard <| compare ["Endless", "Exit", "Killed"] (options := ["--limit", "10"])

test "a function that calls itself without an end" do
  -- When the stack is full, Lean writes out a million calls, which takes ten seconds. The runner shows only the first of them.
  let printed ← compare ["Recursion"] (options := ["--limit", "100"])
  check (printed.splitOn "\n").length < 200

test "a test that runs when the one beside it has to be ended" do
  discard <| compare ["Beside"] (options := ["--limit", "10", "--jobs", "2"])

test "what goes wrong and belongs to no test" do
  let printed ← compare ["Once", "Thread"] (options := ["--limit", "10", "--jobs", "4"])
  check mentions printed "✗ Tests.Once: a program that ran 2 tests at a time has ended, with the status 137…It did not when they ran one at a time"
  check mentions printed "✗ Tests.Thread: a panic outside of the tests, or in a thread that one of them has started\n  Error: index out of bounds"
  check mentions printed "4 tests, 4 passed, 0 failed, 2 failures that belong to no test"
  check !printed.contains "backtrace"

test "a file that cannot be loaded" do
  compile
  let (status, printed) ← lake wrong #["test", "--", "+Tests.Unloadable"]
  check status == 1
  check mentions printed "this file needs something that is not there…✗ Tests.Unloadable: this file cannot be loaded…1 test, 0 passed, 1 failed"

test "PocketIC ends while tests use it" do
  discard <| compare ["NoServer"]

test "PocketIC hangs" do
  discard <| compare ["StoppedServer"] (options := ["--limit", "10"])

/-! ## Runs that are killed, and programs that go on -/

test "a program that goes on in a session of its own is all that is left of a run" do
  compile
  let run := "lake test -- +Tests.Programs 'in a session of its own'"
  -- The second one ends with an error, since nobody takes the line that it writes after the test.
  for command in [run, s!"{run} | true"] do
    let mark ← newMark "rest"
    let { exitCode, .. } ← IO.Process.output { cmd := "sh", args := #["-c", command], cwd := wrong, env := marked mark }
    check exitCode == 0
    -- It sleeps for a minute. So nothing has waited for it.
    let left ← processes mark
    for (id, _) in left do kill #["-KILL", id]
    check left.map (fun (_, command) => (command.take 8).toString) == ["sleep 60"]

/-- Starts tests that do not end by themselves, does something to them, and waits until nothing is left of them. -/
def leavesNothing (mark : String) (command : IO.Process.SpawnArgs) (act : (lake runner : String) → IO Unit) : TestM Unit := do
  compile
  let mark ← newMark mark
  let child ← IO.Process.spawn { command with cwd := wrong, stdout := .null, stderr := .null, setsid := true, env := marked mark }
  -- Then the test has started its programs.
  let running ← waitForProcesses mark 3 (·.startsWith "sleep 7777")
  let runner := running.filter fun (_, command) => ((command.splitOn " ").head!.endsWith "testProgram") && !command.contains " --file "
  check runner.length == 1
  act (toString child.pid) (runner.head!.1)
  discard <| child.wait
  nothingIsLeft mark

def runForEver : IO.Process.SpawnArgs := { cmd := "lake", args := #["test", "--", "+Tests.Left"] }

test "nothing is left if the runner is killed" do leavesNothing "kill" runForEver fun _ runner => kill #["-KILL", runner]
test "nothing is left if the runner is asked to end" do leavesNothing "term" runForEver fun _ runner => kill #["-TERM", runner]
test "nothing is left after Ctrl-C" do leavesNothing "int" runForEver fun lake _ => do
  -- In the background of a script, a shell lets programs ignore this signal, and then another one has to do. Which ones they ignore
  -- is a hexadecimal number, with the second bit for this one.
  let { stdout, .. } ← IO.Process.output { cmd := "ps", args := #["-o", "ignored=", "-p", lake] }
  kill #[if "2367abefABEF".contains stdout.trimAscii.back then "-TERM" else "-INT", "--", s!"-{lake}"]
test "nothing is left if only Lake is killed" do leavesNothing "lake" runForEver fun lake _ => kill #["-KILL", lake]
test "nothing is left if only the program is killed that has started Lake, which is Lake too" do
  leavesNothing "above" { runForEver with args := #["env", "lake"] ++ runForEver.args } fun lake _ => kill #["-KILL", lake]

test "no test runs if only Lake is killed while they compile" do
  let tests := "import IC.Test
run_cmd (IO.sleep 4000 : IO Unit)
test \"it leaves a file\" do IO.FS.writeFile \"ran\" \"\"
"
  withProject [("Tests.lean", tests), ("lakefile.toml", (← lakefile) ++ testLibrary)] fun folder => do
    let mark ← newMark "compiling"
    let child ← IO.Process.spawn {
      cmd := "lake", args := #[s!"--packages={(← library) / "lake-manifest.json"}", "test"], cwd := folder
      stdout := .null, stderr := .null, setsid := true, env := marked mark }
    discard <| waitForProcesses mark 1 (·.contains "/Tests.lean ")
    kill #["-KILL", toString child.pid]
    discard <| child.wait
    nothingIsLeft mark
    check !(← (folder / "ran").pathExists)

test "nothing is left of a file if the runner ends right after an order" do
  compile
  let (folder, program) := (← IO.FS.realPath wrong, (← library) / ".lake" / "build" / "bin" / "testProgram")
  let mark ← newMark "order"
  IO.FS.withTempDir fun directory => do
    let answers := (directory / "answers").toString
    discard <| IO.Process.output { cmd := "mkfifo", args := #[answers] }
    -- What the runner writes to such a process. This reads only its first two answers: it has loaded the file, and the test begins.
    let reader ← IO.Process.spawn { cmd := "head", args := #["-n", "2", answers], stdout := .piped }
    let file ← IO.Process.spawn {
      cmd := "sh", args := #["-c", "exec \"$0\" \"$@\" 3<&0 4>\"$ANSWERS\" </dev/null", program.toString, "--file", "Tests.Left",
        (folder / ".lake" / "build" / "lib" / "lean" / "Tests" / "Left.olean").toString, (folder / "Tests" / "Left.lean").toString]
      stdin := .piped, stdout := .null, stderr := .null, setsid := true, env := #[("LACONIC_RUN", mark), ("ANSWERS", answers)] }
    let test := toString (Lean.mkPrivateNameCore `Tests.Left (.mkSimple "test: programs that do not end"))
    let order := Lean.Json.mkObj [("test", 0), ("decl", test), ("port", 1), ("directory", ""), ("limit", 1_000_000)]
    let tell (line : String) : IO Unit := do file.stdin.putStrLn line; file.stdin.flush
    tell "[]"
    tell order.compress
    check mentions (← reader.stdout.readToEnd) "ready…begins"
    discard <| waitForProcesses mark 3 (·.startsWith "sleep 7777")
    -- Nobody hears any more that this one begins.
    tell order.compress
    nothingIsLeft mark

test "a runner that stands still for a while, as after Ctrl-Z" do
  compile
  expectLake wrong #["test", "--", "+Tests.Standstill", "--limit", "10"] 0 "✓ the runner stands still while this runs…1 test, 1 passed, 0 failed"

/-
Lake in other projects, for tests of what the users of this library see.
-/
import IC.Test
open IC.Test System

/-- The folder of the library. Tests run in the folder of their package, which is `tests`. -/
def library : IO FilePath := IO.FS.realPath ".."

/-- What a program in another project must not know of the Lake that has started these tests. -/
def nothingOfOurs : Array (String × Option String) := #[("LEAN_PATH", none), ("LEAN_SRC_PATH", none)]

/-- Runs Lake in this folder, with the packages that the library has already. Gives the status, and all that was printed. -/
def lake (folder : FilePath) (arguments : Array String) (env : Array (String × Option String) := #[]) : IO (UInt32 × String) := do
  let arguments := #[s!"--packages={(← library) / "lake-manifest.json"}"] ++ arguments
  let { exitCode, stdout, stderr } ← IO.Process.output { cmd := "lake", args := arguments, cwd := folder, env := nothingOfOurs ++ env }
  return (exitCode, stdout ++ stderr)

/-- Runs Lake, and compares its status, and the parts of what it prints. -/
def expectLake (folder : FilePath) (arguments : Array String) (status : UInt32) (parts : String := "") (env : Array (String × Option String) := #[]) :
    TestM Unit := do
  let (found, printed) ← lake folder arguments env
  unless found == status && mentions printed parts do
    fail s!"`lake {" ".intercalate arguments.toList}` has the status {found}, and should have {status}. It should mention: {parts}\n{printed}"
  check found == status

/-- What the runner prints, without the times, and as with 32-bit addresses. -/
def withoutTimes (report : String) : String := "\n".intercalate <| (report.splitOn "\n").map fun line =>
  let line := line.replace ", with 64-bit addresses" ""
  if line.endsWith " ms)" then " (".intercalate ((line.splitOn " (").dropLast)
  else if line.endsWith " ms" then ", ".intercalate ((line.splitOn ", ").dropLast)
  else line

/-- The name of the facet for a canister with the addresses that these tests want. -/
def facet : String := if Internal.wasm64 then "canister64" else "canister"

initialize prepared : Std.Mutex (List String) ← Std.Mutex.new []

/-- Compiles something of a package once, although several tests need it at the same time: only one Lake may write its files. -/
def prepare (folder : FilePath) (targets : Array String) : TestM Unit := prepared.atomically do
  if (← get).contains folder.toString then return
  -- The tests of other files run in other processes.
  IO.FS.createDirAll (folder / ".lake")
  let lock ← IO.FS.Handle.mk (folder / ".lake" / "tests.lock") .write
  lock.lock
  let (status, printed) ← lake folder (#["build"] ++ targets)
  lock.unlock
  if status != 0 then fail printed
  modify (folder.toString :: ·)

/-- What a project of a user takes from the library. -/
def prepareLibrary : TestM Unit := do prepare (← library) #["IC", "IC.Test", "ic", "testProgram"]

/-- A project such as that of a user, with these files, in a folder that is gone after `act`. -/
def withProject (files : List (String × String)) (act : FilePath → TestM α) : TestM α := do
  let root ← library
  prepareLibrary
  IO.FS.withTempDir fun folder => do
    for (name, text) in ("lean-toolchain", ← IO.FS.readFile (root / "lean-toolchain")) :: files do
      IO.FS.createDirAll ((folder / name).parent.getD folder)
      IO.FS.writeFile (folder / name) text
    act folder

/-- The beginning of the lakefile of such a project. -/
def lakefile : IO String := do
  let root ← library
  return s!"name = \"project\"\ntestDriver = \"laconic/testRunner\"\npackagesDir = \"{root / ".lake" / "packages"}\"\n\n\
    [[require]]\nname = \"laconic\"\npath = \"{root}\"\n\n"

/-- And the end of it, for its tests. -/
def testLibrary (needs : String := "") : String := s!"[[lean_lib]]\nname = \"Tests\"\n{needs}\n"

/-! ## Processes -/

def kill (arguments : Array String) : IO Unit := do discard <| IO.Process.output { cmd := "kill", args := arguments }

/-- A mark for a run of Lake: a variable of its environment, which all programs have that it starts. -/
def newMark (name : String) : IO String := return s!"{name}-{← IO.monoNanosNow}"

/-- What a program in another project gets with this mark. -/
def marked (mark : String) : Array (String × Option String) := nothingOfOurs.push ("LACONIC_RUN", mark)

/-- The processes with this mark: the number and the command of each. -/
def processes (mark : String) : IO (List (String × String)) := do
  let { stdout, .. } ← IO.Process.output { cmd := "ps", args := #["axeww", "-o", "pid=,command="] }
  return ((stdout.splitOn "\n").filter (·.contains s!"LACONIC_RUN={mark}")).map fun line =>
    let line := line.trimAscii.toString
    ((line.splitOn " ").head!, (line.drop (line.splitOn " ").head!.length).trimAscii.toString)

/-- Waits for up to a minute until so many of the processes with this mark have such a command, and gives all of them. -/
def waitForProcesses (mark : String) (count : Nat) (isOne : (command : String) → Bool) : TestM (List (String × String)) := do
  let mut running := []
  for _ in [0:600] do
    running ← processes mark
    if (running.filter (isOne ·.2)).length == count then break
    IO.sleep 100
  check (running.filter (isOne ·.2)).length == count
  return running

/-- Checks that nothing with this mark is left within ten seconds. -/
def nothingIsLeft (mark : String) : TestM Unit := do
  let mut running := []
  for _ in [0:100] do
    running ← processes mark
    if running.isEmpty then break
    IO.sleep 100
  -- If there are some, they do not have to stay for ever.
  for (id, _) in running do kill #["-KILL", id]
  check (running.map fun (_, command) => (command.take 100).toString) == []

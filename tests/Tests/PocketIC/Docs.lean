/-
The documentation: its code and its commands.
-/
import IC.Test
import Tests.Lake
open IC.Test System

/-- A file of the repository. -/
def read (file : String) : IO String := do IO.FS.readFile ((← library) / file)

/-- The contents of the code blocks of a language. -/
def blocks (text language : String) : List String := Id.run do
  let mut found := #[]
  let mut block? := none
  for line in text.splitOn "\n" do
    match block? with
    | none => if line.startsWith "```" then block? := some (line.drop 3 == language, "")
    | some (isWanted, block) =>
      if line != "```" then block? := some (isWanted, s!"{block}{line}\n") else
      if isWanted then found := found.push block
      block? := none
  return found.toList

/-- The chapters of a text, and the title of each. -/
def chapters (text : String) : List (String × String) := (text.splitOn "\n## ").map fun chapter => ((chapter.splitOn "\n").head!, chapter)

/-- A chapter of the guide. -/
def chapter (title : String) : TestM String := do
  let some (_, text) := (chapters (← read "docs/guide.md")).find? (·.1 == title) | fail s!"the guide has no chapter `{title}`"
  return text

/-- The lakefile of the guide's first canister. It does not take the library that is on GitHub, but this one, with the packages that it has already. -/
def guideLakefile : TestM String := do
  let lakefile :: _ := blocks (← chapter "A first canister") "toml" | fail "there is no lakefile"
  let (name, published) := ("name = \"greeter\"\n", "git = \"https://github.com/basvandijk/laconic\"\nrev = \"main\"\n")
  check lakefile.startsWith name
  check lakefile.contains published
  let root ← library
  return (lakefile.replace name s!"{name}packagesDir = \"{root / ".lake" / "packages"}\"\n").replace published s!"path = \"{root}\"\n"

test "the tests in the guide" do
  let guide ← chapter "Tests"
  let [first, more] := (blocks guide "lean").filter (·.contains "import_canister") | fail "these are not the tests in the guide"
  let driver :: library :: _ := blocks guide "toml" | fail "there is no lakefile"
  let main := (blocks (← chapter "A first canister") "lean").head!
  let bank := s!"import IC\n{(blocks (← chapter "Errors") "lean").head!}\nexport_canister\n"
  let shop := (blocks (← chapter "What the system can do for you") "lean").head!
  -- The library `Main` is the last thing in the lakefile.
  let lakefile := ((← guideLakefile).replace "\npackagesDir" s!"\n{driver}packagesDir") ++ "roots = [\"Main\", \"Bank\", \"Shop\"]\n\n" ++ library
  withProject [("lakefile.toml", lakefile), ("Main.lean", main), ("Bank.lean", bank), ("Shop.lean", shop), ("Tests.lean", s!"{first}\n{more}")] fun folder => do
    let (status, printed) ← lake folder #["test"]
    unless status == 0 do fail printed
    check mentions printed "4 tests, 4 passed, 0 failed"
    let passes :: fails :: _ := blocks guide "" | fail "the guide does not show what is printed"
    IO.FS.writeFile (folder / "Tests.lean") first
    -- Tests run at the same time, so any of them can be the first to end.
    let lines (report : String) := ((withoutTimes report).trimAscii.toString.splitOn "\n").mergeSort
    check lines (← lake folder #["test"]).2 == lines passes
    IO.FS.writeFile (folder / "Main.lean") (main.replace "\nstate greeting" "\ntransient state greeting")
    let (status, printed) ← lake folder #["test"]
    check status == 1
    check (withoutTimes printed).contains (withoutTimes fails).trimAscii

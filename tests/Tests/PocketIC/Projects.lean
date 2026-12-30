/-
`lake test` in projects of users: its arguments, and what it says if something in the lakefile or in the files is not right.
-/
import IC.Test
import Tests.Lake
open IC.Test System

/-- A canister that counts. This is the name of the method that adds something. -/
def counter (add := "add") : String := s!"import IC
open IC (Read Update)

state count : Nat := 0
@[query] def get : Read Nat := count.get
@[update] def {add} (n : Nat) : Update Nat := do count.modify (· + n); count.get

export_canister
"

def countsTwice : String := "import IC.Test
open IC.Test (deploy)

import_canister Counter from Main

test \"it counts\" do
  let counter ← deploy Counter
  check (← counter.add 5) == 5

test \"it goes on where it was\" do
  let counter ← deploy Counter
  counter.add 5
  check (← counter.add 5) == 10
"

/-- Runs `lake test` with these arguments, and compares its status, and the parts of what it prints. -/
def expectRun (folder : FilePath) (status : UInt32) (parts : String) (arguments : Array String := #[]) (env : Array (String × Option String) := #[]) :
    TestM Unit := expectLake folder (#["test"] ++ if arguments.isEmpty then #[] else #["--"] ++ arguments) status parts env

def mainLibrary := "[[lean_lib]]\nname = \"Main\"\n\n"

test "a lakefile that is not complete" do
  withProject [("Main.lean", counter), ("lakefile.toml", (← lakefile) ++ mainLibrary)] fun folder => do
    expectRun folder 1 "There are no tests. Write some into Tests.lean"
    IO.FS.writeFile (folder / "Tests.lean") countsTwice
    expectRun folder 1 "The lakefile needs a library for the tests, which names the library of each canister that they use:…needs = [\"Main\"]"
    IO.FS.writeFile (folder / "lakefile.toml") ((← lakefile) ++ mainLibrary ++ testLibrary "")
    expectRun folder 1 "Tests.lean:4…`Main` is not compiled. If it is a file of this project…needs = [\"Main\"]"
    IO.FS.writeFile (folder / "Tests.lean") "import IC.Test\n"
    expectRun folder 1 "There are no tests in Tests"
    expectRun folder 1 "There is no file Tests/Nothing.lean" #["+Tests.Nothing"]

test "a canister that has changed since the tests were compiled" do
  let withNeeds := (← lakefile) ++ mainLibrary ++ testLibrary "needs = [\"Main\"]"
  withProject [("Main.lean", counter), ("Tests.lean", countsTwice), ("lakefile.toml", withNeeds)] fun folder => do
    let write (file text : String) : IO Unit := IO.FS.writeFile (folder / file) text
    expectRun folder 0 "Tests.lean:6: it counts\nTests.lean:10: it goes on where it was" #["--list"]
    -- Without `needs`, Lake does not compile the tests again.
    write "lakefile.toml" ((← lakefile) ++ mainLibrary ++ testLibrary "")
    write "Main.lean" (counter "increase")
    expectRun folder 1 "Compiling Main, which can take a minute…The interface of `Main` is not the one that the tests were compiled with…needs = [\"Main\"]"
    write "lakefile.toml" withNeeds
    expectRun folder 1 "Tests.lean:8…`Counter.add`"
    write "Tests.lean" (countsTwice.replace "counter.add" "counter.increase")
    expectRun folder 0 "✓ it…2 tests, 2 passed, 0 failed"

test "tests that import a file of the canister" do
  let fee := "import IC
open IC (Update)

def fee : Nat := 10_000
state sold : Nat := 0
def sell : Update Nat := do sold.modify (· + 1); return fee
"
  let main := "import IC
import Fee
open IC (Update)

@[update] def buy : Update Nat := sell

export_canister
"
  let tests := "import IC.Test
import Fee
open IC.Test (deploy)

import_canister Shop from Main

test \"the fee\" do
  let shop ← deploy Shop
  check (← shop.buy) == fee
  check fee == 10_000
"
  let library := "[[lean_lib]]\nname = \"Main\"\nroots = [\"Main\", \"Fee\"]\n\n"
  -- Another package has tests too. They were compiled, but nobody can read this file.
  let other := "[[require]]\nname = \"other\"\npath = \"other\"\n\n"
  let others := [("other/lakefile.toml", "name = \"other\"\n"), ("other/.lake/build/lib/lean/Tests.olean", ""), ("elsewhere/Tests.lean", "")]
  let own := [("Main.lean", main), ("Fee.lean", fee), ("Tests.lean", tests), ("lakefile.toml", (← lakefile) ++ other ++ library ++ testLibrary "needs = [\"Main\"]")]
  withProject (own ++ others) fun folder => do
    expectRun folder 0 "✓ the fee…1 test, 1 passed, 0 failed"
    -- From another folder, which has such a file too.
    expectLake (folder / "elsewhere") #["--dir=..", "test"] 0 "✓ the fee…1 test, 1 passed, 0 failed"
    -- There a path to PocketIC is one from that folder.
    expectLake (folder / "elsewhere") #["--dir=..", "test"] 1 "elsewhere/bin/pocket-ic does not run" (env := #[("POCKET_IC_BIN", some "bin/pocket-ic")])

test "a file that is compiled again while the tests run" do
  let first := "import IC.Test
open IC.Test
test \"another file changes\" do
  let file : System.FilePath := \"Tests/Second.lean\"
  IO.FS.writeFile file (((← IO.FS.readFile file).replace \"-- new\" \"test \\\"new\\\" do check 1 == 1\").replace \"\\\"gone\\\"\" \"\\\"old\\\"\")
  let { exitCode, .. } ← IO.Process.output { cmd := \"lake\", args := #[\"build\", \"+Tests.Second\"] }
  check exitCode == 0
"
  let second := "import IC.Test
open IC.Test
-- new
test \"this fails\" do check 1 == 2
test \"this passes\" do check 1 == 1
test \"gone\" do check 1 == 1
"
  withProject [("Tests/First.lean", first), ("Tests/Second.lean", second), ("lakefile.toml", (← lakefile) ++ testLibrary "globs = [\"Tests.+\"]")] fun folder =>
    expectRun folder 1 "✓ another file changes…✗ this fails…✓ this passes…✗ gone (0 ms)\n  This test is not there any more…4 tests, 2 passed, 2 failed" #["--jobs", "1"]

test "a canister that is no part of the project" do
  let own : FilePath := "Tests" / "PocketIC" / "did"
  let did ← IO.FS.readFile (own / "token.did")
  let tests (name : String) := s!"import IC.Test
open IC.Test
import_canister {name} from \"../token.did\" \"../token.wasm\"
test \"it is installed\" do
  let token ← deploy {name} \{ name := \"Gold\", decimals := 8 }
  -- Its interface has a type from another file. The module has no methods.
  expectReject \"has no update method\" (ask token \"mint\" [.principalOf developer, .nat 5])
"
  let both := "import Tests.Coin
import Tests.Token
open IC (Call)
open IC.Test (developer)
def both (coin : Coin) (token : Token) : Call Coin.Outcome × Call Token.Outcome := (coin.mint developer 5, token.mint developer 5)
test \"both\" do check (both ⟨developer⟩ ⟨developer⟩).1.method == \"mint\"
"
  -- Two files can use the same names. If they do not, a third one can import both.
  withProject [("token.did", "import \"amount.did\";\n" ++ did.replace "principal, nat)" "principal, Amount)"), ("amount.did", "type Amount = nat;\n"),
      ("Tests/Token.lean", tests "Token"), ("Tests/2-more.lean", tests "Token"), ("Tests/Coin.lean", tests "Coin"), ("Tests/Both.lean", both),
      -- An editor makes such a file while somebody changes the other one.
      ("Tests/.#Token.lean", "This is no Lean."),
      ("lakefile.toml", (← lakefile) ++ testLibrary "")] fun folder => do
    IO.FS.writeBinFile (folder / "token.wasm") (← IO.FS.readBinFile (own / "empty.wasm"))
    expectRun folder 0 "4 tests, 4 passed, 0 failed"
    -- Lean does not read the last part of this module's name.
    expectRun folder 0 "Tests/2-more.lean:…: it is installed" #["+Tests/2-more.lean", "--list"]
    IO.FS.writeFile (folder / "token.did") (did.replace "mint" "burn")
    expectRun folder 1 "token.did has changed since Tests/2-more.lean was compiled…[[input_file]]…path = \"…token.did\"…needs = [\"token\"]"

test "the arguments of `lake test`" do
  -- `Runner.lean` is for the tests in this folder. Those in `Programs` pass.
  let wrong : FilePath := "wrong"
  prepare wrong #["laconic/testProgram", "Tests", s!"+Till:{facet}"]
  let programs := #["+Tests.Programs"]
  expectRun wrong 0 "Tests/Programs.lean:…: a program that prints" (programs ++ #["--list"])
  -- Capitals do not matter, and one of the words is enough.
  expectRun wrong 0 "2 tests, 2 passed" (programs ++ #["PRINTS WITHOUT", "that reads its input", "--jobs", "1", "--limit", "100"])
  -- The same file twice is one.
  expectRun wrong 0 "1 test, 1 passed" (programs ++ programs ++ #["prints without"])
  -- A file has a name as a module, and as a file.
  for file in ["Tests.Programs", "Tests/Programs.lean", "+Tests/Programs.lean"] do
    expectRun wrong 0 "Tests/Programs.lean:…: a program that prints" #[file, "--list"]
  expectRun wrong 3 "No test in the folder `wrong` has such a name" #["no such word"]
  expectRun wrong 0 "1 test, 1 passed, 0 failed, … ms, with 64-bit addresses" (programs ++ #["prints without"]) (env := #[("WASM64", "1")])
  -- Lake has no part in the rest.
  let runner := (← library) / ".lake" / "build" / "bin" / "testProgram"
  for (arguments, status, parts) in [
      (#["--help"], 0, "lake test -- [word…]…WASM64=1"),
      (#["-h"], 0, "lake test -- [word…]"),
      (#["+"], 2, " is not the name of a module, such as Tests.Ledger"),
      (#["--job", "1"], 2, "There is no option --job…lake test -- [word…]"),
      (#["--jobs"], 2, "--jobs needs a number"),
      (#["--limit", "many"], 2, "many is not a number")] do
    let { exitCode, stdout, stderr } ← IO.Process.output { cmd := runner.toString, args := arguments }
    check exitCode == status
    check mentions (stdout ++ stderr) parts
  let { exitCode, stderr, .. } ← IO.Process.output { cmd := runner.toString, args := #["--list"], env := #[("WASM64", "true")] }
  check exitCode == 2
  check mentions stderr "WASM64 is \"true\", but only WASM64=1"

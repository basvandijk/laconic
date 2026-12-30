/-
The documentation: its links, its code, and the commands of the guide.
-/
import IC.Test
import Lean.Data.Json
import Tests.Lake
open IC (Call PocketIC remote)
open IC.Test System

/-! ## Texts -/

/-- A file of the repository. -/
def read (file : String) : IO String := do IO.FS.readFile ((← library) / file)

/-- The contents of the code blocks of a language, and with `none` the lines outside of all blocks. -/
def partsOf (text : String) (language? : Option String) : List String := Id.run do
  let mut found := #[]
  let mut block? := none
  for line in text.splitOn "\n" do
    match block? with
    | none => if line.startsWith "```" then block? := some (some (line.drop 3).toString == language?, "") else
      if language?.isNone then found := found.push line
    | some (isWanted, block) =>
      if line != "```" then block? := some (isWanted, s!"{block}{line}\n") else
      if isWanted then found := found.push block
      block? := none
  return found.toList

def blocks (text language : String) : List String := partsOf text (some language)

/-- The chapters of a text, and the title of each. -/
def chapters (text : String) : List (String × String) := (text.splitOn "\n## ").map fun chapter => ((chapter.splitOn "\n").head!, chapter)

/-- A chapter of the guide. -/
def chapter (title : String) : TestM String := do
  let some (_, text) := (chapters (← read "docs/guide.md")).find? (·.1 == title) | fail s!"the guide has no chapter `{title}`"
  return text

/-- The first one that has this in it. -/
def having (part : String) (texts : List String) : TestM String := do
  let some text := texts.find? (·.contains part) | fail s!"there is no code with `{part}`"
  return text

/-- Where links lead that are no addresses: `[…](file)`, `[…](#chapter)`, and the pictures `src="file"`. -/
def links (text : String) : List String :=
  let text := "\n".intercalate (partsOf text none)
  let upToEnd (rest : String) := (rest.takeWhile fun (c : Char) => !(")\" \n".contains c)).toString
  let found := ["](", " src=\"", " srcset=\""].flatMap fun start => (text.splitOn start).tail.map upToEnd
  found.filter fun link => !link.isEmpty && !link.contains ':'

/-- What a link to a heading has after `#`, on GitHub and on the website. -/
def anchor (heading : String) : String :=
  let words := heading.toLower.toList.filter fun c => c.isAlphanum || c == ' ' || c == '-' || c == '_'
  String.ofList (words.map fun c => if c == ' ' then '-' else c)

test "links in the documentation lead somewhere" do
  let mut missing := #[]
  for file in ["README.md", "docs/design.md", "docs/guide.md", "lasm/docs/IC.md", "logo/README.md"] do
    for link in links (← read file) do
      let (path, anchor?) := match link.splitOn "#" with
        | [path, anchor] => (path, some anchor)
        | _ => (link, none)
      let target := if path.isEmpty then FilePath.mk file else ((FilePath.mk file).parent.getD ".") / path
      if !(← ((← library) / target).pathExists) then missing := missing.push s!"{file}: {link}"
      else if let some wanted := anchor? then
        let headings := (partsOf (← read target.toString) none).filter (·.startsWith "#") |>.map fun line => (line.dropWhile (· == '#')).trimAscii.toString
        unless headings.any (anchor · == wanted) do missing := missing.push s!"{file}: {link}"
  check missing == #[]

test "the documentation names the version of PocketIC that the tests take" do
  let release ← IO.ofExcept (Lean.Json.parse (← read "pocket-ic/release.json"))
  let version ← IO.ofExcept (release.getObjValAs? String "version")
  let wanted := s!"a `pocket-ic` of version {(version.splitOn ".").head!} is in the"
  -- Lines can end anywhere.
  let silent ← ["README.md", "docs/guide.md"].filterM fun file => return !((← read file).replace "\n" " ").contains wanted
  check silent == []

/-! ## Code -/

/-- Compiles pieces of Lean code, some at the same time, and fails if Lean reports something, be it only a warning. They can import what this
package can, and `files` are those that they read. -/
def compile (package : FilePath) (pieces : Array (String × String)) (files : List (String × String) := []) : TestM Unit := do
  IO.FS.withTempDir fun folder => do
    for (name, text) in files do IO.FS.writeFile (folder / name) text
    let reports ← concurrently (atMost := 6) <| pieces.mapIdx fun i (title, code) => do
      let file := folder / s!"Piece{i}.lean"
      IO.FS.writeFile file code
      -- The option is that of the guide's lakefile.
      let (status, printed) ← lake package #["env", "lean", "-DrelaxedAutoImplicit=false", file.toString]
      return if status == 0 && printed.isEmpty then "" else s!"{title}: status {status}\n{printed.replace folder.toString ""}"
    let problems := (reports.filter (!·.isEmpty)).toList
    unless problems.isEmpty do fail ("\n".intercalate problems)
    check problems == []

/-- A program of these pieces of code. In a section of its own each has only the names in its own `open IC (…)`, and not those in the lists before it. -/
def canisterOf (code : List String) : String :=
  if code.head!.startsWith "import IC" then "\n".intercalate code
  else "\n".intercalate (["import IC\n"] ++ code.map (s!"section\n{·}end\n") ++ ["export_canister\n"])

test "every chapter compiles, as a canister of its own" do
  let mut pieces := #[]
  for file in ["README.md", "docs/guide.md"] do
    for (title, text) in chapters (← read file) do
      -- A client is a file of its own.
      let (clients, code) := (blocks text "lean").partition (·.startsWith "import IC.Agent")
      -- The chapter on tests has no canister. See below for its code.
      if code.isEmpty || title == "Tests" then continue
      for client in clients do pieces := pieces.push (s!"{file}, a client in {title}", client)
      pieces := pieces.push (s!"{file}, {title}", canisterOf code)
  check pieces.size > 9
  let root ← library
  prepareLibrary
  compile root pieces [("icrc1.did", ← read "examples/icrc1.did")]

test "without Node.js there is advice" do
  prepareLibrary
  let program := (← library) / ".lake" / "build" / "bin" / "ic"
  let { exitCode, stderr, .. } ← IO.Process.output { cmd := program.toString, args := #["build"], env := #[("PATH", some "")] }
  check exitCode != 0
  check stderr.contains "Node.js could not be run"

/-! ## Projects that are made as the guide says -/

/-- The lakefile of the first canister. It does not take the library that is on GitHub, but this one, with the packages that it has already. -/
def guideLakefile : TestM String := do
  let lakefile := (blocks (← chapter "A first canister") "toml").head!
  let (name, published) := ("name = \"greeter\"\n", "git = \"https://github.com/basvandijk/laconic\"\nrev = \"main\"\n")
  check lakefile.startsWith name
  check lakefile.contains published
  let root ← library
  return (lakefile.replace name s!"{name}packagesDir = \"{root / ".lake" / "packages"}\"\n").replace published s!"path = \"{root}\"\n"

/-- The main file of the first canister. -/
def greeter : TestM String := return (blocks (← chapter "A first canister") "lean").head!

/-- Compiles a canister in a project, with the command of the guide, and installs it. -/
def build (folder : FilePath) (file : String := "Main.lean") : TestM Program := do
  expectLake folder (#["exe", "ic", "build"] ++ (if file == "Main.lean" then #[] else #[file]) ++ if Internal.wasm64 then #["--wasm64"] else #[]) 0 ""
  Program.load (folder / "build" / (FilePath.mk file).withExtension "")

test "the first canister, step by step" do
  let main ← greeter
  check (blocks (← chapter "A first canister") "").head! == (← read "lean-toolchain")
  withProject [("lakefile.toml", ← guideLakefile), ("Main.lean", main)] fun folder => do
    let program ← build folder
    check program.did == "service : {\n  // Greets somebody.\n  greet : (name : text) -> (text) query;\n" ++
      "  // Changes the greeting.\n  setGreeting : (word : text) -> ();\n}\n"
    -- With the module goes the license of this library, and the names of those whose work it contains.
    let notices ← IO.FS.readFile (folder / "build" / "Main" / "THIRD_PARTY_NOTICES.txt")
    for file in ["LICENSE", "NOTICE"] do unless notices.contains (← read file) do fail s!"{file} is not in the notices"
    let greeter ← deploy Principal (program := program)
    let greet : String → Call String := remote greeter "greet" (isQuery := true)
    let setGreeting : String → Call Unit := remote greeter "setGreeting"
    check (← greet "Lean") == "Hello, Lean!"
    setGreeting "Good day"
    upgradeTo Principal greeter (program := program)
    check (← greet "Lean") == "Good day, Lean!"

test "the program in the guide that calls the first canister" do
  let (main, guide) := (← greeter, ← chapter "Tests")
  let program ← having "def main" (blocks guide "lean")
  let library ← having "name = \"try\"" (blocks guide "toml")
  let files := [("lakefile.toml", s!"{← guideLakefile}\n{library.replace ":canister" s!":{facet}"}"), ("Main.lean", main),
    ("Try.lean", program.replace "/canister/" s!"/{facet}/")]
  withProject files fun folder => do
    expectLake folder #["exe", "try"] 0 "Good morning, Lean!\n"
    -- Lake compiles the canister again if it has changed. If the program does not fit its interface any more, that is an error.
    IO.FS.writeFile (folder / "Main.lean") (main.replace "def setGreeting" "def setWord")
    expectLake folder #["exe", "try"] 1 "Try.lean:…setGreeting"
    -- The option in the lakefile lets Lean name a type that it does not know.
    IO.FS.writeFile (folder / "Main.lean") (main.replace "export_canister" "structure User where\n  id : Principal\n\nexport_canister")
    expectLake folder #["build"] 1 "Unknown identifier `Principal`"

/-- Whether a file has this text in it, which may be a module. -/
def fileContains (file : FilePath) (text : String) : IO Bool := do
  let (bytes, wanted) := (← IO.FS.readBinFile file, text.toUTF8)
  return (List.range (bytes.size - wanted.size + 1)).any fun i => bytes[i]! == wanted[0]! && bytes.extract i (i + wanted.size) == wanted

test "a project with modules that have the names of those in `tests` and `examples`" do
  let main := s!"import Types\nimport Counter\n{(← greeter).replace "\"Hello\"" "word"}"
  -- With `noinline`, Lean does not copy the text into the code of `Main`.
  let types (word : String) := s!"@[noinline] def word : String := \"{word}\"\n"
  let lakefile := s!"{← guideLakefile}roots = [\"Main\", \"Types\", \"Counter\"]\n"
  let files := [("lakefile.toml", lakefile), ("Main.lean", main), ("Counter.lean", ""), ("Types.lean", types "Good morning")]
  withProject files fun folder => do
    let canister := s!"Main.lean:{facet}"
    let (_, printed) ← lake folder #["query", "--quiet", canister]
    -- What else Lake says comes after the path.
    let file : FilePath := (printed.splitOn "\n").head!
    check (← fileContains file "Good morning")
    expectLake folder #["build", "--no-build", canister] 0 ""
    -- Lake compiles the canister, and knows that it has to do so again if one of them has changed.
    IO.FS.writeFile (folder / "Types.lean") (types "Good evening")
    expectLake folder #["build"] 0 ""
    expectLake folder #["build", "--no-build", canister] 3 "out-of-date"
    -- Lake compiles that, and in the meantime the change is undone. A second Lake must not say that the canister of before is up to date.
    let first ← IO.asTask (prio := .dedicated) (lake folder #["build", canister])
    let work := folder / ".lake" / "build" / "canister-code" / "Main"
    let hasCopied : IO Bool := do
      -- The list comes when Lake has copied the C files, which must not change before that.
      unless ← work.isDir do return false
      (← work.readDir).anyM fun run => (run.path / "code" / "modules.json").pathExists
    while !(← hasCopied) && !(← IO.hasFinished first) do IO.sleep 20
    IO.FS.writeFile (folder / "Types.lean") (types "Good morning")
    expectLake folder #["build"] 0 ""
    expectLake folder #["build", "--no-build", canister] 3 "out-of-date"
    let (status, printed) ← IO.ofExcept first.get
    unless status == 0 do fail printed
    check (← fileContains file "Good evening")

test "a canister that contains another one" do
  -- The guide's code for it: a text with a character for each byte, and the bytes of this text.
  let guide ← read "docs/guide.md"
  let text ← having "elab \"child_module\"" (blocks guide "lean")
  let bytes := (((guide.splitOn "`(child_module").getD 1 "").splitOn "`").head!
  let main := s!"import IC
open IC (Query)

{text.replace "/canister/" s!"/{facet}/"}
@[query] def child : Query ByteArray := return (child_module{bytes}

export_canister
"
  let lakefile := s!"{← guideLakefile}needs = [\"+Child:{facet}\"]\n\n[[lean_lib]]\nname = \"Child\"\n"
  withProject [("lakefile.toml", lakefile), ("Main.lean", main), ("Child.lean", ← greeter)] fun folder => do
    expectLake folder #["build", "Child"] 0 ""
    -- For the parent, Lake compiles the child as well, at the same time as the second command. They must not wait for each other.
    let programs ← concurrently #[build folder, do IO.sleep 1000; build folder "Child.lean"]
    let child ← IO.FS.readBinFile (folder / ".lake" / "build" / facet / "Child" / "main.wasm.gz")
    -- Lake and `lake exe ic build` compile the same canister.
    check child == (← IO.FS.readBinFile (folder / "build" / "Child" / "main.wasm.gz"))
    let parent ← deploy Principal (program := programs[0]!)
    check (← (remote parent "child" (isQuery := true) : Call ByteArray)) == child

test "a price from a web server, and dice" do
  let main := (blocks (← chapter "What the system can do for you") "lean").head!
  withProject [("lakefile.toml", ← guideLakefile), ("Main.lean", main)] fun folder => do
    let web ← deploy Principal (program := ← build folder)
    let price : Call Float := remote web "price"
    let dice : Call Nat := remote web "dice"
    let priceIn (body : String) : TestM Float := do
      let call ← submit price
      (← outcall).answer body (headers := #[("date", "today")])
      call.result
    check (← priceIn "{\"name\": \"x\", \"price\": 12.5}") == 12.5
    expectReject "that is not a price: property not found: price" (priceIn "{}")
    expectReject "that is not a price: " (priceIn "<html>")
    let thrown ← concurrently (.replicate 30 dice)
    check thrown.all fun n => 1 ≤ n && n ≤ 6
    check thrown.toList.eraseDups.length > 1

/-- As in the chapter "A lot of data". -/
structure Note where
  time : IC.Time
  text : String
  deriving IC.CandidType

test "notes in stable memory" do
  let main := canisterOf (blocks (← chapter "A lot of data") "lean")
  withProject [("lakefile.toml", ← guideLakefile), ("Main.lean", main)] fun folder => do
    let program ← build folder
    let notes ← deploy Principal (program := program)
    let write : String → Call Nat := remote notes "write"
    let latest : Principal → Call (Array Note) := remote notes "latest" (isQuery := true)
    let removeBefore : IC.Time → Call Unit := remote notes "removeBefore"
    let (alice, bob) := (user "alice", user "bob")
    let texts (who : Principal) : TestM (Array String) := return (← latest who).map (·.text)
    check (← as bob (write "Hello")) == 0
    for i in [0:25] do check (← as alice (write s!"Note {i}")) == i
    let newest := (Array.range 20).map fun i => s!"Note {24 - i}"
    check (← texts alice) == newest
    upgradeTo Principal notes (program := program)
    check (← texts alice) == newest
    check (← texts bob) == #["Hello"]
    let some last := (← latest alice)[0]? | fail "there are no notes"
    as developer (removeBefore last.time)
    check (← texts alice) == #["Note 24"]
    check (← texts bob) == #[]

test "a canister without a library" do
  let main :: others := blocks (← read "lasm/docs/IC.md") "lean" | fail "there is no code"
  -- The declarations and the metadata from further below come before `main`.
  let main := main.replace "\ndef main" s!"\n{"\n".intercalate others}\ndef main"
  withProject [("lakefile.toml", "name = \"bare\"\n\n[[lean_lib]]\nname = \"Main\"\n"), ("Main.lean", main)] fun folder => do
    let script := (← library) / "lasm" / "ic.mjs"
    let arguments := #[script.toString, "build", "--output", "ic"] ++ if Internal.wasm64 then #["--wasm64"] else #[]
    let { exitCode, stdout, stderr } ← IO.Process.output { cmd := "node", args := arguments, cwd := folder, env := nothingOfOurs }
    if exitCode != 0 then fail (stdout ++ stderr)
    let bare ← deploy Principal (program := ← Program.load (folder / "ic"))
    check (← (remote bare "greet" (isQuery := true) : Call String)) == "Hello"

test "the tests in the guide" do
  let guide ← chapter "Tests"
  let [first, more, proof, signature] := (blocks guide "lean").filter (·.contains "import_canister") | fail "these are not the tests in the guide"
  let driver :: library :: _ := blocks guide "toml" | fail "there is no lakefile"
  let main := (blocks (← chapter "A first canister") "lean").head!
  let bank := s!"import IC\n{(blocks (← chapter "Errors") "lean").head!}\nexport_canister\n"
  let shop := (blocks (← chapter "What the system can do for you") "lean").head!
  let names := s!"import IC\n{(blocks (← chapter "Certified answers") "lean").head!}\nexport_canister\n"
  let notary ← having "signWithSchnorr" (blocks guide "lean")
  -- The library `Main` is the last thing in the lakefile.
  let lakefile := ((← guideLakefile).replace "\npackagesDir" s!"\n{driver}packagesDir") ++ "roots = [\"Main\", \"Bank\", \"Shop\", \"Names\", \"Notary\"]\n\n" ++ library
  let files := [("lakefile.toml", lakefile), ("Main.lean", main), ("Bank.lean", bank), ("Shop.lean", shop), ("Names.lean", names),
    ("Notary.lean", notary), ("Tests.lean", s!"{first}\n{more}")]
  withProject files fun folder => do
    IO.FS.createDir (folder / "Tests")
    for (name, text) in [("Names.lean", proof), ("Notary.lean", signature)] do IO.FS.writeFile (folder / "Tests" / name) text
    let (status, printed) ← lake folder #["test"]
    unless status == 0 do fail printed
    check mentions printed "6 tests, 6 passed, 0 failed"
    let passes :: fails :: _ := blocks guide "" | fail "the guide does not show what is printed"
    IO.FS.removeDirAll (folder / "Tests")
    IO.FS.writeFile (folder / "Tests.lean") first
    -- Tests run at the same time, so any of them can be the first to end.
    let lines (report : String) := ((withoutTimes report).trimAscii.toString.splitOn "\n").mergeSort
    check lines (← lake folder #["test"]).2 == lines passes
    IO.FS.writeFile (folder / "Main.lean") (main.replace "\nstate greeting" "\ntransient state greeting")
    let (status, printed) ← lake folder #["test"]
    check status == 1
    check (withoutTimes printed).contains (withoutTimes fails).trimAscii

/-! ## Comments -/

/-- The examples in the comments of a module: the lines after an empty one that begin with four spaces. -/
def examplesIn (module : String) : List String := Id.run do
  let mut found := #[]
  for comment in (module.splitOn "/-").tail do
    unless comment.startsWith "-" || comment.startsWith "!" do continue
    let mut example? := none
    let mut before := "/-"
    for line in (comment.splitOn "-/").head!.splitOn "\n" ++ [""] do
      if line.startsWith "    " && (before.isEmpty || example?.isSome) then example? := some (example?.getD "" ++ line.drop 4 ++ "\n")
      else if let some text := example? then
        found := found.push text
        example? := none
      before := line
  return found.toList

/-- An example as a piece of code: commands stay as they are, and steps are those of a function. -/
def asCode (type : String) (i : Nat) (text : String) : String :=
  if ["import_canister ", "test ", "def "].any (text.startsWith ·) then s!"namespace Example{i}\n{text}end Example{i}\n" else
  let steps := (text.splitOn "\n").filter (!·.isEmpty) ++ ["pure ()"]
  s!"def example{i} : {type} := do\n  {"\n  ".intercalate steps}\n"

/-- What the examples of the client take for granted. -/
def forClient := "import IC
import IC.PocketIC
open IC (Call PocketIC Principal remote)
set_option linter.unusedVariables false

structure Greeter where
  canister : Principal
def Greeter.greet (self : Greeter) : String → Call String := remote self.canister \"greet\"
def Greeter.setGreeting (self : Greeter) : String → Call Unit := remote self.canister \"setGreeting\"
structure Shop where
  canister : Principal
def Shop.price (self : Shop) : Call String := remote self.canister \"price\"

variable (pic : PocketIC) (shop : Shop)
"

/-- The canisters in the examples of `IC.Test`. -/
def interfaces := [
  ("Counter", "service : { add : (nat) -> (nat); get : () -> (nat) query; reset : () -> () }"),
  ("Guestbook", "service : {}"),
  ("Ledger", "service : { icrc1_transfer : (record { to : principal; amount : nat }) -> (variant { Ok : nat; Err : variant { InsufficientFunds } }) }"),
  ("Names", "service : { nameOf : (principal) -> (record { value : opt text; certificate : blob; witness : blob }) query }"),
  ("NewCounter", "service : {}"),
  ("Shop", "service : { price : () -> (text) }"),
  ("Token", "service : (text, nat8) -> {}"),
  ("Vault", "service : (principal) -> { balance : () -> (nat) query; deposit : (nat) -> (); withdraw : (nat) -> () }")]

/-- And what those that read certificates do. -/
def forCertificates := "import IC.Agent.Certificate
open IC (Certificate Principal)
set_option linter.unusedVariables false

structure Answer where
  certificate : ByteArray
  witness : ByteArray

variable (answer : Answer) (rootKey : IC.Bls12381.PublicKey) (canister user : Principal) (now : Nat)
"

/-- What the examples of `IC.Test` take for granted. -/
def forTests : String :=
  "import IC.Test\nimport IC.Test.Certified\nopen IC.Test\nset_option linter.unusedVariables false\n" ++
  String.join (interfaces.map fun (name, _) => s!"import_canister {name} from \"{name}.did\" \"{name}.wasm\"\n") ++
  "variable (alice to : Principal) (browser : Browser) (counter : Counter) (guestbook : Guestbook) (ledger : Ledger) (names : Names) (shop : Shop) (vault : Vault)\n"

test "the examples in the comments of the clients and of `IC.Test`" do
  let codeIn (file : String) : IO (List String) :=
    -- The others are for the lakefile.
    return ((examplesIn (← read file)).filter fun text => !["[[", "testDriver"].any (text.startsWith ·)).map
      (·.replace "from Main" "from \"Counter.did\" \"Counter.wasm\"")
  let pieces (context type : String) (files : List String) : IO String := do
    return "\n".intercalate (context :: (← files.flatMapM codeIn).mapIdx (asCode type))
  prepareLibrary
  -- Lean only looks whether there is a module.
  compile (← library) (files := interfaces.flatMap fun (name, interface) => [(s!"{name}.did", interface), (s!"{name}.wasm", "")]) #[
    ("IC.PocketIC", ← pieces forClient "IO Unit" ["IC/PocketIC.lean"]),
    ("IC.Agent.Certificate", ← pieces forCertificates "Except String Unit" ["IC/Agent/Certificate.lean"]),
    -- These are parts of one file.
    ("IC.Test", "\n".intercalate (← codeIn "IC/Test.lean")),
    ("the other modules", ← pieces forTests "TestM Unit" ["IC/Test/Basic.lean", "IC/Test/Certified.lean", "IC/Test/Commands.lean",
      "IC/Test/Interface.lean", "IC/Test/Monad.lean"])]

import IC.Import
import IC.Import.Taken

/-!
`lake exe ic`, for use in any project that depends on this package.

`build` compiles a canister. The work is done by `lasm/ic.mjs`, next to this package's sources,
since Lasm runs on Node.js. `import` is `IC.Import`.
-/

namespace IC.Tool

def usage : String := "Usage: lake exe ic <command>

build [<file>] [--output <directory>] [--wasm64] [--verbose]
    Compiles a canister, whose main file is <file> (Main.lean) and ends with `export_canister`.
    It writes to <directory> (build/<name of the file>, next to the lakefile):
      main.wasm      the canister's module, with its interface as metadata
      main.wasm.gz   the same, compressed
      main.did       its interface
    With --wasm64 the canister has 64-bit addresses: its instructions cost twice as many cycles,
    and it can have a heap of 18 GiB instead of 4, once its setting wasm_memory_limit (3 GiB at
    first) is raised.

import <file.did> [--name <Name>] [--output <File.lean>]
    Writes Lean code for the interface of another canister: its types, and functions that call its
    methods. `import_candid Name from \"file.did\"` in a Lean file has the same effect.

help
    Shows this.

Environment, for build:
    LACONIC_CACHE  where the compiler is installed (a directory in the user's cache)
    LACONIC_LASM   an installed @lasm/cli with this version's target, to use instead"

/-- A mistake of the user, with what to do about it. -/
private def fail (message : String) : IO α := throw (.userError message)

/-- Is there such a program in the `PATH`? (On Unix `IO.Process.spawn` does not fail if there is none.) -/
private def isInstalled (program : String) : IO Bool := do
  let file := System.FilePath.withExtension program System.FilePath.exeExtension
  (System.SearchPath.parse ((← IO.getEnv "PATH").getD "")).anyM fun directory => (directory / file).pathExists

/-- Runs `lasm/ic.mjs`. -/
def runScript (args : List String) : IO UInt32 := do
  -- The program is `.lake/build/bin/ic` in the package's directory.
  let program ← IO.FS.realPath (← IO.appPath)
  let some package := (program.parent >>= (·.parent) >>= (·.parent) >>= (·.parent)) | fail s!"unexpected location: {program}"
  let script := package / "lasm" / "ic.mjs"
  unless ← script.pathExists do fail s!"{script} does not exist"
  unless ← isInstalled "node" do fail "Node.js could not be run. Install version 24 or newer from https://nodejs.org"
  (← IO.Process.spawn { cmd := "node", args := #[script.toString] ++ args }).wait

/-- `import <file.did> [--name <Name>] [--output <File.lean>]` -/
def importDescription (args : List String) : IO UInt32 := do
  let rec options (args files : List String) (name? output? : Option String) : IO (List String × Option String × Option String) := do
    match args with
    | "--name" :: value :: rest | "-n" :: value :: rest => options rest files (some value) output?
    | "--output" :: value :: rest | "-o" :: value :: rest => options rest files name? (some value)
    | arg :: rest => if arg.startsWith "-" then fail s!"there is no option {arg}, or its value is missing" else options rest (files ++ [arg]) name? output?
    | [] => return (files, name?, output?)
  let ([file], name?, output?) ← options args [] none none | fail "name one file: lake exe ic import <file.did>"
  let file : System.FilePath := file
  unless ← file.pathExists do fail s!"{file} does not exist"
  let name := name?.getD (Import.typeName (file.fileStem.getD ""))
  if Import.identifier name != name then fail s!"`{name}` is not a name for a type. Choose one with --name"
  let (text, files) ← Import.readFiles file
  let output ← match Import.generate name text files with
    | .ok output => pure output
    | .error e => fail s!"{file}: {e}"
  if output.hasStructure && (Import.takenByLean ++ Import.takenByLibrary).contains name then
    fail s!"Lean or this library has something else called `{name}`. Choose another name with --name"
  let code := s!"/-\nThe interface of a canister. `lake exe ic import` made this from `{file.fileName.getD ""}`.\n-/\nimport IC\n\nopen IC\n\n{output.text}"
  match output? with
  | some path => IO.FS.writeFile path code
  | none => IO.print code
  for (what, reason) in output.omitted do IO.eprintln s!"[ic] {what} is left out: {reason}"
  return 0

end IC.Tool

def main (args : List String) : IO UInt32 := do
  try match args with
    | "build" :: _ => IC.Tool.runScript args
    | "import" :: args => IC.Tool.importDescription args
    | ["help"] | ["--help"] | ["-h"] => IO.println IC.Tool.usage; return 0
    | [] => IO.eprintln IC.Tool.usage; return 1
    | command :: _ => IO.eprintln s!"[ic] there is no command {command}\n\n{IC.Tool.usage}"; return 1
  catch e => IO.eprintln s!"[ic] {e}"; return 1

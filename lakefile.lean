import Lake

open Lake DSL System

package laconic where
  license := "Apache-2.0"
  licenseFiles := #["LICENSE", "NOTICE"]

/-- dfinity's reference implementation of Candid: the type language, subtyping, the parser of
`.did` files, and the specification that IC's own codec is tested against. When this version or
that of Lean changes, `tests`, `tests/wrong`, `examples` and `site/api` need a `lake update` too. -/
require candid from git "https://github.com/dfinity/candid" @ "b1b24471614cd7bd0923281b9b45d8c8874aee5b" / "lean"

/-- What `IC.PocketIC` contains: the script that installs PocketIC, and which release. -/
input_dir pocketIC where
  path := "pocket-ic"
  text := true
  filter := .fileName #["install.mjs", "release.json"]

@[default_target]
lean_lib IC where
  needs := #[`@/pocketIC]

/-- `lake exe ic build` compiles a canister, also in projects that depend on this package. -/
lean_exe ic where
  root := `IC.Tool
  -- What the library needs. Otherwise Lake compiles `IC.Tool` again each time that it builds the other one of the two.
  needs := #[`@/pocketIC]

/-! The tests and the examples are packages of their own. Otherwise a project that depends on this
package could not import modules of its own with the names of theirs, such as `Types` or `Counter`. -/

/-- `lake test` runs all tests in Lean: those of the library, of the client for PocketIC, and of canisters, also of the examples. With words it only
runs the tests of canisters that have one of them in their name, or in that of their file, and with `+Tests.PocketIC.Calls` those in this file.
`tests/node/run.mjs` runs the tests in JavaScript too. -/
@[test_driver]
script tests (args) do
  let lake ← getLake
  let root := (← getRootPackage).dir
  let run (folder : String) (args : Array String) : IO UInt32 := do (← IO.Process.spawn { cmd := lake.toString, args, cwd := root / folder }).wait
  -- They share their packages with the library. With other versions, one Lake would undo what the other one does.
  let versions (folder : FilePath) : IO (List String) := do
    let manifest ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (folder / "lake-manifest.json")))
    let packages ← IO.ofExcept (manifest.getObjVal? "packages" >>= (·.getArr?))
    return (← IO.FS.readFile (folder / "lean-toolchain")) :: packages.toList.filterMap (·.getObjValAs? String "rev" |>.toOption)
  for folder in ["tests", "tests/wrong", "examples"] do
    if (← versions (root / folder)) != (← versions root) then
      IO.eprintln s!"`{folder}` uses another version of Lean or of a package than the library. Run `lake update` in `{folder}`"
      return 1
  let (modules, others) := args.toArray.partition (·.startsWith "+")
  let isIn (folder module : String) : IO Bool :=
    let file := (module.drop 1).toString
    (if file.endsWith ".lean" then root / folder / file else Lean.modToFilePath (root / folder) file.toName "lean").pathExists
  for module in modules do
    unless (← isIn "tests" module) || (← isIn "examples" module) do
      IO.eprintln s!"There is no file for {module}, in `tests` or in `examples`"
      return 1
  let mut statuses := #[]
  if args.isEmpty then
    -- Many tests run when Lean compiles them.
    let status ← run "tests" #["build", "Tests", "tests", "pocketic"]
    if status != 0 then return status
    for program in ["tests", "pocketic"] do statuses := statuses.push (← run "tests" #["exe", program])
  for folder in ["tests", "examples"] do
    let here ← modules.filterM fun module => isIn folder module
    -- Some tests let Lake compile canisters, which takes minutes on a small computer.
    if modules.isEmpty || !here.isEmpty then statuses := statuses.push (← run folder (#["test", "--", "--limit", "600"] ++ here ++ others))
  -- 3: no test has such a name.
  return (statuses.find? fun status => status != 0 && status != 3).getD (if statuses.contains 0 then 0 else 3)

/-- What `testRunner` starts. -/
lean_exe testProgram where
  root := `IC.Test.Main
  supportInterpreter := true
  -- As for `ic`.
  needs := #[`@/pocketIC]

/-- `lake test` for projects that use this library: `testDriver = "laconic/testRunner"`. Lake could start the program too, but in the folder that the
user is in. With `lake --dir=… test` that is not the one of the project, whose tests should run. -/
script testRunner (args) do
  let program ← runBuild testProgram.fetch
  (← IO.Process.spawn { cmd := program.toString, args := args.toArray, cwd := (← getRootPackage).dir, env := ← getAugmentedEnv }).wait

/-! ## Canisters

`lake build Main.lean:canister` compiles the canister with this main file, like `lake exe ic build Main.lean`, but is
done at once if nothing in it has changed. This works in every package that uses this one, if a library or a program
in its lakefile has the file. The result is in `.lake/build/canister/Main`, and `lake query Main.lean:canister` prints
where the module is. -/

/-- What compiles canisters. When it changes, they are compiled again. -/
input_dir canisterCompiler where
  path := "lasm"
  text := true
  filter := .extension #["mjs", "json", "c", "h"]

/-- Files for locks, which all runs of Lake share: the first for the installation of Lasm, and each of the others for a
canister that can be compiled at the same time. -/
target canisterLocks pkg : Array FilePath := Job.async do
  unless ← testProc { cmd := "node", args := #["--version"] } do
    error "Node.js could not be run. Install version 24 or newer from https://nodejs.org"
  let ownFolder := (← getWorkspace).lakeDir / "locks"
  let files ← captureProc { cmd := "node", args := #[(pkg.dir / "lasm" / "ic.mjs").toString, "locks", ownFolder.toString] }
  return files.splitOn "\n" |>.toArray.map FilePath.mk

/-- Runs `act` with a lock on one of these files, as soon as one is free. -/
partial def withLock (files : Array FilePath) (act : JobM Unit) : JobM Unit := do
  for file in files do
    -- A file that one may only read can be locked too, so that a canister can be used where nothing can be written.
    let lock ← (IO.FS.Handle.mk file .write <|> IO.FS.Handle.mk file .read : IO _)
    if ← lock.tryLock then
      return ← try act finally lock.unlock
  IO.sleep 50
  withLock files act

/-- Copies the C code of these modules into a folder, the main one last, and makes a list of the copies there for Lasm. Lasm reads
each file several times, and in between another Lake, such as that of an editor, can compile a module again. -/
def copyCode (code : Array (Module × Artifact)) (cCode : Bool) (folder : FilePath) : JobM FilePath := do
  IO.FS.createDirAll folder
  let modules ← code.mapIdxM fun i (module, c) => do
    let bytes := (← (IO.FS.readBinFile c.path).toBaseIO).toOption.getD .empty
    if Hash.ofByteArray bytes != c.hash then
      error s!"{c.path} has changed since Lake made it. Build again, and delete that file if that does not help"
    let copy := folder / s!"{i}.c"
    IO.FS.writeBinFile copy bytes
    return Lean.Json.mkObj [("name", module.name.toString), ("source", module.leanFile.toString), ("c", copy.toString)]
  let list := Lean.Json.mkObj [("lean", (← getLakeEnv).leanGithash), ("modules", .arr modules), ("cCode", cCode)]
  let file := folder / "modules.json"
  IO.FS.writeFile file list.compress
  return file

/-- Compiles a canister with these options of `lake exe ic build`, unless it is up to date. Lake knows that from its trace, a hash
of what goes into it, which is compared with that of the last time. `addTrace` and the like add something to it. -/
def buildCanister (main : Module) (folder : String) (options : Array String) : FetchM (Job FilePath) := do
  let compiler ← canisterCompiler.get
  let modules := (← (← main.transImports.fetch).await).push main
  let code := Job.collectArray (← modules.mapM fun module => do
    (← module.leanArts.fetch).mapM (sync := true) fun files => do
      -- Only the C code counts, and not an ordinary comment, for example.
      newTrace s!"{module.name}:c"
      addTrace files.c.trace
      return (module, files.c))
  let dependencies ← (← main.pkg.transDeps.fetch).await
  -- Lasm also links what a program with this main file has, even if Lake has found the file in a library.
  let programs := main.pkg.leanExes.filter (·.root.name == main.name)
  let cCode := (dependencies.push main.pkg).any (!·.externLibs.isEmpty) ||
    (modules.map (·.lib) ++ programs.map (·.toLeanLib)).any fun library =>
      !library.moreLinkObjs.isEmpty || !library.moreLinkLibs.isEmpty || !library.linkArgs.isEmpty
  let locks ← (← canisterLocks.fetch).await
  let name := main.name.toString (escape := false)
  let directory := main.pkg.buildDir / folder / name
  let file := directory / "main.wasm"
  (code.zipWith (fun code _ => code) (← compiler.fetch)).mapM fun code => do
    addPureTrace options "options"
    addLeanTrace -- The canister contains the runtime of this version of Lean.
    -- Lasm puts the licenses of packages into the module too: all files with such names.
    let licenses := ["license", "licence", "copying", "copyright", "notice", "unlicense"]
    for dependency in dependencies do
      for file in (← dependency.dir.readDir).qsort (·.fileName < ·.fileName) do
        if licenses.contains (file.fileName.takeWhile Char.isAlpha).toString.toLower && !(← file.path.isDir) then
          addTrace (← computeTrace file.path)
    -- Of two things the trace only says whether they are there: C code that a package has of its own, for which Lake would need a
    -- C compiler, and a Lasm that the user has chosen. With one of them Lasm always runs, and looks itself for changes.
    let ownLasm ← IO.getEnv "LACONIC_LASM"
    addPureTrace s!"{cCode}, {ownLasm}" "C code, own Lasm"
    -- Lasm asks a Lake of its own for the C code of packages. That one only compares the trace, since it would wait forever for the
    -- locks that this one has.
    if (← IO.getEnv "LASM_MODULES").isSome then
      buildFileUnlessUpToDate' file do
        error s!"C code of a canister needs the canister {name}, which is not up to date. Add `+{name}:{folder}` to the `needs` \
          of the library with the main file"
      return file
    let lock := main.pkg.buildDir / "canister-locks" / name
    createParentDirs lock
    -- The lock comes first: another Lake can be compiling this canister, perhaps from other code.
    withLock #[lock] do
      if cCode || ownLasm.isSome then removeFileIfExists (file.addExtension "trace")
      buildFileUnlessUpToDate' file do
        -- Each build has a folder of its own, since a Lasm goes on for a while if only its Lake is stopped.
        let folders := main.pkg.buildDir / "canister-code" / name
        removeDirAllIfExists folders
        let work := folders / toString (← IO.monoNanosNow)
        let list ← copyCode code cCode (work / "code")
        let tool := (compiler.path / "ic.mjs").toString
        withLock (locks.take 1) do
          -- What this says is shown at once, since an installation takes minutes.
          let node ← IO.Process.spawn { cmd := "node", args := #[tool, "install"] }
          if (← node.wait) != 0 then error "Lasm is not installed (see above)"
        withLock (locks.drop 1) <| proc (quiet := true) {
          cmd := "node"
          args := #[tool, "build", main.leanFile.toString, "--output", (work / "canister").toString] ++ options
          env := #[("LASM_MODULES", list.toString)] }
        removeDirAllIfExists directory
        createParentDirs directory
        IO.FS.rename (work / "canister") directory
        -- After a failure this folder stays, so that one can run the command again that Lake prints then.
        removeDirAllIfExists folders
    return file

/-- The module of the canister with this main file. -/
module_facet canister (main : Module) : FilePath := buildCanister main "canister" #[]

/-- The same with 64-bit addresses. -/
module_facet canister64 (main : Module) : FilePath := buildCanister main "canister64" #["--wasm64"]

import Lake

open Lake DSL

package laconic where
  license := "Apache-2.0"
  licenseFiles := #["LICENSE", "NOTICE"]

/-- dfinity's reference implementation of Candid: the type language, subtyping, the parser of
`.did` files, and the specification that IC's own codec is tested against. When this version or
that of Lean changes, `tests` and `examples` need a `lake update` too. -/
require candid from git "https://github.com/dfinity/candid" @ "b1b24471614cd7bd0923281b9b45d8c8874aee5b" / "lean"

@[default_target]
lean_lib IC

/-- `lake exe ic build` compiles a canister, also in projects that depend on this package. -/
lean_exe ic where
  root := `IC.Tool

/-! The tests and the examples are packages of their own. Otherwise a project that depends on this
package could not import modules of its own with the names of theirs, such as `Types` or `Counter`. -/

/-- `lake test`: what can be tested without a canister. `tests/node/run.mjs` runs all tests. -/
@[test_driver]
script tests (args) do
  let lake ← getLake
  let folder := (← getRootPackage).dir / "tests"
  -- With the library's manifest it is the same version of Candid, also if nobody has updated `tests`.
  let run (args : Array String) := do
    (← IO.Process.spawn { cmd := lake.toString, args := #["--packages=../lake-manifest.json"] ++ args, cwd := folder }).wait
  -- Many tests run when Lean compiles them.
  let status ← run #["build", "Tests"]
  if status != 0 then return status
  run (#["test", "--"] ++ args)

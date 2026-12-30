import IC.StableMap.Memory
import Lean.Elab.Command

/-!
The functions of the System API, for the program that runs tests. Only a canister has them, and that program needs them when it is linked, since it can
run all code that a test imports. A test that comes to one of them fails: it panics, and says which one it was.
-/

namespace IC.Test.System

/-- What a system call does in a test. -/
@[noinline] private def unavailable [Inhabited α] (name : String) : BaseIO α :=
  panic s!"PANIC at {name}: this is a system call, which only a canister can make"

open Lean Elab Command in
-- One function for each of `IC.System`, and for each that a `stable state` calls directly, under the name that the compiled code of the library calls.
-- The type is the same, except that a borrowed parameter is a number of the size of a pointer: an exported function frees all of its other arguments,
-- and Lean has no borrowed ones for it.
run_cmd liftTermElabM do
  let env ← getEnv
  let some modules := [`IC.System, `IC.StableMap.Memory].mapM env.getModuleIdx? | throwError "unreachable"
  for name in modules.flatMap (env.header.moduleData[·]!.constNames.toList) do
    let some symbol := getExternNameFor env `c name | continue
    let own := `IC.Test.System ++ .mkSimple name.getString!
    let type := (← getConstInfo name).type.replace fun e => if isMarkedBorrowed e then some (mkConst ``USize) else none
    let value ← Meta.forallTelescope type fun parameters result => do
      Meta.mkLambdaFVars parameters (← Meta.mkAppOptM ``unavailable #[result.appArg!, none, toExpr (symbol.replace "lasm_ic0_" "ic0.")])
    let definition := .defnDecl { name := own, levelParams := [], type, value, hints := .opaque, safety := .safe }
    addDecl definition
    setEnv (← ofExcept (exportAttr.setParam (← getEnv) own (.mkSimple symbol)))
    compileDecl definition

end IC.Test.System

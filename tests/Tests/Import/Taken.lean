/-
The list of names that `lake exe ic import` does not accept for an interface, against those that Lean and this
library have, and what the program says to one of them.
-/
import IC
import IC.Tool

namespace Tests.Import

open Lean Elab Command

private def compare (which : String) (list found : List String) : CommandElabM Unit := do
  let missing := found.filter (!list.contains ·)
  unless missing.isEmpty do throwError "{which} in IC/Import/Taken.lean does not have {missing}"
  let extra := list.filter (!found.contains ·)
  unless extra.isEmpty do throwError "{which} in IC/Import/Taken.lean has {extra}, which nothing is called"

run_cmd do
  let isCapitalized (s : String) := s.toList.head?.any Char.isUpper
  let (lean, library) := (← getEnv).constants.fold (init := ([], [])) fun (lean, library) name info => match name with
    | .str .anonymous s => (if isCapitalized s then s :: lean else lean, library)
    | .str `IC s => (lean, if isCapitalized s && info.type.isSort then s :: library else library)
    | _ => (lean, library)
  compare "takenByLean" IC.Import.takenByLean lean
  compare "takenByLibrary" IC.Import.takenByLibrary library

private def importAs (name : String) : CommandElabM Unit := do
  let file := (System.FilePath.mk (← getFileName)).parent.getD "." / ".." / "did" / "other.did"
  discard <| IC.Tool.importDescription [file.toString, "--name", name]

/-- error: Lean or this library has something else called `Stream`. Choose another name with --name -/
#guard_msgs in run_cmd importAs "Stream"
/-- error: Lean or this library has something else called `Timer`. Choose another name with --name -/
#guard_msgs in run_cmd importAs "Timer"

end Tests.Import

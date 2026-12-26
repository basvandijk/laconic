/-
The comments in a file, which `import_candid` and `lake exe ic import` keep.
-/
import Tests.Import

namespace Tests.Import

open Lean Elab Command

/-- The canister. -/
import_candid Commented from "../did/comments.did"
compare_import Commented "../did/comments.did"
check_text CommentedText "../did/comments.did"

/-- Checks that these have the comments. -/
private def checkComments (expected : List (Name × Option String)) : CommandElabM Unit := do
  for (name, comment?) in expected do
    let found? := (← findDocString? (← getEnv) (`Tests.Import ++ name)).map (·.trimAscii.toString)
    unless found? == comment? do throwError "`{name}` has the comment {found?}, and not {comment?}"

run_cmd
  for root in [`Commented, `CommentedText] do
    checkComments <| [`Point, `Point.x, `Point._7_, `Point._1000_, `Point._42_, `Point.owner, `Direction, `Direction._0_, `Direction._1_,
      `Direction.other, `move].map fun name => (root ++ name, some name.toString)
    checkComments [(root ++ `Point.y, none), (root ++ `Point._8_, none), (root ++ `Account.owner, none)]
  checkComments [(`Commented, some "The canister."), (`CommentedText, some "A canister with this interface.")]

end Tests.Import

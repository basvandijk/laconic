/-
The comments in a file, which `import_candid` and `lake exe ic import` keep, and the one before `import_candid`, which is about
all of the interface.
-/
import Tests.Import

namespace Tests.Import

open Lean Elab Command

/-- The canister. -/
import_candid Commented from "../did/comments.did"
compare_import Commented "../did/comments.did"
check_text CommentedText "../did/comments.did"
-- The type `outer` in this file is the canister itself.
check_import CommentedService "../did/comments-service.did" 1

/-- warning: this comment is left out: the file has no service, so `Outer.Plain` is only a namespace, and Lean has no comments for those -/
#guard_msgs in
/-- This is not about the type in the file, which has a comment of its own. -/
import_candid Outer.Plain from "../did/types.did"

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
  checkComments [(`Commented, some "The canister."), (`CommentedText, some "A canister with this interface."),
    (`Outer.Plain.T, some "Nothing that a canister could implement."), (`CommentedService.balance, some "balance"), (`CommentedService.burn, none)]

end Tests.Import

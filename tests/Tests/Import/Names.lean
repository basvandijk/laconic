/-
`import_candid`, and the code that `lake exe ic import` writes, for an interface with names that Lean could take
for something else, or that two things would have. The names of the imports are some of them.
-/
import Tests.Import

-- What `lake exe ic import` writes is a file of its own, so this is not in a namespace.
check_text Tricky "../did/tricky.did" 4
check_text Ledger "../did/names.did"
check_text Mint "../did/names.did"

-- The comment before the field `_7_` belongs to that, which is called after its hash, and not to the number 7.
run_cmd do
  let comments ← [`_4736615_, `_7_].mapM fun field => return (← Lean.findDocString? (← Lean.getEnv) (`Ledger.Numbered ++ field)).map (·.trimAscii.toString)
  unless comments == [some "This is not the number.", none] do throwError "{comments}"

namespace Tests.Import

check_import Ledger "../did/names.did"
check_import Folder "../did/names.did"
check_import Account "../did/names.did"

-- The name can have several parts, and `«»`.
check_import Outer.Inner.Ledger "../did/other.did"
check_import Outer.«my ledger» "../did/other.did"
import_candid _root_.Outer.Ledger from "../did/other.did"
example : _root_.Outer.Ledger → Nat → IC.Call Unit := _root_.Outer.Ledger.burn

-- This library has an `Error` too, whose instance of `BEq` has the name of the one that Lean derives here.
open IC in
import_candid _root_.Error from "../did/other.did"
example : _root_.Error → Nat → IC.Call Unit := _root_.Error.burn

/-- error: `Task` has already been declared. Choose another name for the import, or one in a namespace, such as `Canisters.Task` -/
#guard_msgs in
import_candid _root_.Task from "../did/other.did"
/-- error: `Tests.Import.Outer.«my ledger»` has already been declared. Choose another name for the import, or one in a namespace, such as `Canisters.«my ledger»` -/
#guard_msgs in
import_candid Outer.«my ledger» from "../did/other.did"
-- This has no service, so its name is only that of a namespace.
import_candid _root_.Task from "../did/types.did"
example : _root_.Task.T := (7 : Nat)

end Tests.Import

-- In these imports a type would hide the constructor of another one from Lean, so it has another name.
check_text Shop "../did/hidden.did"
check_import Door "../did/hidden-service.did"
namespace Tree
check_import Tree "../did/hidden.did"
end Tree
example : Type × Type × Type := (Shop.Shop.ItemValue, Door.Door.State.OpenValue, Tree.Tree.Tree.NodeValue)

-- In this one it does not, so nothing has.
check_import Log "../did/hidden.did"
example : Type × Type × Type × Type := (Log.Log.Entry, Log.Shop.Item, Log.Door.State.Open, Log.Tree.Node)

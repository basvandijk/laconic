/-
Variables and structures in a module that others import. `Tests.StableAccepted` has private ones with the same names, and
`Tests.StableRejected` some that have the same names in stable memory. `Tests.PocketIC` is a program that is no canister, and could not be linked if one
of these declarations needed the functions of the system when a program starts.
-/
import IC
open IC

namespace Tests.StableImported

state count : Nat := 0
private state total : Nat := 0
private transient state often : Nat := 0
private stable state cache : StableMap Nat Nat
  from state (old : Std.TreeMap Nat Nat)
former stable state points : StableMap Nat Nat
former stable state unneeded

/-- Two modules give these two an instance, and a third one imports both. -/
structure Options where
  limit : Nat := 5
  name : Option String := none
inductive Folder where
  | file (name : String)
  | folder (contents : Array Folder)

/-- What only this module can name. -/
def remember (k n : Nat) : Update (Array Nat) := do
  often.modify (· + 1)
  total.modify (· + n)
  cache.insert k n
  return #[← often.get, ← total.get, ← cache.size]

end Tests.StableImported

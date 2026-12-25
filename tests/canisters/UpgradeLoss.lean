import IC
open IC

/-! Another version that cannot replace `Upgrade1`. By the rules of messages a text that is read as an optional number is
`none`, but here it would get lost. -/

namespace Ledger
former state entries
end Ledger
state count : Nat := 0
state name : Option Nat := none
former state removed
former state dropped
state index : Std.TreeMap String Nat := {}
former state units
export_canister

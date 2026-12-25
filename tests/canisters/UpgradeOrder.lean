import IC
open IC

/-! Another version that cannot replace `Upgrade1`. The keys of `index` have another order, in which some of them are equal,
so that only one of their entries would be left. -/

namespace Ledger
former state entries
end Ledger
state count : Nat := 0
state name : String := ""
former state removed
former state dropped
state index : Std.TreeMap String Nat (fun a b => compare a.length b.length) := {}
former state units
export_canister

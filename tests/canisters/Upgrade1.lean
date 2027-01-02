import IC
open IC

/-! The first version of a canister, for `Upgrade2` and others to replace. -/

structure Entry where
  owner : Principal
  amount : Nat
  deriving CandidType

namespace Ledger
state entries : Array Entry := #[]
-- These are not in the namespace.
state _root_.count : Nat := 0
state _root_.name : String ← pure "first"
end Ledger
state removed : Nat := 5
state dropped : Array Nat := #[1, 2, 3]
state index : Std.TreeMap String Nat := {}
state units : Array Unit := #[]
/-- A name with letters beyond ASCII, and one that Lean reads as such only in `«»`. -/
state «гривня» : Nat := 7
namespace Ledger
state «2fa» : Nat := 8
end Ledger
transient state volatile : Nat := 0
transient state mustTrap : Bool := false

@[update] def add (owner : Principal) (amount : Nat) : Update Unit := do
  Ledger.entries.modify (·.push { owner, amount })
  count.modify (· + 1)
  removed.modify (· + amount)
  index.modify (·.insert owner.toText amount)
  volatile.modify (· + 1)
@[update] def addMany (n : Nat) : Update Unit := do
  for i in [0:n] do index.modify (·.insert (toString i) i)
@[update] def addUnits (n : Nat) : Update Unit := units.set (Array.replicate n ())
@[query] def countUnits : Query Nat := return (← units.get).size
@[query] def get : Query (Nat × String × Nat × Nat) := return (← count.get, ← name.get, ← volatile.get, (← index.get).size)
/-- Takes a page of stable memory for itself, which a canister with a `state` cannot do. -/
@[update] def takePage : Update Unit := discard <| System.stableGrow 1
@[update] def trapNextTime (b : Bool) : Update Unit := mustTrap.set b
@[pre_upgrade] def before : PreUpgrade Unit := do if ← mustTrap.get then fail "not now"

export_canister

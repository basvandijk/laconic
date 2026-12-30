import IC
open IC

/-! The second version: types have changed as types of messages may, and variables came and went. -/

structure Entry where
  owner : Principal
  amount : Nat
  /-- New. -/
  comment : Option String
  deriving CandidType

namespace Ledger
state entries : Array Entry := #[]
end Ledger
/-- It was a `Nat`. -/
state count : Int := -1
state name : String := "second"
state index : Std.HashMap String Nat := {}
/-- They were `Unit`s. -/
state units : Array (Option Nat) := #[]
/-- What `total` starts with. -/
former state removed : Nat
former state dropped
state «гривня» : Int := -1
former "Ledger.2fa" state old : Nat
state total : Nat := 0
state fresh : Nat := 42
transient state volatile : Nat := 100
state history : Array String := #[]

@[canister_init] def setup : Init Unit := history.modify (·.push "init")
@[post_upgrade] def migrate : Init Unit := do
  history.modify (·.push s!"post_upgrade, removed: {← removed.get?}, others: {← «гривня».get}, {← old.get?}")
  if let some n ← removed.get? then total.set n
  removed.clear

@[query] def get : Query (Args (Int × String × Nat × Nat × Nat)) :=
  return args(← count.get, ← name.get, ← volatile.get, ← total.get, ← fresh.get)
@[query] def countUnits : Query Nat := return (← units.get).size
@[query] def getEntries : Query (Array Entry) := Ledger.entries.get
@[query] def getHistory : Query (Array String) := history.get
@[query] def look (key : String) : Query (Option Nat) := return (← index.get)[key]?

export_canister

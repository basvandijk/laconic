import IC
open IC

/-! A version that cannot follow `Stable1`: it has a structure where that has a variable, and does not say so. -/

stable state balances : StableMap Principal Nat
former state history
former state fees

@[query] def size : Query Nat := balances.size

export_canister

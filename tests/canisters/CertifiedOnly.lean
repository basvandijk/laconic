import IC
open IC

/-! Certified variables, and nothing else that needs a timer. -/

certified state total : Nat := 0
@[update] def nothing : Update Unit := return
/-- Traps after an `await`, and the last part changes a certified variable. -/
@[update] def trapsLater (n : Nat) : Update Unit := do
  try
    discard <| await (Call.raw (← canisterSelf) "nothing" (encodeCandid ()))
    trap "later"
  finally total.set n
@[query] def proved : Query (Certified Nat) := certified total.reveal
@[update] def getRootKey : Update ByteArray := rootKey

export_canister

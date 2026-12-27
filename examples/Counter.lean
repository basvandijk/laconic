/-
A counter: some state, methods that read and change it, and a timer.
-/
import IC
open IC (Async Query Update days fail requireController)

/-- It keeps its value when the canister is upgraded. -/
state count : Nat := 0

/-- The present count. -/
@[query] def get : Query Nat := count.get

/-- Adds `n`, and gives the new count. -/
@[update] def add (n : Nat) : Update Nat := do
  count.modify (· + n)
  count.get

/-- Only for those who control the canister. -/
@[update (guard := requireController)] def reset : Update Unit := count.set 0

/-- An error undoes what the method has done, and the caller gets the message. -/
@[update] def subtract (n : Nat) : Update Nat := do
  let old ← count.get
  if old < n then fail s!"the count is only {old}"
  count.set (old - n)
  return old - n

/-- Once a day it loses one. -/
@[every days 1] def decay : Async Unit := count.modify (· - 1)

export_canister

import IC
open IC

/-! What certifying after a trap has to cope with: a hash that cannot be made, and snapshots of a busy canister. -/

/-- With 13 it traps, as it would if the hash took too long, or too much memory. -/
structure Moody where
  n : Nat
  deriving CandidType
instance : ToHashTree Moody := .via fun x => if x.n == 13 then panic! "no hash for 13" else x.n

certified state moody : Moody := { n := 0 }
certified state other : Nat := 0
state beats : Nat := 0
state rung : Nat := 0
@[every seconds 1] def beat : Async Unit := beats.modify (· + 1)
@[update] def ringAfter (n : Nat) : Update Unit := do discard <| setTimer (seconds n) (rung.modify (· + 1))

@[update] def nothing : Update Unit := return
@[update] def setMoody (n : Nat) : Update Unit := moody.set { n }
@[update] def setOther (n : Nat) : Update Unit := other.set n
/-- Traps after an `await`, and the last part changes a certified variable. -/
@[update] def trapsLater (n : Nat) : Update Unit := do
  try
    discard <| await (Call.raw (← canisterSelf) "nothing" (encodeCandid ()))
    trap "later"
  finally moody.set { n }

/-- Takes half of a round. -/
@[update] def burn : Update Unit := do
  let start ← instructionCounter
  while (← instructionCounter) < start + 1_000_000_000 do discard <| time
/-- Keeps the canister busy with calls to itself. -/
@[update] def keepBusy (calls : Nat) : Update Unit := do for _ in [0:calls] do (call (← canisterSelf) "burn" () : Call Unit).send

@[query] def proved : Query (Certified (Nat × Nat)) := certified do return ((← moody.reveal).n, ← other.reveal)
@[query] def timers : Query (Nat × Nat) := return (← beats.get, ← rung.get)
@[update] def getRootKey : Update ByteArray := rootKey

export_canister

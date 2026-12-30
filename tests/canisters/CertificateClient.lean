import IC
import IC.Agent.Certificate
open IC

/-! A canister that checks what others have certified. -/

/-- The name that the canister has for the user, or `none` if it has none, as far as this certificate and this witness prove it. -/
@[update] def nameIn (canister user : Principal) (certificate witness : ByteArray) : Update (Except String (Option String)) := do
  let (key, now) := (← rootKey, ← time)
  return do
    let tree ← Certificate.verifyWitness certificate witness (← Certificate.publicKey key) canister now
    tree.text? ["names", user]

export_canister

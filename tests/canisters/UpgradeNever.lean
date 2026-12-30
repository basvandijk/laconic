import IC
open IC

/-! A version that could never save its state, since the Candid type of a variable cannot be made. -/

structure Odd (n : Nat) where
  value : Nat
instance {n : Nat} : CandidType (Odd n) where
  type := .named "Odd" [] none fun _ => if n = 1 then panic! "there is no such type" else .prim .nat
  encode odd := CandidType.encode odd.value
  decode := CandidType.decode.map (⟨·⟩)

state odd : Odd 1 := ⟨3⟩
export_canister

import IC
open IC (CandidType Reserved Update fail)

/-! Not quite a ledger, for `Vault` to be confused by. -/

structure Transfer where
  amount : Nat
  deriving CandidType

@[query] def icrc1_fee : Nat := 1
@[query] def icrc1_balance_of (_ : Reserved) : Nat := 1000
/-- Transfers of 7 tokens have a result that ICRC-1 does not have, and those of 8 fail. -/
@[update] def icrc1_transfer (args : Transfer) : Update (Except String Nat) := do
  if args.amount == 8 then fail "eight"
  return if args.amount == 7 then .error "seven" else .ok 1

export_canister

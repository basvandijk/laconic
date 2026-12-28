/-
`export_canister implements "….did"`: a canister that has the interface, by the rules of subtyping
and not to the letter, and files that it does not implement. And who can read the interface.
-/
import IC
open IC

namespace Tests.Implements

structure Account where
  owner : Principal
  subaccount : Option ByteArray
  deriving CandidType

/-- The caller of the standard's `mint` does not know of `memo`. -/
structure Mint where
  to : Account
  amount : Nat
  memo : Option String
  deriving CandidType

/-- This one can happen as well. An `opt event` is `null` for those who do not know it. -/
inductive Event where
  | minted (amount : Nat)
  | burnt (amount : Nat)
  | paused
  deriving CandidType

/-- The method has one more argument, which may be missing. -/
@[query "balance_of"] def balanceOf (_ : Account) (_at : Option Nat) : Query Nat := return 0
@[query] def last_event : Query (Option Event) := return none
@[update] def mint (_ : Mint) : Update (Except String Nat) := return .ok 0

end Tests.Implements

namespace Tests.Implements

/-- error: did/types.did describes no service, or one without methods -/
#guard_msgs in
export_canister implements "did/types.did"

/-- error: no such file or directory -/
#guard_msgs (substring := true) in
export_canister implements "did/missing.did"

/--
error: the canister does not have the interface in did/other.did:
The method `balance_of` has another type here: func (Account, opt nat) -> (nat) query
There is no method `burn`
The method `last_event` has another type here: func () -> (opt Event) query
The method `mint` has another type here: func (Mint) -> (variant { Ok : nat; Err : text })
-/
#guard_msgs in
export_canister implements "did/standard.did", "did/other.did"

export_canister implements "did/standard.did"

-- Everybody can read the interface, and not only the canister's controllers.
/-- info: icp:public candid:service -/
#guard_msgs in
#eval show IO Unit from do for (name, _) in ← IC.Exported.metadata do IO.println name

end Tests.Implements

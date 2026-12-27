/-
A vault that keeps tokens for its users, on a ledger with the interface ICRC-1.

It shows how to call other canisters without losing track of money. While a method waits for an
answer, the canister works on other messages, which can change its state, and the same user can
call the same method again. An error undoes only what was done since the last `await`. Therefore:

* `withdraw` takes the tokens off the user's balance before it calls the ledger, and there is no
  `await` between the check of the balance and that. Otherwise two calls at the same time could
  both find enough tokens for one.
* It uses `tryAwait`, so that it gives the tokens back if the ledger did not transfer them. The
  change is made to the balance of then, not to one that was read before the call.
* `deposit` holds a lock for its user. A second call at the same time is refused.
-/
import IC
open IC (Init Locks Principal Query Read Update Write await both caller canisterSelf print requireSigned tryAwait)

/-- A ledger. This makes types and functions of the interface in the file, such as
`Token.icrc1_transfer`, `Token.TransferArgs` and `Token.TransferError`. -/
import_candid Token from "icrc1.did"

/-- What each user has in the vault. -/
state balances : Std.TreeMap Principal Nat := {}
/-- The canister of the ledger. -/
state ledger : Principal := default
transient state locks : Locks Principal := {}

@[canister_init] def setup (token : Principal) : Init Unit := ledger.set token

def token : Read Token := return ⟨← ledger.get⟩

def credit (user : Principal) (amount : Nat) : Write Unit :=
  balances.modify fun b => b.insert user (b.getD user 0 + amount)

@[query] def balance (user : Principal) : Query Nat := return (← balances.get).getD user 0

/-- A user's part of the vault on the ledger: 32 bytes with the length of the principal and the principal. -/
def subaccountOf (user : Principal) : ByteArray :=
  let bytes := ByteArray.empty.push user.bytes.size.toUInt8 ++ user.bytes
  bytes ++ ⟨.replicate (32 - bytes.size) 0⟩

/-- The account to send tokens to before `deposit`. -/
@[query] def deposit_account (user : Principal) : Query Token.Account :=
  return { owner := ← canisterSelf, subaccount := some (subaccountOf user) }

/-- Takes in what the caller has sent to their deposit account. Gives the amount, without the ledger's fee. -/
@[update (guard := requireSigned)] def deposit : Update (Except String Nat) := do
  let user ← caller
  locks.withLock user do
    let token ← token
    let (fee, sent) ← both (await token.icrc1_fee) (await (token.icrc1_balance_of (← deposit_account user)))
    if sent ≤ fee then return .error s!"there are {sent} tokens in your deposit account, and the ledger's fee is {fee}"
    let amount := sent - fee
    let result ← await (token.icrc1_transfer {
      from_subaccount := some (subaccountOf user), to := { owner := ← canisterSelf }
      amount, fee := some fee })
    match result with
    | .ok _ => credit user amount; return .ok amount
    | .error e => return .error s!"the ledger refused: {repr e}"

/-- Sends tokens to an account. Gives the number of the transfer on the ledger. -/
@[update (guard := requireSigned)] def withdraw (to : Token.Account) (amount : Nat) : Update (Except String Nat) := do
  let user ← caller
  let token ← token
  let fee ← await token.icrc1_fee
  let total := amount + fee
  let available ← balance user
  if available < total then return .error s!"you have {available} tokens, and this takes {total}"
  balances.modify (·.insert user (available - total))
  let refund (why : String) : Update (Except String Nat) := do
    credit user total
    return .error why
  match ← tryAwait (token.icrc1_transfer { to, amount, fee := some fee }) with
  | .ok (.ok number) => return .ok number
  | .ok (.error e) => refund s!"the ledger refused: {repr e}"
  | .error (.badReply why) =>
    -- The ledger has answered, but not as the standard says. It may have done the transfer, so
    -- giving the tokens back could double them. Somebody has to look at this one.
    print s!"{user} withdrew {amount} with an unclear result: {why}"
    return .error "the ledger's answer cannot be understood"
  -- It did not get the call, or it failed and undid what it had done. (With `boundedWait` there would
  -- be a third case, `e.isUnknown`: nobody knows. Without it there is always an answer.)
  | .error e => refund s!"the ledger did not do it: {e}"

export_canister

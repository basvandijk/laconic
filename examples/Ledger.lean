/-
A ledger of a token, with the interface ICRC-1, whose balances provably add up to its supply.

The proof is a part of the type `Ledger`: one whose balances do not add up is not a value that a
program can have. A function that makes a new ledger of an old one has to prove that they still do,
or it does not compile, and `icrc1_transfer` can change the ledger only with these functions. The
theorems after them say what a transfer does to each balance.
-/
import IC
open IC (CandidType Init Principal Query Read Update Write caller encodeCandid fail hours minutes time)

/-! ## Accounts -/

/-- 32 bytes that tell the accounts of one owner apart. A message with other bytes is refused. -/
structure Subaccount where
  bytes : ByteArray
  size_eq : bytes.size = 32

instance : CandidType Subaccount := .via (condition := "32 bytes") (·.bytes) fun bytes =>
  if h : bytes.size = 32 then .ok ⟨bytes, h⟩ else .error s!"a subaccount has 32 bytes, not {bytes.size}"

structure Account where
  owner : Principal
  subaccount : Option Subaccount := none
  deriving CandidType

/-- An account with its subaccount written out: to have none is to have 32 zeros. -/
abbrev Key := Principal × ByteArray

def Account.key (a : Account) : Key := (a.owner, (a.subaccount.map (·.bytes)).getD ⟨.replicate 32 0⟩)

/-! ## Balances -/

attribute [local instance] lexOrd

abbrev Balances := Std.TreeMap Key Nat

namespace Balances

def of (balances : Balances) (key : Key) : Nat := balances.getD key 0

/-- The sum of all balances. -/
def total (balances : Balances) : Nat := balances.foldl (fun sum _ n => sum + n) 0

private def sum (entries : List (Key × Nat)) : Nat := (entries.map (·.2)).sum

private theorem total_eq (b : Balances) : b.total = sum b.toList := by
  have (l : List (Key × Nat)) : ∀ n, l.foldl (fun s e => s + e.2) n = n + sum l := by
    induction l with
    | nil => intro n; rfl
    | cons e l ih => intro n; simp only [List.foldl_cons, ih, sum, List.map_cons, List.sum_cons]; omega
  simp only [total, Std.TreeMap.foldl_eq_foldl_toList, this, Nat.zero_add]

/-- Changing one balance changes the sum by as much. -/
theorem total_insert (b : Balances) (key : Key) (n : Nat) : total (b.insert key n) + b.of key = b.total + n := by
  let others := b.toList.filter fun e => decide ¬(key == e.1) = true
  have after (n : Nat) : total (b.insert key n) = n + sum others := by
    rw [total_eq, sum, (Std.TreeMap.toList_insert_perm.map _).sum_nat]; rfl
  have before : b.total = b.of key + sum others := by
    unfold of
    rw [Std.TreeMap.getD_eq_getD_getElem?]
    cases h : b[key]? with
    | none =>
      have : others = b.toList := by
        refine List.filter_eq_self.mpr fun (k, m) mem => ?_
        have := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
        simp only [decide_eq_true_eq]
        intro same; rw [← eq_of_beq same, h] at this; cases this
      rw [total_eq, this]; simp
    | some m =>
      have same : (b.insert key m).Equiv b := .of_forall_constGet?_eq fun k => by
        rw [Std.TreeMap.getElem?_insert]
        split
        · next eq => rw [← Std.LawfulEqOrd.eq_of_compare eq, h]
        · rfl
      have := after m
      rw [total_eq, same.toList_eq, ← total_eq] at this
      exact this
  have := after n
  omega

end Balances

/-! ## The ledger -/

structure Ledger where
  balances : Balances := {}
  supply : Nat := 0
  adds_up : balances.total = supply := by rfl
  deriving CandidType

namespace Ledger

def balance (l : Ledger) (a : Key) : Nat := l.balances.of a

/-- Makes tokens. -/
def mint (l : Ledger) (target : Key) (amount : Nat) : Ledger where
  balances := l.balances.insert target (l.balance target + amount)
  supply := l.supply + amount
  adds_up := by
    have := l.balances.total_insert target (l.balance target + amount)
    simp only [balance, l.adds_up] at *; omega

/-- Destroys tokens, of which the account must have as many. -/
def burn (l : Ledger) (source : Key) (amount : Nat) (enough : amount ≤ l.balance source) : Ledger where
  balances := l.balances.insert source (l.balance source - amount)
  supply := l.supply - amount
  adds_up := by
    have := l.balances.total_insert source (l.balance source - amount)
    simp only [balance, l.adds_up] at *; omega

/-- Moves tokens, and burns the fee. -/
def transfer (l : Ledger) (source target : Key) (amount fee : Nat) (enough : amount + fee ≤ l.balance source) : Ledger :=
  (l.burn source (amount + fee) enough).mint target amount

theorem balance_mint (l : Ledger) (a b : Key) (n : Nat) :
    (l.mint a n).balance b = if a = b then l.balance b + n else l.balance b := by
  simp only [mint, balance, Balances.of, Std.TreeMap.getD_insert, Std.LawfulEqCmp.compare_eq_iff_eq]
  split <;> simp_all

theorem balance_burn (l : Ledger) (a b : Key) (n : Nat) (h : n ≤ l.balance a) :
    (l.burn a n h).balance b = if a = b then l.balance b - n else l.balance b := by
  simp only [burn, balance, Balances.of, Std.TreeMap.getD_insert, Std.LawfulEqCmp.compare_eq_iff_eq]
  split <;> simp_all

section
variable (l : Ledger) (a b : Key) (n fee : Nat) (enough : n + fee ≤ l.balance a)

/-- The sender has the amount and the fee less. -/
theorem transfer_source (h : a ≠ b) : (l.transfer a b n fee enough).balance a = l.balance a - (n + fee) := by
  simp [transfer, balance_mint, balance_burn, h.symm]

/-- The receiver has the amount more. -/
theorem transfer_target (h : a ≠ b) : (l.transfer a b n fee enough).balance b = l.balance b + n := by
  simp [transfer, balance_mint, balance_burn, h]

/-- Nobody else has more or less. -/
theorem transfer_others (c : Key) (h : a ≠ c) (h' : b ≠ c) : (l.transfer a b n fee enough).balance c = l.balance c := by
  simp [transfer, balance_mint, balance_burn, h, h']

/-- Who sends tokens to themself pays the fee, and that is all. -/
theorem transfer_self (enough : n + fee ≤ l.balance a) : (l.transfer a a n fee enough).balance a = l.balance a - fee := by
  simp [transfer, balance_mint, balance_burn]; omega

end

end Ledger

/-! ## The canister -/

/-- What the canister is installed with. -/
structure Settings where
  name : String
  symbol : String
  decimals : UInt8
  /-- What a transfer costs. These tokens are burnt. -/
  fee : Nat
  /-- What this account sends is made, and what it gets is burnt. -/
  minting_account : Account
  deriving CandidType

state settings : Option Settings := none
state ledger : Ledger := {}
/-- How many transfers there have been, which is the number of the next one. -/
state transfers : Nat := 0

@[canister_init] def setup (args : Settings) : Init Unit := settings.set (some args)

def getSettings : Read Settings := do
  let some s ← settings.get | fail "the ledger is not set up"
  return s

@[query] def icrc1_name : Query String := return (← getSettings).name
@[query] def icrc1_symbol : Query String := return (← getSettings).symbol
@[query] def icrc1_decimals : Query UInt8 := return (← getSettings).decimals
@[query] def icrc1_fee : Query Nat := return (← getSettings).fee
@[query] def icrc1_minting_account : Query (Option Account) := return some (← getSettings).minting_account
@[query] def icrc1_total_supply : Query Nat := return (← ledger.get).supply
@[query] def icrc1_balance_of (account : Account) : Query Nat := return (← ledger.get).balance account.key

inductive Value where
  | Nat (_ : _root_.Nat)
  | Int (_ : _root_.Int)
  | Text (_ : String)
  | Blob (_ : ByteArray)
  deriving CandidType

@[query] def icrc1_metadata : Query (Array (String × Value)) := do
  let s ← getSettings
  return #[("icrc1:name", .Text s.name), ("icrc1:symbol", .Text s.symbol), ("icrc1:decimals", .Nat s.decimals.toNat), ("icrc1:fee", .Nat s.fee)]

structure Standard where
  name : String
  url : String
  deriving CandidType

@[query] def icrc1_supported_standards : Array Standard := #[{ name := "ICRC-1", url := "https://github.com/dfinity/ICRC-1" }]

/-! ### Transfers -/

structure TransferArgs where
  from_subaccount : Option Subaccount
  to : Account
  amount : Nat
  fee : Option Nat
  memo : Option ByteArray
  /-- When the sender made the transfer. With it, one that is sent again is not done again. -/
  created_at_time : Option UInt64
  deriving CandidType

inductive TransferError where
  | BadFee (expected_fee : Nat)
  | BadBurn (min_burn_amount : Nat)
  | InsufficientFunds (balance : Nat)
  | TooOld
  | CreatedInFuture (ledger_time : UInt64)
  | Duplicate (duplicate_of : Nat)
  | TemporarilyUnavailable
  | GenericError (error_code : Nat) (message : String)
  deriving CandidType

/-- How long the ledger recognizes a transfer that it gets again. -/
def window : Nat := hours 24
/-- How much the sender's clock may differ. -/
def drift : Nat := minutes 2

/-- The transfers of the last day that said when they were made, by that time, with their numbers. -/
state recent : Std.TreeMap (UInt64 × ByteArray) Nat := {}

/-- Forgets the transfers that would be refused as too old by now. -/
def forgetOld (now : Nat) : Write Unit := recent.modify fun transfers => Id.run do
  let mut transfers := transfers
  while true do
    let some key := transfers.minKey? | break
    if now ≤ key.1.toNat + window + drift then break
    transfers := transfers.erase key
  return transfers

@[update] def icrc1_transfer (args : TransferArgs) : ExceptT TransferError Update Nat := do
  let s ← getSettings
  let now ← time
  let source := (Account.mk (← caller) args.from_subaccount).key
  let (target, minter) := (args.to.key, s.minting_account.key)
  if args.memo.any (·.size > 32) then fail "the memo is longer than 32 bytes"
  -- Nothing is changed before all is checked: an error that is thrown here is an answer, so it does not undo changes.
  let fee := if source == minter || target == minter then 0 else s.fee
  if args.fee.any (· != fee) then throw (.BadFee fee)
  -- `args(…)` is not the parameter `args`, but syntax of `IC`: the values of a message that has more than one.
  let identity := args.created_at_time.map fun created => (created, encodeCandid args(source, args))
  if let some (created, bytes) := identity then
    if created.toNat + window + drift < now then throw .TooOld
    if now + drift < created.toNat then throw (.CreatedInFuture now.toUInt64)
    if let some number := (← recent.get)[(created, bytes)]? then throw (.Duplicate number)
  let l ← ledger.get
  let changed ← if target == minter then
      if args.amount < s.fee then throw (.BadBurn s.fee)
      if enough : args.amount ≤ l.balance source then pure (l.burn source args.amount enough)
      else throw (.InsufficientFunds (l.balance source))
    else if source == minter then pure (l.mint target args.amount)
    else if enough : args.amount + fee ≤ l.balance source then pure (l.transfer source target args.amount fee enough)
    else throw (.InsufficientFunds (l.balance source))
  ledger.set changed
  let number ← transfers.modifyGet fun n => (n, n + 1)
  forgetOld now
  if let some key := identity then recent.modify (·.insert key number)
  return number

export_canister implements "icrc1.did"

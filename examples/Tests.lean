/-
The examples, tested as their users would do it: `lake test`.
-/
import IC.Test
open IC.Test (Principal TestM advanceTime as attempt browse days deploy developer expectReject fail logs seconds submit time upgrade user wait)

import_canister Counter from Counter
import_canister Ledger from Ledger
import_canister Vault from Vault
import_canister Guestbook from Guestbook
import_canister OddLedger from OddLedger

def alice := user "alice"
def bob := user "bob"
def minter := user "minter"

test "Counter" do
  let counter ← deploy Counter
  check (← counter.add 5) == 5
  check (← counter.add (10 ^ 30)) == 10 ^ 30 + 5
  check (← counter.subtract (10 ^ 30)) == 5
  expectReject "the count is only 5" (counter.subtract 6)
  upgrade counter
  check (← counter.get) == 5
  wait (days 1)
  check (← counter.get) == 4
  expectReject "only a controller" (as alice counter.reset)
  as developer counter.reset
  check (← counter.get) == 0

/-! ## Ledger -/

def newLedger (fee : Nat := 10) : TestM Ledger :=
  deploy Ledger { name := "Test", symbol := "TST", decimals := 8, fee, minting_account := { owner := minter } }

def Ledger.transfer (ledger : Ledger) (sender : Principal) (to : Ledger.Account) (amount : Nat) (fee : Option Nat := none) (memo : Option ByteArray := none)
    (time : Option UInt64 := none) (subaccount : Option ByteArray := none) : TestM (Except Ledger.TransferError Nat) :=
  as sender (ledger.icrc1_transfer { from_subaccount := subaccount, to, amount, fee, memo, created_at_time := time })

def Ledger.mint (ledger : Ledger) (to : Ledger.Account) (amount : Nat) := ledger.transfer minter to amount
def Ledger.balance (ledger : Ledger) (owner : Principal) (subaccount : Option ByteArray := none) : TestM Nat := ledger.icrc1_balance_of { owner, subaccount }

test "Ledger: mint, transfer and burn" do
  let ledger ← newLedger
  check (← ledger.icrc1_name) == "Test"
  check (← ledger.icrc1_symbol) == "TST"
  check (← ledger.icrc1_decimals) == 8
  check (← ledger.icrc1_fee) == 10
  check (← ledger.icrc1_total_supply) == 0
  check (← ledger.icrc1_metadata)[2]! == ("icrc1:decimals", .Nat 8)
  check (← ledger.icrc1_minting_account) == some { owner := minter }
  check (← ledger.icrc1_supported_standards)[0]!.name == "ICRC-1"

  check (← ledger.mint { owner := alice } 1000) == .ok 0
  check (← ledger.transfer alice { owner := bob } 100) == .ok 1
  check (← ledger.balance alice) == 890
  check (← ledger.balance bob) == 100
  check (← ledger.icrc1_total_supply) == 990
  -- To oneself it costs the fee.
  check (← ledger.transfer alice { owner := alice } 880) == .ok 2
  check (← ledger.balance alice) == 880
  check (← ledger.transfer bob { owner := minter } 60) == .ok 3
  check (← ledger.balance bob) == 40
  check (← ledger.balance minter) == 0
  check (← ledger.icrc1_total_supply) == 920

  check (← ledger.transfer bob { owner := alice } 31) == .error (.InsufficientFunds (balance := 40))
  check (← ledger.transfer bob { owner := alice } 1 (fee := some 9)) == .error (.BadFee (expected_fee := 10))
  check (← ledger.transfer minter { owner := alice } 1 (fee := some 10)) == .error (.BadFee (expected_fee := 0))
  check (← ledger.transfer bob { owner := minter } 9) == .error (.BadBurn (min_burn_amount := 10))
  check (← ledger.transfer minter { owner := minter } 100) == .error (.InsufficientFunds (balance := 0))
  upgrade ledger (some { name := "Ignored", symbol := "", decimals := 0, fee := 0, minting_account := { owner := bob } })
  check (← ledger.icrc1_name) == "Test"
  check (← ledger.balance alice) == 880
  check (← ledger.icrc1_total_supply) == 920

/-- 32 times the same byte. -/
def bytes (n : UInt8) (size : Nat := 32) : ByteArray := ⟨.replicate size n⟩

test "Ledger: subaccounts" do
  let ledger ← newLedger
  ledger.mint { owner := alice } 1000
  ledger.transfer alice { owner := alice, subaccount := bytes 1 } 500
  check (← ledger.balance alice) == 490
  check (← ledger.balance alice (bytes 1)) == 500
  check (← ledger.balance alice (bytes 0)) == 490
  check (← ledger.transfer alice { owner := bob } 400 (subaccount := bytes 1)) == .ok 2
  check (← ledger.balance alice (bytes 1)) == 90
  -- Not the default account instead.
  expectReject "args.to.subaccount: a subaccount has 32 bytes, not 31" (ledger.transfer alice { owner := bob, subaccount := bytes 0 31 } 1)
  expectReject "args.from_subaccount: a subaccount has 32 bytes, not 0" (ledger.transfer alice { owner := bob } 1 (subaccount := bytes 0 0))

test "Ledger: a transfer that is sent again is not done again" do
  let ledger ← newLedger
  let now ← time
  ledger.mint { owner := alice } 1000
  let send (at' : Nat) (memo : Option ByteArray := none) := ledger.transfer alice { owner := bob } 1 (time := some at'.toUInt64) (memo := memo)
  check (← send now) == .ok 1
  check (← send now) == .error (.Duplicate (duplicate_of := 1))
  check (← send now (memo := some (bytes 1 1))) == .ok 2
  check (← send (now + 1)) == .ok 3
  check (← send (now - days 1 - seconds 200)) == .error .TooOld
  check (← send (now + seconds 1000)) matches .error (.CreatedInFuture _)
  advanceTime (days 1)
  check (← send now) == .error (.Duplicate (duplicate_of := 1))
  advanceTime (seconds 121)
  check (← send now) == .error .TooOld
  expectReject "longer than 32 bytes" (send now (memo := some (bytes 0 33)))

test "Ledger: the balances add up after any transfers" do
  let ledger ← newLedger (fee := 3)
  -- The third mints, and gets what is burnt.
  let users := #["ada", "bob", "minter", "dave", "eve"].map user
  let subaccounts := #[none, some (bytes 9)]
  let mut random := mkStdGen 1
  let mut sent := #[]
  for _ in [0:300] do
    let (sender, g) := randNat random 0 4
    let (receiver, g) := randNat g 0 4
    let (amount, g) := randNat g 0 199
    let (from', g) := randNat g 0 1
    let (to, g) := randNat g 0 1
    random := g
    let to : Ledger.Account := { owner := users[receiver]!, subaccount := subaccounts[to]! }
    sent := sent.push (← as users[sender]! (submit (ledger.icrc1_transfer { from_subaccount := subaccounts[from']!, to, amount })))
  let results ← sent.mapM (·.result)
  check (results.filter (· matches .ok _)).size > 50
  let mut total := 0
  for owner in users do for subaccount in subaccounts do total := total + (← ledger.balance owner subaccount)
  check total == (← ledger.icrc1_total_supply)
  check total > 0

/-! ## Vault -/

def newVault (token : Principal) : TestM Vault := deploy Vault token

def fund (vault : Vault) (ledger : Ledger) (owner : Principal) (amount : Nat) : TestM (Except String Nat) := do
  let account ← vault.deposit_account owner
  ledger.mint { owner := account.owner, subaccount := account.subaccount } amount
  as owner vault.deposit

test "Vault: deposit and withdraw" do
  let ledger ← newLedger
  let vault ← newVault ledger.canister
  check (← fund vault ledger alice 1000) == .ok 990
  let .error reason ← as alice vault.deposit | fail "the deposit was made twice"
  check reason.contains "there are 0 tokens"
  check (← fund vault ledger alice 510) == .ok 500
  upgrade vault bob
  check (← vault.balance alice) == 1490
  check (← as alice (vault.withdraw { owner := bob } 480)) matches .ok _
  check (← vault.balance alice) == 1000
  check (← ledger.balance bob) == 480
  check (← ledger.balance vault.canister) == 1000
  check (← as alice (vault.withdraw { owner := bob } 991)) == .error "you have 1000 tokens, and this takes 1001"
  check (← as bob (vault.withdraw { owner := bob } 1)) == .error "you have 0 tokens, and this takes 11"
  expectReject "anonymous" vault.deposit

test "Vault: two calls at the same time" do
  let ledger ← newLedger
  let vault ← newVault ledger.canister
  fund vault ledger alice 1010
  -- Either could take all.
  let withdrawals ← (← (Array.range 3).mapM fun _ => as alice (submit (vault.withdraw { owner := bob } 990))).mapM (·.result)
  check (withdrawals.filter (· matches .ok _)).size == 1
  check (← vault.balance alice) == 0
  check (← ledger.balance bob) == 990
  check (← ledger.balance vault.canister) == 0
  let account ← vault.deposit_account alice
  ledger.mint { owner := account.owner, subaccount := account.subaccount } 100
  let deposits ← (← (Array.range 3).mapM fun _ => as alice (submit vault.deposit)).mapM (attempt ·.result)
  check deposits.filterMap (·.toOption) == #[.ok 90]
  check deposits.all fun | .error e => e.rejectMessage.contains "busy" | .ok _ => true
  check (← vault.balance alice) == 90
  -- The locks are free again.
  let .error reason ← as alice vault.deposit | fail "the deposit was made twice"
  check reason.contains "there are 0 tokens"

test "Vault: a transfer that fails is given back, and an unclear one is not" do
  let odd ← deploy OddLedger
  let vault ← newVault odd.canister
  check (← as alice vault.deposit) == .ok 999
  let .error reason ← as alice (vault.withdraw { owner := bob } 8) | fail "it should fail"
  check reason.contains "the ledger did not do it"
  check reason.contains "eight"
  check (← vault.balance alice) == 999
  let .error reason ← as alice (vault.withdraw { owner := bob } 7) | fail "it should fail"
  check reason.contains "cannot be understood"
  check (← vault.balance alice) == 991
  check (← logs vault).back!.contains "withdrew 7 with an unclear result"
  check (← as alice (vault.withdraw { owner := bob } 9)) == .ok 1
  check (← vault.balance alice) == 981

test "Guestbook, behind an HTTP gateway" do
  let book ← deploy Guestbook
  let browser ← browse book
  let empty ← browser.get "/"
  check empty.status == 200
  check empty.header? "content-type" == some "text/html; charset=utf-8"
  check empty.header? "cache-control" == some "no-cache"
  check empty.text.contains "<ul></ul>"
  let write (text : String) := browser.post "/" s!"text={text}" "application/x-www-form-urlencoded"
  let written ← write "Hello+%26+%3Cb%3Ew%C3%B6rld%3C%2Fb%3E+100%25"
  check written.status == 303
  check written.header? "location" == some "/"
  check (← browser.get "/").text.contains "<li>Hello &amp; &lt;b&gt;wörld&lt;/b&gt; 100% <small><time datetime='20"
  check (← write "+").status == 400
  check (← write ("".pushn 'x' 201)).status == 400
  check (← browser.request "DELETE" "/").status == 405

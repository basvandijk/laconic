/-
Canisters that a test uses in a wrong way.
-/
import IC.Test
open IC (Call Management.createCanister Management.listCanisters Management.rawRand decodeCandid)
open IC.Test

import_canister Till from Till

/-- ✗ Management.rawRand
only canisters can call `raw_rand` of the management canister, and a test calls it as a user -/
test "random bytes from the management canister" do
  Management.rawRand

/-- ✗ only canisters can call `create_canister` of the management canister, and a test calls it as a user. `deploy` makes a canister -/
test "a canister that is made as canisters do it" do
  let _ ← submit (Management.createCanister {})

/-- ✗ PocketIC does not offer `list_canisters` of the management canister -/
test "the canisters of a subnet" do
  discard <| Management.listCanisters

/-- ✗ upgrade till
the call of `install_code` by alice failed: CanisterInvalidController -/
test "an upgrade by somebody else" do
  let till ← deploy Till
  as (user "alice") do
    upgrade till

/-- ✗ let till ← deploy Till (subnet := 1)
there is no application subnet 1: they are counted from 0, and this test has 1 -/
test "a subnet that is not there" do
  let till ← deploy Till (subnet := 1)
  check (← till.get) == 0

/-- ✗ expectFailure "a text" call
it failed otherwise: the reply of `add` is not what was expected: 0: expected text, got nat
expected: a text -/
test "a reply of another type" do
  let till ← deploy Till
  let call : Call String := { till.add 5 with decode := fun bytes => (decodeCandid String bytes).mapError toString }
  expectFailure "a text" call

/-- ✗ till.add 5
…Something in PocketIC has failed:
…panicked at -/
test "a clock that breaks PocketIC" do
  let till ← deploy Till
  (← replica).setTime (2 ^ 64 - 1)
  till.add 5

/-- ✗ let result ← attempt (till.add 5)
…Something in PocketIC has failed: -/
test "a panic of PocketIC is not what an attempt is for" do
  let till ← deploy Till
  (← replica).setTime (2 ^ 64 - 1)
  let result ← attempt (till.add 5)
  check result matches .error _

/-- ✗ discard <| ask till "nothing" []
Till has no method `nothing` -/
test "a method that is not there" do
  let till ← deploy Till
  discard <| ask till "nothing" []

/-- ✗ `add` does not take such values: [Candid.Value.text "5"] -/
test "a value of another type" do
  let till ← deploy Till
  discard <| ask till "add" [.text "5"]

/-- ✗ only canisters can send cycles, and a test calls `add` as a user -/
test "cycles of a user" do
  let till ← deploy Till
  (till.add 5).withCycles 1000

/-- ✗ let _ ← deploy Till (id := principal! "ryjl3-tyaaa-aaaaa-aaaba-cai")
this id belongs to the subnet of the NNS, which a test has with: test "…" (replica := { nns := true }) do -/
test "the ledger's id without its subnet" do
  let _ ← deploy Till (id := principal! "ryjl3-tyaaa-aaaaa-aaaba-cai")

/-- ✗ check (← second.get) == 5
left: 0
right: 5
the logs of Till 2:
two
lines -/
test "the second canister of a program" do
  let first ← deploy Till
  let second ← deploy Till
  second.prints "two\nlines"
  check (← second.get) == 5
  check (← first.get) == 0

/-- ✓ Note: Till 2 has trapped, and the test has not seen it: in a timer -/
test "a trap in the second canister" do
  let first ← deploy Till
  let second ← deploy Till
  second.trapSoon
  wait (seconds 1)
  check (← first.get) == 0

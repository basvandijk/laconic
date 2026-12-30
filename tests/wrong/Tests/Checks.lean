/-
Checks that do not hold, and what a failure shows.
-/
import IC.Test
open IC.Test

import_canister Till from Till

def alice := user "alice"

/-- A check in a function. -/
def Till.expects (till : Till) (count : Nat) : TestM Unit := do
  let found ← till.get
  check found == count

/-- ✗ Tests/Checks.lean:23: check (← till.add 5) == n + 1
left: 5
right: 6
n: 5 -/
test "both sides, and the variables" do
  let till ← deploy Till
  let n := 5
  check (← till.add 5) == n + 1

/-- ✗ check (← till.withdraw 1) matches .ok _
it is: Except.error "there are only 0" -/
test "a pattern" do
  let till ← deploy Till
  check (← till.withdraw 1) matches .ok _

/-- ✗ check (← till.whoami) == user "bob"
left: user "alice"
right: user "bob" -/
test "users by their names" do
  let till ← deploy Till
  as alice do check (← till.whoami) == user "bob"

/-- ✗ check till.canister == other.canister
left: Till
right: Till 2 -/
test "canisters by their names" do
  let till ← deploy Till
  let other ← deploy Till
  check till.canister == other.canister

/-- ✗ check bytes.extract 0 2 == hex! "0103"
left: hex! "0102"
right: hex! "0103"
bytes: hex! "010203" -/
test "bytes" do
  let bytes : ByteArray := ⟨#[1, 2, 3]⟩
  check bytes.extract 0 2 == hex! "0103"

/-- ✗ check names.contains "carol"
names: #["alice", "bob"] -/
test "what is no comparison" do
  let names := #["alice", "bob"]
  check names.contains "carol"

/-- ✗ check users.contains bob
users: #[user "alice"]
bob: user "bob" -/
test "users among the variables" do
  let (users, bob) := (#[alice], user "bob")
  check users.contains bob

/-- ✗ check users.isEmpty
users: #[user "user 0", user "user 1", -/
test "many users" do
  let users := (Array.range 40).map (user s!"user {·}")
  check users.isEmpty

/-- ✗ check (← till.take 100) = .ok 5
left: Till.Outcome.err "there are only 0"
right: Till.Outcome.ok 5 -/
test "one sign in place of two" do
  let till ← deploy Till
  check (← till.take 100) = .ok 5

/-- ✗ check n < 3
left: 3
right: 3
limit: 5 -/
test "the variables of a loop" do
  let limits := [5, 4, 3]
  for limit in limits do
    let n := 8 - limit
    if limit == 5 then
      check n < 3

/-- ✗ check sum < 10
left: 12
right: 10
amount: 3
twice: 6 -/
test "what a round of a loop has calculated" do
  let mut sum := 0
  for amount in [1, 2, 3] do
    let (twice, _) := (2 * amount, 0)
    sum := sum + twice
    check sum < 10

/-- ✗ Tests/Checks.lean:14: check found == count
called at Tests/Checks.lean:109: till.expects 7
left: 0
right: 7 -/
test "a check in a function" do
  let till ← deploy Till
  till.expects 7

/-- ✗ first: Tests/Checks.lean:120: check 1 == 2
left: 1
right: 2
the logs of Till:
Hello -/
test "a step that fails, and the next one" do
  let till ← deploy Till
  till.prints "Hello"
  step "first" do
    check 1 == 2
  step "second" do check (← till.get) == 0

/-- ✗ check 1 == 2
left: 1
right: 2
the logs of Till, the last 20 of 30 lines:
line 10
line 11 -/
test "a canister that has written much" do
  let till ← deploy Till
  for i in [0:30] do till.prints s!"line {i}"
  check 1 == 2

/-- ✗ check (← till.get) == 77 -/
test "try does not catch a check" do
  let till ← deploy Till
  try
    check (← till.get) == 77
  catch _ => IO.println "somebody wanted to catch the error of a call"

/-- ✗ fail "a real failure"
a real failure -/
test "try does not catch what the test says" do
  try fail "a real failure" catch _ => IO.println "caught"

/-- ✗ check 1 == 2 -/
test "neither does an attempt" do
  let _ ← attempt do
    check 1 == 2

/-- ✗ till.subtract 100
`subtract` trapped, called by the anonymous user: there are only 0 -/
test "the first failure, and not one of finally" do
  let till ← deploy Till
  try
    till.subtract 100
  finally
    check (← till.get) == 77

/-- ✗ check (← till.get) == 77
left: 5
right: 77 -/
test "a check in finally" do
  let till ← deploy Till
  try till.add 5 finally check (← till.get) == 77

/-- ✗ expectReject "only a controller" (till.withdraw 100)
the call should be rejected, with the text: only a controller
the answer is: Except.error "there are only 0" -/
test "an error in an answer is no rejection" do
  let till ← deploy Till
  expectReject "only a controller" (till.withdraw 100)

/-- ✗ it failed otherwise: CanisterCalledTrap: …only a controller…
expected: there are only -/
test "another failure than the expected one" do
  let till ← deploy Till
  expectFailure "there are only" till.reset

/-- ✗ no call was rejected, but this has failed: there are only 0
`expectFailure` is for all kinds of failures -/
test "a failure that is no rejection" do
  expectReject "there are only" (IO.ofExcept (.error "there are only 0" : Except String Nat))

/-- ✗ this needs a part of the text, or it accepts any failure. If any will do, write `check (← attempt (…)) matches .error _` -/
test "any failure" do
  let till ← deploy Till
  expectFailure "…" till.reset

/-- ✗ this needs a part of the text -/
test "any rejection, although there is none" do
  let till ← deploy Till
  expectReject "" (till.add 5)

/-- ✗ a failure was expected, with the text: there are only
the answer is: 5 -/
test "no failure" do
  let till ← deploy Till
  expectFailure "there are only" (till.add 5)

/-- ✗ the answer is an error: "there are only 0" -/
test "an error where a value should be" do
  let till ← deploy Till
  check (← expectOk (till.withdraw 100)) == 5

/-- ✗ this does not hold after 5 rounds -/
test "what never happens" do
  let till ← deploy Till
  tickUntil (rounds := 5) do return (← till.get) == 5

/-- ✗ advanceTime 5
these are only 5 nanoseconds: `seconds 5`, `minutes 5`, `hours 5` and `days 5` are longer -/
test "a time without its unit" do advanceTime 5

/-! ## Without a check -/

/-- ✓ (no check, -/
test "no check at all" do
  let _ ← deploy Till

/-- ✓ (no check, -/
test "an early return" do
  let till ← deploy Till
  if (← till.get) == 0 then return
  check (← till.get) == 77

/-- ✓ (never came to the check in line 232, -/
test "a loop over nothing" do
  let till ← deploy Till
  check (← till.get) == 0
  for n in ([] : List Nat) do
    check (← till.add n) == 77

/-- ✓ (never came to the checks in lines 238, 239, -/
test "a condition that does not hold" do
  check 1 == 1
  if 1 + 1 == 3 then
    check 1 == 2
    expectFailure "nothing" (fail "something" : TestM Unit)

/-! ## More about what a check shows -/

/-- ✗ check (← till.whoami).isAnonymous
the answer: user "alice" -/
test "what the condition says about an answer" do
  let till ← deploy Till
  as (user "alice") do check (← till.whoami).isAnonymous

/-- ✗ check "".pushn 'a' 3000 ++ "b" == "".pushn 'a' 3000 ++ "c"
left: … aaa…aaab" (3003 characters)
right: … aaa…aaac" (3003 characters) -/
test "long texts that differ at the end" do
  check "".pushn 'a' 3000 ++ "b" == "".pushn 'a' 3000 ++ "c"

/-- ✗ check steps.size > 0 && steps.back! == 5
steps.size: 0
steps: #[] -/
test "a part of the condition that the check has not come to" do
  let steps : Array Nat := #[]
  check steps.size > 0 && steps.back! == 5

/-- ✗ check sum == 6
left: 3
right: 6
round: 3 -/
test "a round with the same number as the answer" do
  let mut sum := 0
  for round in [3, 4] do
    sum := round
    check sum == 6

def howMany (users : Array Principal) : Nat := users.size

/-- ✗ till.subtract (howMany users)
`subtract` trapped, called by the anonymous user: there are only 0
users: #[user "user 0", … user "user 12", … (459 characters) -/
test "many users beside a step that fails" do
  let till ← deploy Till
  let users := (Array.range 40).map fun i => user s!"user {i}"
  till.subtract (howMany users)

/-- ✗ check (← till.add 5) == 5 && (← as (user "alice") (till.add 5)) == 11
till.add 5: 5
as (user "alice") (till.add 5): 10 -/
test "two answers in a condition" do
  let till ← deploy Till
  check (← till.add 5) == 5 && (← as (user "alice") (till.add 5)) == 11

/-- ✗ check (← logs till) == #["thank you, alice"]
(Names stand for principals here. In a text, `{alice}` writes the one of alice, as in `s!"{alice} has paid"`.)
left: #["thank you, alice"]
right: #["thank you, alice"] -/
test "a name in a text" do
  let till ← deploy Till
  till.prints s!"thank you, {user "alice"}"
  check (← logs till) == #["thank you, alice"]

/-- ✗ it failed otherwise: no money for alice, 0
expected: no money for alice
(Names stand for principals here. -/
test "a name in the text of a failure" do
  let till ← deploy Till
  expectFailure "no money for alice" (do fail s!"no money for {user "alice"}, {(← till.get)}" : TestM Unit)

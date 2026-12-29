/-
Errors that a test does not look at. There is nothing in a new till, so each of these is wrong.
-/
import IC.Test
open IC.Test

import_canister Till from Till

def Till.withdrawTwice (till : Till) (n : Nat) : TestM (Except String Nat) := do
  discard <| till.withdraw n
  till.withdraw n

/-- ✗ Tests/Answers.lean:17: till.subtract 100
`subtract` trapped, called by the anonymous user: there are only 0 -/
test "a call that traps" do
  let till ← deploy Till
  till.subtract 100
  check (← till.get) == 0

/-- ✗ till.withdraw 100
the answer of `withdraw` to the anonymous user is an error, and the test does not look at it: "there are only 0" -/
test "an answer with an error" do
  let till ← deploy Till
  till.withdraw 100
  check (← till.get) == 0

/-- ✗ let _ ← till.withdraw 100
the answer of `withdraw` to the anonymous user is an error, and the test does not look at it: "there are only 0" -/
test "an answer with an error behind an underscore" do
  let till ← deploy Till
  let _ ← till.withdraw 100
  check (← till.get) == 0

/-- ✗ the answer of `take` to the anonymous user is an error, and the test does not look at it: Till.Outcome.err "there are only 0" -/
test "an error as in Motoko" do
  let till ← deploy Till
  till.take 100

/-- ✗ Tests/Answers.lean:45: till.withdraw 100
the answer of `withdraw` to alice is an error, and the test does not look at it: "there are only 5" -/
test "an answer to somebody" do
  let till ← deploy Till
  let _ ← as (user "alice") do
    till.add 5
    till.withdraw 100

/-- ✗ till.withdrawTwice 100
this gives an error, and the test does not look at it: "there are only 0" -/
test "an error that a function gives" do
  let till ← deploy Till
  till.withdrawTwice 100

/-- ✗ let _ ← till.withdrawTwice 100
this gives an error, and the test does not look at it: "there are only 0" -/
test "an error that a function gives, behind an underscore" do
  let till ← deploy Till
  let _ ← till.withdrawTwice 100

/-- ✗ this gives an error, and the test does not look at it: "there are only 5" -/
test "one of several answers" do
  let till ← deploy Till
  till.add 5
  concurrently #[till.withdraw 100, till.withdraw 200]

/-- ✗ attempt (till.subtract 100)
this gives an error, and the test does not look at it: trapped: there are only 0 -/
test "an attempt" do
  let till ← deploy Till
  attempt (till.subtract 100)

/-- ✗ let _ ← attempt (till.withdraw 100)
this gives an error, and the test does not look at it: "there are only 0" -/
test "an attempt whose answer has an error" do
  let till ← deploy Till
  let _ ← attempt (till.withdraw 100)

/-- ✗ Tests/Answers.lean:81: let _ ← submit (till.subtract 100)
nobody has asked for the answer: `subtract` trapped, called by the anonymous user: there are only 0 -/
test "a submitted call that traps" do
  let till ← deploy Till
  let _ ← submit (till.subtract 100)
  check (← till.get) == 0

/-- ✗ submit (till.withdraw 100)
nobody has asked for the answer of `withdraw` to alice, which is an error: "there are only 0" -/
test "a submitted call whose answer has an error" do
  let till ← deploy Till
  as (user "alice") do submit (till.withdraw 100)
  tick 5

/-- ✗ nobody has asked for the answer: `slowly` trapped, called by the anonymous user: there are only 0 -/
test "a submitted call that traps after many rounds" (replica := { applicationSubnets := 2 }) do
  let till ← deploy Till
  let _ ← submit (till.slowly (← deploy Till (subnet := 1)) 7)
  check (← till.get) == 0

/-- ✗ nobody has asked for the answer: `subtract` trapped, called by the anonymous user: there are only 0 -/
test "a submitted call that traps, and then a day" do
  let till ← deploy Till
  let _ ← submit (till.subtract 100)
  wait (days 1)

/-- ✗ let _ ← submit (till.fetch "https://example.com/")
nobody has asked for the answer, and there is none, also after 100 more rounds. (To leave a call open, submit it with `(← replica).submit`.)
nobody has answered these requests of canisters, which the test can do with `outcall`, after `submit`:
GET https://example.com/ -/
test "a submitted call that is still open" do
  let till ← deploy Till
  let _ ← submit (till.fetch "https://example.com/")

/-- ✗ let _ ← sent.result
this gives an error, and the test does not look at it: "there are only 0" -/
test "the answer to a submitted call" do
  let till ← deploy Till
  let sent ← submit (till.withdraw 100)
  let _ ← sent.result

/-- ✗ till.both 100
the answer of `both` to the anonymous user is an error, and the test does not look at it: "there are only 0" -/
test "an error in one of two results" do
  let till ← deploy Till
  till.both 100

/-- ✗ _ ← till.withdraw 100
the answer of `withdraw` to the anonymous user is an error, and the test does not look at it: "there are only 0" -/
test "an answer with an error behind an underscore without `let`" do
  let till ← deploy Till
  _ ← till.withdraw 100
  check (← till.get) == 0

/-- ✗ : till.subtract 100
`subtract` trapped, called by alice: there are only -/
test "one of two users, who come at the same time" do
  let till ← deploy Till
  discard <| concurrently #[
    as (user "alice") do
      till.subtract 100
      till.get,
    as (user "bob") do
      IO.sleep 300
      till.add 3]

/-- ✓ -/
test "a trap that the test expects" do
  let till ← deploy Till
  expectReject "there are only 0" (till.subtract 100)

/-- ✓ -/
test "a trap of a timer that the test has found in the logs" do
  let till ← deploy Till
  till.trapSoon
  wait (seconds 1)
  check (← logs till) == #["[TRAP]: in a timer"]

/-- ✓ Note: Till has trapped, and the test has not seen it: in a timer -/
test "a trap of a timer" do
  let till ← deploy Till
  till.trapSoon
  wait (seconds 1)
  check (← till.get) == 0

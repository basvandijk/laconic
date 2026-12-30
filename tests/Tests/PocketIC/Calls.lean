/-
Errors and calls, against what the Internet Computer promises of the execution of messages. The
numbers are those of https://docs.internetcomputer.org/references/message-execution-properties/.
-/
import IC.Test
open IC IC.Test

import_canister Calls from Calls

/-- Two canisters on one subnet, and one on another. -/
def three : TestM (Calls × Calls × Calls) := return (← deploy Calls, ← deploy Calls, ← deploy Calls (subnet := 1))

def two : PocketIC.Config := { applicationSubnets := 2 }

test "an error undoes what the message execution did, and a refusal keeps it (1, 5)" do
  let c ← deploy Calls
  expectFailure "CanisterCalledTrap: …nothing of this happened" c.failing
  check (← c.getCounter) == 0
  expectFailure "CanisterCalledTrap: …nor of this" c.trapping
  check (← c.getCounter) == 0
  expectFailure "CanisterCalledTrap: …index out of bounds" (c.panicking 5)
  check (← c.getCounter) == 0
  let refusal ← expectReject "but this did" c.refusing
  check refusal.rejectCode == "CanisterReject"
  check (← c.getCounter) == 7
  check (← c.excepting 0) == .error .none
  check (← c.getCounter) == 7
  check (← c.excepting 11) == .error (.tooMany (limit := 10))
  check (← c.getCounter) == 8
  check (← c.excepting 3) == .ok 3
  check (← c.catching) == "caught, and the counter is 9"

test "finally runs once, however the block ends" do
  let c ← deploy Calls
  for (how, result, count) in [("end", "ended", 1), ("return", "returned", 2), ("fail", "failed", 3)] do
    check (← c.inTheEnd how) == result
    check (← c.getCleaned) == count

test "other messages come between the parts of a method (2, 4)" (replica := two) do
  let (a, _, c) ← three
  let calls ← #["first", "second"].mapM fun name => submit (a.around c.canister name)
  for call in calls do discard call.result
  -- Nothing says which of the two messages is executed first, or gets its answer first.
  let events ← a.getEvents
  check (events.extract 0 2).qsort (· < ·) == #["first begins", "second begins"]
  check (events.extract 2).qsort (· < ·) == #["first ends", "second ends"]

test "calls of one canister by another arrive in their order (3)" (replica := two) do
  let (_, b, c) ← three
  for other in [b, c] do
    let a ← deploy Calls
    check (← a.many other.canister 100) == (Array.range 100).map (· + 1)
    check (← other.getEvents) == (Array.range 100).map toString

test "an error after an await undoes only what came after it (5)" (replica := two) do
  for (how, kept) in [("fail", 101), ("trap", 101), ("reject", 111)] do
    let (a, b, _) ← three
    expectFailure "later" (a.failsLater b.canister how)
    -- The finalizer ran once: after `fail` and `trap` in a message execution of its own.
    check (← a.getCleaned) == 1
    check (← a.getCounter) == kept
    check (← a.around b.canister "afterwards") == 1

test "every call has one response, which says what went wrong (7)" (replica := two) do
  let (a, b, c) ← three
  for other in [b, c] do
    let expected := ["ok 1", "not clean: …CANISTER_ERROR…on purpose", "not clean: …CANISTER_REJECT…on purpose",
      "not clean: …CANISTER_ERROR…arguments cannot be read", "not clean: the reply was not understood", "not clean: …CANISTER_ERROR…no …method…nothing",
      "ok 3", "clean: …DESTINATION_INVALID", "clean: the call was not made: it needs 10000000000000000000…cycles", "clean: the call was not made: too many cycles",
      "clean: the call was not made: the name of the method is too long", "clean: the call was not made: no price"]
    let results ← a.results other.canister
    check results.size == expected.length
    for result in results, parts in expected do
      check mentions result parts && result.startsWith (parts.splitOn "…").head!
    check results.filter (·.startsWith "ok") == #["ok 1", "ok 3"]
  check (← a.getCounter) == 0

test "an error thrown by await" (replica := two) do
  let (a, b, _) ← three
  let text ← a.awaitFailure b.canister true
  check text.startsWith "caught: "
  check mentions text "CANISTER_ERROR…on purpose"
  expectFailure "CANISTER_ERROR…on purpose" (a.awaitFailure b.canister false)
  check (← a.getCounter) == 2

test "futures" (replica := two) do
  let (a, b, _) ← three
  -- The other canister counts 1, 10, 100 and then 1000.
  check (← a.futures b.canister) == args(1 + 1 + 11 + 111 + 1111 + 5, "failed")
  check (← b.getCounter) == 1111
  check (← a.getEvents) == #["everything has started"]
  check (← a.someFail b.canister) == #[true, false, false]

test "a trap among several responses ends the method, and its caller learns of it" (replica := two) do
  let (a, b, _) ← three
  advanceTime (seconds 1)
  let call ← submit (a.trapsAmongMany b.canister)
  tick 5
  check (← a.getCleaned) == 1
  check (← call.result?).isNone
  -- With a `date`, all nodes get this one, and the canister needs no `transform`.
  (← outcall).answer (headers := #[("date", "now")])
  expectFailure "trapped while it waited" call.result
  check (← a.getCleaned) == 1
  check (← a.around b.canister "afterwards") == 2

test "cleaning up is for the blocks that are open" (replica := two) do
  let (a, b, _) ← three
  expectFailure "after the first block" (a.cleansOnce b.canister)
  check (← a.getCleaned) == 111
  check (← a.getEvents) == #["cleaning up: the call was not made: the method has trapped, and only cleans up"]
  check (← b.getCounter) == 2

test "a future belongs to the call of a method that started it" (replica := two) do
  let (a, b, _) ← three
  expectFailure "there is none" a.awaitsKept
  a.keeps b.canister
  expectFailure "a future can only be awaited by the call of the method that started it" a.awaitsKept

test "detached code goes on after the answer" (replica := two) do
  let (a, _, c) ← three
  check (← a.leaves c.canister) == "answer"
  check (← a.getEvents) == #["answered"]
  tick 10
  check (← a.getEvents) == #["answered", "done"]

test "a call without a response" (replica := two) do
  let (a, b, _) ← three
  a.sends b.canister
  tick 5
  check (← b.getCounter) == 1

test "cycles are accepted or come back (10)" (replica := two) do
  let (a, b, c) ← three
  for other in [b, c] do
    for (offered, taken) in [(10 ^ 12, 4 * 10 ^ 11), (10 ^ 11, 10 ^ 12), (0, 5)] do
      let (took, refunded, cost) ← a.pay other.canister offered taken
      let least := min offered taken
      check took == least
      check refunded == offered - least
      check cost ≥ least
      check cost < least + 10 ^ 9
    check (← a.meet other.canister 1000 1000) == .ok ()
    let .error reason ← a.meet other.canister 1000 999 | fail "999 cycles were enough"
    check mentions reason "this call costs 1000 cycles, and came with 999"

test "a lock keeps others out until the method ends or traps" (replica := two) do
  let (a, _, c) ← three
  let calls ← #["x", "x", "y"].mapM fun key => submit (a.exclusive c.canister key false)
  -- Messages of users come in any order, so it can be either of the first two that waits for `x`.
  let results ← calls.mapM fun call => attempt call.result
  let failed := (results.extract 0 2).filterMap fun | .error e => some e.rejectMessage | .ok _ => none
  check failed.size == 1
  check mentions failed[0]! "busy"
  check results[2]!.toOption.isSome
  expectFailure "with the lock" (a.exclusive c.canister "x" true)
  check (← a.exclusive c.canister "x" false) == 4

test "a call that is too large is not made" (replica := two) do
  let (a, b, c) ← three
  let limit := 10 * 1024 * 1024 - 3
  for other in [b, c] do check mentions (← a.sized other.canister (limit + 1)) "was not made: the argument is too large"
  check mentions (← a.sized b.canister limit) "magic number"
  check mentions (← a.sized c.canister limit) "exceeding the limit"

test "a call with a bounded wait ends without a response (8, 9)" (replica := two) do
  let (a, _, c) ← three
  let call ← submit (a.impatient c.canister)
  let request ← outcall
  let before ← time
  advanceTime (seconds 20)
  let (unknown, some deadline) ← call.result | fail "there is no deadline"
  check unknown
  check deadline > before - seconds 10
  check deadline ≤ before + seconds 11
  -- The other canister did its work all the same.
  check (← c.getCounter) == 1
  request.answer (headers := #[("date", "now")])
  tick 5

test "a reference to a method, for another canister to call" (replica := two) do
  let (a, _, c) ← three
  check (← a.withReference c.canister 21) == 42

test "composite queries" (replica := two) do
  let (a, b, _) ← three
  check (← a.quadruple b.canister 5) == 20
  check mentions (← a.cannotPay b.canister) "cannot send cycles"

test "large messages" (replica := two) do
  let (a, b, c) ← three
  check (← a.echoed b.canister 2_000_000)
  check (← a.echoed c.canister 1_900_000)
  check (← a.doubled b.canister 200_000)

test "long loops take neither stack nor memory" (replica := two) do
  let (a, b, _) ← three
  check (← a.loops b.canister 300 0) == 600
  check (← a.loops b.canister 0 1_000_000) == 500_000

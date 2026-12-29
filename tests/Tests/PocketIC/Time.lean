/-
A test moves the clock itself, often by days at once. PocketIC forgets what is older than five minutes, so the library has to look for answers in time.
-/
import IC.Test
open IC IC.Test

import_canister Calls from Calls
import_canister Clock from Timers
import_canister Sys from System

test "the answer to a message, after any time" do
  let c ← deploy Clock
  let mut turns := 0
  -- Five minutes are the limit of PocketIC, for messages that had no round yet and for answers.
  for (rounds, nanos) in [(0, seconds 299), (0, seconds 301), (0, days 1), (2, seconds 299), (2, seconds 301), (2, days 1)] do
    let sent ← submit (c.many 3)
    tick rounds
    advanceTime nanos
    sent.result
    -- It has come to the canister, and once.
    wait (seconds 1)
    turns := turns + 3
    check (← c.getTurns) == turns

test "the answer to a message, after eighty minutes in small steps" do
  let c ← deploy Clock
  let sent ← submit (c.many 3)
  for _ in [0:20] do wait (minutes 4) (rounds := 1)
  sent.result
  check (← c.getTurns) == 3

test "an answer that comes when the message is old already" (replica := { applicationSubnets := 2 }) do
  let (a, b) := (← deploy Calls, ← deploy Calls (subnet := 1))
  let mut count := 0
  for rounds in [0, 1] do
    let first ← submit (a.around b "first")
    let second ← submit (a.failsLater b "fail")
    tick rounds
    check (← first.result?) == none
    for _ in [0:4] do wait (minutes 10) (rounds := 1)
    count := count + 1
    check (← first.result) == count
    expectFailure "later" second.result

test "an answer that comes while the test waits for another one, when both messages are old" (replica := { applicationSubnets := 2 }) do
  let (a, b) := (← deploy Calls, ← deploy Calls (subnet := 1))
  let first ← submit (a.loops b 1 0)
  let second ← submit (a.loops b 5 0)
  advanceTime (minutes 10)
  check (← second.result) == 10
  check (← first.result) == 2

test "an answer that is there already" do
  let c ← deploy Calls
  let sent ← submit (c.add 5)
  let begin ← time
  check (← sent.result?) == none
  -- That has made no round.
  check (← time) == begin
  tick 2
  check (← sent.result?) == some 5
  wait (days 1)
  check (← sent.result?) == some 5
  check (← sent.result) == 5
  -- Who has looked at an error this way may end the test.
  let refused ← submit (c.excepting 11)
  tick 2
  check (← refused.result?) == some (.error (.tooMany (limit := 10)))

test "an answer that nobody asks for does no harm if it is no error" do
  let c ← deploy Calls
  discard <| submit (c.add 5)
  wait (days 1)
  check (← c.getCounter) == 5

test "queries see the time to which the test has moved the clock" do
  let c ← deploy Sys ("x", none)
  let begin ← time
  advanceTime (days 1)
  check (← c.queryInfo).time ≥ begin + days 1
  advanceTime (days 1)
  check (← c.updateInfo).time ≥ begin + days 2
  check (← time) - begin < days 2 + seconds 1

test "`tick` makes as many rounds as it should" do
  -- Each of them lets a nanosecond pass.
  let begin ← time
  tick
  check (← time) == begin + 1
  tick 7
  check (← time) == begin + 8

test "`wait` makes rounds after the time has passed" do
  let c ← deploy Clock
  c.many 1
  wait (seconds 1)
  -- A query of the test itself would make a round if there had been none.
  check (← (← replica).query c.getTurns) == 1

test "`tickUntil` looks after each round, and no longer than it should" do
  let looks ← IO.mkRef 0
  let holds (after : Nat) : TestM Bool := do
    looks.modify (· + 1)
    return (← looks.get) > after
  tickUntil (holds 3)
  check (← looks.get) == 4
  looks.set 0
  expectFailure "this does not hold after 5 rounds" (tickUntil (holds 100) (rounds := 5))
  check (← looks.get) == 6

test "a timer runs as soon as its time has come" do
  let c ← deploy Clock
  c.many 1
  advanceTime (seconds 1 - 1_000_000)
  tick 10
  check (← c.getTurns) == 0
  advanceTime 1_000_000
  tickUntil do return (← c.getTurns) == 1

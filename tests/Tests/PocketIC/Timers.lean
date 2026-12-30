/-
Timers: that they run on time and in order, by themselves, and once.
-/
import IC.Test
open IC IC.Test

import_canister Timers from Timers

/-- In nanoseconds. This is not `seconds 1`, with which the canister sets its timers: a mistake in that would not show. -/
def second : Nat := 1_000_000_000

/-- Lets time pass, in steps of a second. After each there are only three rounds, so that a timer that comes late shows. -/
def pass (n : Nat) : TestM Unit := do for _ in [0:n] do wait second (rounds := 3)

/-- What has happened since the canister was installed. -/
def happened (c : Timers) : TestM (Array String) := return (← c.getEvents).extract 1

/-- The canister has trapped so many times, with this error, and nothing else is in its log. -/
def hasTrapped (c : Timers) (count : Nat) (error : String) : TestM Unit := do
  check (← logs c) == .replicate count s!"[TRAP]: {error}"

test "a timer set in canister_init calls the canister itself" do
  let c ← deploy Timers
  tick 3
  check (← c.getEvents) == #["started: true"]

test "timers run in the order of their times, and a trap in one harms none of the others" do
  let c ← deploy Timers
  tick 3
  c.several
  pass 4
  check (← happened c) == #["first", "second", "third"]
  hasTrapped c 1 "a timer that traps"

test "timers that are due at once run in the order of their times" do
  let c ← deploy Timers
  tick 3
  c.several
  wait (5 * second) (rounds := 3)
  -- Their calls are made in this order. The responses come in the same one here, which nothing promises.
  check (← happened c) == #["first", "second", "third"]
  hasTrapped c 1 "a timer that traps"

test "a timer sets itself again" do
  let c ← deploy Timers
  tick 3
  c.startCounting
  pass 4
  check (← happened c) == #["count 2", "count 1", "count 0"]

test "an interval runs until it is cancelled, and leaves out what it missed" do
  let c ← deploy Timers
  c.startInterval
  pass 3
  check (← c.getTurns) == 3
  wait (1000 * second)
  check (← c.getTurns) == 4
  pass 1
  check (← c.getTurns) == 5
  check (← c.stopInterval) == false
  pass 3
  check (← c.getTurns) == 5

test "an interval leaves out the turns that come while it is not finished" do
  let c ← deploy Timers
  c.startSlow
  pass 4
  check (← c.getTurns) == 1
  -- With a `date`, all nodes get this one, and the canister needs no `transform`.
  (← outcall).answer (headers := #[("date", "now")])
  pass 4
  check (← c.getTurns) == 2

test "a timer that has run is not set any more, also if it trapped" do
  let c ← deploy Timers
  c.startOnce
  check (← c.areSet) == #[true, true]
  pass 2
  check (← c.areSet) == #[false, false]
  hasTrapped c 1 "once"

test "a trap after an await runs the finalizer, and the interval goes on" do
  let c ← deploy Timers
  tick 3
  c.late
  pass 3
  check (← happened c) == #["cleaned up", "cleaned up", "cleaned up"]
  hasTrapped c 3 "too late"

test "an interval goes on after a trap before the first await" do
  let c ← deploy Timers
  c.startTrapping
  pass 3
  hasTrapped c 3 "every second"

test "more timers at a time than the system lets a canister call itself" do
  let c ← deploy Timers
  c.many 1200
  wait second (rounds := 12)
  check (← c.getTurns) == 1200

test "an upgrade removes timers, except those of @[every]" do
  let c ← deploy Timers
  tick 3
  c.startInterval
  pass 2
  upgrade c
  pass 8
  check (← c.getTurns) == 2
  check (← c.getEvents) == #["started: true", "always"]
  pass 7
  check (← c.getEvents) == #["started: true", "always", "always"]

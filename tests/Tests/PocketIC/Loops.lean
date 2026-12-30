/-
Loops in code that may wait.
-/
import IC.Test
open IC IC.Test

import_canister Loops from Loops

/-- The methods with a loop. All of them give half of a number, and nothing else in the canister has such a type. -/
def loops := (methodsOf Loops).filter fun method => method.arguments == [.nat] && method.results == [.nat] && method.annotations.isEmpty

test "a million rounds take no stack" do
  check loops.length ≥ 24
  for { name, .. } in loops do step name do check (← ask (← deploy Loops) name [.nat 1_000_000]) == [.nat 500_000]

test "they have the elements that they have to" do
  let c ← deploy Loops
  check (← c.differences false) == #[]
  check (← c.differences true) == #[]

test "giving back the stack changes nothing else" do
  check (← (← deploy Loops).starts) == #["the future", "the method"]
  check (← (← deploy Loops).share) == #["first", "second"]
  check (← (← deploy Loops).catches) == #["finally", "caught: an error"]
  let c ← deploy Loops
  expectReject "after 2000 rounds" c.undone
  check (← c.getCount) == 0
  expectReject "after waiting" c.cleans
  check (← c.getCount) == 4000
  check (← c.getEvents) == #["inner", "outer"]

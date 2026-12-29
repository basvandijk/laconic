/-
Tests that take longer than `--limit 10`. The runner has to end them, and the others of the file have to run all the same.
-/
import IC.Test
open IC.Test

import_canister Till from Till

/-- ✗ tick
the test takes longer than 10 s; it was at /…
the logs of Till:
this is why -/
test "rounds without an end" do
  let till ← deploy Till
  till.prints "this is why"
  repeat tick

/-- ✗ it does not end, although it waits for nothing in PocketIC -/
test "a loop that waits for nothing" do
  repeat IO.sleep 100

/-- ✓ -/
test "a test beside those without an end" do check 1 == 1

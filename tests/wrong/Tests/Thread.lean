/-
A panic in a thread, after its test has ended. The test passes, but the run has to fail.
-/
import IC.Test
open IC.Test

def numbers : Array Nat := #[1, 2]

/-- ✓ -/
test "a thread that goes on" do
  discard <| (IO.asTask (do IO.sleep 300; return numbers[numbers.size]!) : IO _)
  check 1 == 1

/-- ✓ -/
test "a test that runs longer than the thread" do
  IO.sleep 2000
  check 1 == 1

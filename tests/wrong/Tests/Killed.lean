/-
Something kills the process that runs these tests, as the system does when there is no memory left. The other tests have to run all the same.
-/
import IC.Test
open IC.Test

/-- ✗ the program that ran this test has ended, with the status 137. Something has killed it, as the system does when there is no memory left -/
test "a process that is killed, while a program of the test goes on" do
  let _ ← IO.Process.spawn { cmd := "sleep", args := #["60"], stdin := .null }
  IO.sleep 300
  discard <| IO.Process.output { cmd := "sh", args := #["-c", "kill -s KILL $PPID"] }
  IO.sleep 1000

/-- ✓ -/
test "a test that is over before" do check 1 == 1

/-- ✗ check 1 == 2 -/
test "a mistake that is found after it" do
  IO.sleep 1500
  check 1 == 2

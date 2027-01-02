/-
For `--limit 10 --jobs 2`: a test without an end, and two others beside it, one after the other. The runner ends the process 20 seconds after the
start of the loop. The second test is always running then, so it has to run again.

The order does not depend on the speed of the computer. PocketIC has 10 seconds to make an instance, or the test fails, and 5 seconds to delete it. So
the first test is over before the process ends, and the second one has enough time when it runs again.
-/
import IC.Test
open IC.Test

/-- Does the loop run in this process? When the second test runs again, it is in a new process, without the loop. -/
initialize hasLoop : IO.Ref Bool ← IO.mkRef false

/-- ✗ it does not end, although it waits for nothing in PocketIC -/
test "a loop that has no end" do
  hasLoop.set true
  repeat IO.sleep 100

def isFirst (directory : System.FilePath) : System.FilePath := directory / "the first is running"

/-- ✓ -/
test "the first beside it" do
  let file := isFirst (← replica).server.directory
  IO.FS.writeFile file ""
  IO.sleep 3000
  IO.FS.removeFile file
  check true

/-- ✓ -/
test "the second beside it" do
  check !(← (isFirst (← replica).server.directory).pathExists)
  while ← hasLoop.get do IO.sleep 100
  -- Longer than the first test. So if the runner counted the time from the first start of this one, it would end it here.
  IO.sleep 4000

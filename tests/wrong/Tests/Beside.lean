/-
For `--limit 1 --jobs 2`: a test without an end, and beside it two others, one after the other. When the runner ends the process, the last one is not
done, so it has to run again.
-/
import IC.Test
open IC.Test

/-- ✗ it does not end, although it waits for nothing in PocketIC -/
test "a loop that has no end" do
  repeat IO.sleep 100

def isFirst (directory : System.FilePath) : System.FilePath := directory / "the first is running"

/-- ✓ -/
test "the first beside it" do
  let file := isFirst (← replica).server.directory
  IO.FS.writeFile file ""
  IO.sleep 6000
  IO.FS.removeFile file
  check true

/-- ✓ -/
test "the second beside it" do
  check !(← (isFirst (← replica).server.directory).pathExists)
  IO.sleep 6000

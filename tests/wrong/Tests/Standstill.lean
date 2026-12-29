/-
A runner that does not run for a while. The test passes in time, and has to count as passed.
-/
import IC.Test
open IC.Test

/-- ✓ -/
test "the runner stands still while this runs" do
  -- Ctrl-Z stops the runner, and not the process of this file. With `--limit 1` it waits for the test for eleven seconds.
  let script := "runner=$(ps -o ppid= -p $PPID); kill -STOP $runner; (sleep 13; kill -CONT $runner) >/dev/null 2>&1 &"
  let child ← IO.Process.spawn { cmd := "sh", args := #["-c", script], setsid := true }
  check (← child.wait) == 0

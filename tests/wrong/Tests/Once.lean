/-
A crash that does not happen again. Both tests pass when they run one at a time, but the run has to fail.
-/
import IC.Test
open IC.Test

/-- ✓ -/
test "a crash, but only the first time" do
  let directory := (← replica).server.directory
  unless ← (directory / "crashed").pathExists do
    -- If no other test ran, it would be clear whose crash this is.
    while !(← (directory / "other").pathExists) do IO.sleep 10
    IO.FS.writeFile (directory / "crashed") ""
    discard <| IO.Process.output { cmd := "sh", args := #["-c", "kill -s KILL $PPID"] }
  check 1 == 1

/-- ✓ -/
test "a test that runs at the same time" do
  let directory := (← replica).server.directory
  IO.FS.writeFile (directory / "other") ""
  while !(← (directory / "crashed").pathExists) do IO.sleep 10
  IO.sleep 2000
  check 1 == 1

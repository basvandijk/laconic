/-
PocketIC ends while tests use it. `Tests/PocketIC/Runner.lean` runs these alone, since all tests of a run have the same server.
-/
import IC.Test
open IC.Test

import_canister Till from Till

/-- Ends the PocketIC server of this run, and no other: its command has the folder of this run in it. (The second test finds none any more.) -/
def endServer : TestM Unit := do
  let directory := (← replica).server.directory
  -- Both have a canister then.
  IO.sleep 1500
  discard <| IO.Process.output { cmd := "pkill", args := #["-KILL", "-f", s!"^[^ ]*pocket-ic[^ ]* --port-file {directory}/"] }

/-- ✗ let result ← attempt (till.add 5) -/
test "an attempt without a server is no result" do
  let till ← deploy Till
  endServer
  let result ← attempt (till.add 5)
  check result matches .error _

/-- ✗ -/
test "a call that was submitted to a server that has ended" do
  let till ← deploy Till
  let _ ← submit (till.add 5)
  tick 3
  check true
  endServer

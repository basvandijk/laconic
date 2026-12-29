/-
PocketIC hangs. `Tests/PocketIC/Runner.lean` runs these alone, with `--limit 10`, since all tests of a run have the same server.
-/
import IC.Test
open IC.Test

import_canister Till from Till

/-- Does the server hang already? -/
initialize hangs : IO.Ref Bool ← IO.mkRef false

/-- Stops the PocketIC server of this run, and no other: its command has the folder of this run in it. The script that will end the server has that too, but
begins with `sh`. -/
def stopServer : TestM Unit := do
  let file := s!" --port-file {(← replica).server.directory}/"
  discard <| IO.Process.output { cmd := "pkill", args := #["-STOP", "-f", s!"^[^ ]*pocket-ic[^ ]*{file}"] }
  -- On a busy computer it goes on for a while.
  while !(← hangs.get) do
    let { stdout, .. } ← IO.Process.output { cmd := "ps", args := #["-A", "-o", "state=,command="] }
    hangs.set ((stdout.splitOn "\n").any fun line => line.startsWith "T" && line.contains file)

/-- ✗ till.add 5
the test takes longer than 10 s; it was at /update/submit_ingress_message -/
test "a call that waits for a server that hangs" do
  let till ← deploy Till
  stopServer
  till.add 5

/-- ✗ let till ← deploy Till
the test takes longer than 10 s; it was at /instances -/
test "a test that begins when the server hangs" do
  while !(← hangs.get) do IO.sleep 10
  let till ← deploy Till
  check (← till.get) == 0

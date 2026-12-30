import Tests.Basics
import Tests.Bls12381.Field
import Tests.Bls12381.Hash
import Tests.Certificate
import Tests.Certified
import Tests.Http

/-- `lake exe tests`, which `lake test` runs too, or `lake exe tests <seed> <rounds>` for other or more random data. -/
def main (args : List String) : IO UInt32 := do
  let seed := (args[0]?.bind (·.toNat?)).getD 1
  let rounds := (args[1]?.bind (·.toNat?)).getD 2000
  -- One after another, in as many processors as there are.
  let tests : List (String × IO String) := [
    ("codec", do return toString (repr (← Tests.Codec.differential seed rounds))),
    ("codec, other data", do return toString (repr (← Tests.Codec.differential (seed + 1000) rounds))),
    ("codec, records in records", do return toString (repr (← Tests.Codec.recordsWithoutValues seed rounds))),
    ("codec, long containers", do return toString (repr (← Tests.Codec.longContainers seed (rounds / 4)))),
    ("numbers", do Tests.Basics.powers; Tests.Basics.repeatedly "numbers" seed rounds Tests.Basics.numbers; Tests.Basics.anyNumbers seed (5 * rounds); return ""),
    ("principals", do Tests.Basics.repeatedly "principals" seed rounds Tests.Basics.principals; return ""),
    ("subtypes", do Tests.Basics.repeatedly "subtypes" seed (10 * rounds) Tests.Basics.subtypes; return ""),
    ("order", do Tests.Basics.repeatedly "order" seed rounds Tests.Basics.order; return ""),
    ("descriptions", do Tests.Basics.descriptions; return ""),
    ("containers", do Tests.Basics.repeatedly "containers" seed (rounds / 4) Tests.Basics.containers; return ""),
    ("certified maps", do Tests.Basics.repeatedly "certified maps" seed (rounds / 4) Tests.Certified.maps; return ""),
    ("signatures of subnets, the fields", do
      Tests.Basics.repeatedly "Fp" seed (rounds / 40) Tests.Bls12381.fp
      Tests.Basics.repeatedly "Fp2" seed (rounds / 40) Tests.Bls12381.fp2
      Tests.Basics.repeatedly "Fp12" seed (rounds / 100) Tests.Bls12381.fp12; return ""),
    ("signatures of subnets, G1", do
      Tests.Basics.repeatedly "the curve" seed (rounds / 100) (Tests.Bls12381.points Tests.Bls12381.g1)
      Tests.Basics.repeatedly "the group" seed (rounds / 40) (Tests.Bls12381.membership Tests.Bls12381.g1)
      Tests.Basics.repeatedly "the isogeny" seed (rounds / 40) Tests.Bls12381.isogeny; return ""),
    ("signatures of subnets, G2", do
      Tests.Basics.repeatedly "the curve" seed (rounds / 100) (Tests.Bls12381.points Tests.Bls12381.g2)
      Tests.Basics.repeatedly "the group" seed (rounds / 40) (Tests.Bls12381.membership Tests.Bls12381.g2); return ""),
    ("signatures of subnets", do
      Tests.Basics.repeatedly "pairings" seed (rounds / 200) Tests.Bls12381.pairings
      Tests.Basics.repeatedly "signatures" seed (rounds / 40) Tests.Bls12381.signing
      Tests.Bls12381.damagedSignatures; return ""),
    ("CBOR", do Tests.Basics.repeatedly "CBOR" seed (rounds / 8) Tests.Cbor.values; return ""),
    ("hash trees", do
      Tests.Basics.repeatedly "numbers" seed rounds Tests.HashTree.numbers
      Tests.Basics.repeatedly "trees" seed rounds Tests.HashTree.trees; return ""),
    ("certificates", do
      Tests.Certificate.right; Tests.Certificate.twoSubnets; Tests.Certificate.ages; Tests.Certificate.refused; Tests.Certificate.forms
      Tests.Certificate.shiftedHashes; Tests.Certificate.witnesses; return ""),
    ("recorded certificates", do
      Tests.Certificate.accepted; Tests.Certificate.contents; Tests.Certificate.exchanged; Tests.Certificate.smaller
      Tests.Certificate.damaged seed (rounds / 4); return ""),
    ("base64", do Tests.Basics.repeatedly "base64" seed rounds Tests.Basics.base64; Tests.Basics.largeBase64; return "")]
  -- This one runs first, and alone. The client works in the same threads as the tests above, which would keep it waiting, and after half a minute it
  -- gives up.
  let alone : List (String × IO String) := [("HTTP", do Tests.Http.client; return "")]
  let mut failures := 0
  for tests in [alone, tests] do
    let running ← tests.mapM fun (name, test) => return (name, ← IO.asTask test)
    for (name, task) in running do
      match task.get with
      | .ok details => IO.println s!"ok      {name}{if details.isEmpty then "" else s!": {details}"}"
      | .error e => IO.println s!"FAILED  {name}: {e}"; failures := failures + 1
      -- If the next one hangs, its name is the one that is missing, also in a file.
      (← IO.getStdout).flush
  return if failures == 0 then 0 else 1

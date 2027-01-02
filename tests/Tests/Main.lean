import Tests.Basics
import Tests.Bip340
import Tests.Bls12381.Field
import Tests.Bls12381.Hash
import Tests.Certificate
import Tests.Certified
import Tests.Ecdsa
import Tests.Ed25519
import Tests.Html
import Tests.Http
import Tests.Keys
import Tests.Pages
import Tests.Places
import Tests.Responses
import Tests.Stored
import Tests.Types
import Tests.Views

private def ecdsa {p : Nat} [IC.Curve (IC.Curve.Residue p)] (c : Tests.Ecdsa.Ecdsa p) (seed rounds : Nat) : IO Unit := do
  Tests.Ecdsa.damagedSignature c
  Tests.Basics.repeatedly "the field" seed (rounds / 10) (Tests.Ecdsa.field c)
  Tests.Basics.repeatedly "the curve" seed (rounds / 10) (Tests.Ecdsa.curve c)
  Tests.Basics.repeatedly "encodings" seed (rounds / 10) (Tests.Ecdsa.encodings c)
  Tests.Basics.repeatedly "signatures" seed (rounds / 40) (Tests.Ecdsa.signing c)

/-- `lake exe tests`, which `lake test` runs too, or `lake exe tests <seed> <rounds>` for other or more random data. With a text behind that, only
the tests whose names have it in them. -/
def main (args : List String) : IO UInt32 := do
  let seed := (args[0]?.bind (·.toNat?)).getD 1
  let rounds := (args[1]?.bind (·.toNat?)).getD 2000
  -- One after another, in as many processors as there are.
  let tests : List (String × IO String) := [
    ("Candid", do return toString (repr (← Tests.Candid.differential seed rounds))),
    ("Candid, other data", do return toString (repr (← Tests.Candid.differential (seed + 1000) rounds))),
    ("Candid, records in records", do return toString (repr (← Tests.Candid.recordsWithoutValues seed rounds))),
    ("Candid, long containers", do return toString (repr (← Tests.Candid.longContainers seed (rounds / 4)))),
    ("numbers", do Tests.Basics.powers; Tests.Basics.repeatedly "numbers" seed rounds Tests.Basics.numbers; Tests.Basics.anyNumbers seed (5 * rounds); return ""),
    ("principals", do Tests.Basics.repeatedly "principals" seed rounds Tests.Basics.principals; return ""),
    ("subtypes", do Tests.Basics.repeatedly "subtypes" seed (10 * rounds) Tests.Basics.subtypes; return ""),
    ("order", do Tests.Basics.repeatedly "order" seed rounds Tests.Basics.order; return ""),
    ("descriptions", do Tests.Basics.descriptions; return ""),
    ("type tables", do Tests.Basics.repeatedly "type tables" seed rounds Tests.Types.tables; return ""),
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
    ("ECDSA, secp256k1", do ecdsa Tests.Ecdsa.k1 seed rounds; Tests.Ecdsa.wycheproof Tests.Ecdsa.k1 "secp256k1.csv" (cases := 252) (valid := 167); return ""),
    ("ECDSA, secp256r1", do ecdsa Tests.Ecdsa.r1 seed rounds; Tests.Ecdsa.wycheproof Tests.Ecdsa.r1 "secp256r1.csv" (cases := 262) (valid := 173); return ""),
    ("BIP 340", do
      Tests.Bip340.vectors; Tests.Bip340.damagedSignature
      Tests.Basics.repeatedly "signatures" seed (rounds / 40) Tests.Bip340.signing; return ""),
    ("Ed25519, the curve", do
      Tests.Basics.repeatedly "the field" seed (rounds / 10) Tests.Ed25519.field
      Tests.Basics.repeatedly "the curve" seed (rounds / 10) Tests.Ed25519.curve; return ""),
    ("Ed25519", do
      Tests.Ed25519.wycheproof; Tests.Ed25519.zip215; Tests.Ed25519.damagedSignature
      Tests.Basics.repeatedly "signatures" seed (rounds / 40) Tests.Ed25519.signing; return ""),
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
    ("HTML", do
      Tests.Basics.repeatedly "anywhere" seed (2 * rounds) Tests.Html.anywhere
      Tests.Basics.repeatedly "places" seed rounds Tests.Html.places
      Tests.Basics.repeatedly "addresses" seed rounds Tests.Html.addresses
      if let some wrong := Tests.Html.nowhere then throw (.userError wrong)
      return ""),
    ("web pages", do
      Tests.Basics.repeatedly "fields" seed rounds Tests.Pages.fields
      Tests.Basics.repeatedly "routes" seed (5 * rounds) Tests.Pages.routes; return ""),
    ("proofs of web pages", do Tests.Responses.examples; Tests.Basics.repeatedly "trees" seed (rounds / 2) Tests.Places.trees; return ""),
    ("who has read a variable", do Tests.Views.watches seed (10 * rounds); return ""),
    ("base64", do Tests.Basics.repeatedly "base64" seed rounds Tests.Basics.base64; Tests.Basics.largeBase64; return ""),
    ("stable keys", do Tests.Keys.run seed rounds; return ""),
    ("stable keys of an earlier version", do
      let (accepted, needless) ← Tests.Keys.changes seed (rounds / 20)
      return s!"{accepted.length} changes accepted, {needless.length} refused for which no key was found that could not stay"),
    ("stable values", do
      Tests.Stored.numbers; Tests.Basics.repeatedly "texts of types" seed rounds Tests.Stored.texts
      return toString (repr (← Tests.Stored.differential seed (rounds / 4)))),
    ("stable values, histories", do return toString (repr (← Tests.Stored.histories seed rounds)))]
  -- This one runs first, and alone. The client works in the same threads as the tests above, which would keep it waiting, and after half a minute it
  -- gives up.
  let alone : List (String × IO String) := [("HTTP", do Tests.Http.client; return "")]
  let wanted := [alone, tests].map (·.filter fun (name, _) => args[2]?.all fun (part : String) => name.contains part)
  if wanted.all (·.isEmpty) then
    IO.eprintln "no test has this text in its name"
    return 1
  let mut failures := 0
  for tests in wanted do
    let running ← tests.mapM fun (name, test) => return (name, ← IO.asTask test)
    for (name, task) in running do
      match task.get with
      | .ok details => IO.println s!"ok      {name}{if details.isEmpty then "" else s!": {details}"}"
      | .error e => IO.println s!"FAILED  {name}: {e}"; failures := failures + 1
      -- If the next one hangs, its name is the one that is missing, also in a file.
      (← IO.getStdout).flush
  return if failures == 0 then 0 else 1

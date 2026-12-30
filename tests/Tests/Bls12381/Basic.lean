/-
What the tests of the signatures of subnets have in common: random elements of their fields, encodings, and keys that sign.
-/
import IC.Bls12381
import Tests.Signatures

namespace Tests.Bls12381
open IC IC.Bls12381 Signatures

instance : Random Fp2 := ⟨return ⟨← Random.any, ← Random.any⟩⟩
instance : Random Fp12 := ⟨return ⟨← Random.any, ← Random.any, ← Random.any, ← Random.any, ← Random.any, ← Random.any⟩⟩

/-! ## Keys and signatures

The library only checks signatures. These make some for the tests. They are not for secrets: how long they take depends on the key. -/

private def flags (larger : Bool) : Nat := if larger then 0b101 <<< 381 else 0b100 <<< 381

def compressG1 (P : G1) : ByteArray :=
  let (x, y) := P.affine?.get!
  numberBytes (flags (Curve.sign y) + x.toNat) 48

def compressG2 (P : G2) : ByteArray :=
  let (x, y) := P.affine?.get!
  numberBytes (flags (Curve.sign y) + x.im.toNat) 48 ++ numberBytes x.re.toNat 48

def publicKey (secret : Nat) : ByteArray := compressG2 (G2.generator.mul secret)

def sign (secret : Nat) (message : ByteArray) : ByteArray := compressG1 ((hashToG1 message domain).mul secret)

end Tests.Bls12381

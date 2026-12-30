/-
What the tests of signatures have in common: random elements of the fields and curves, encodings, and keys that sign.
-/
import IC.Bls12381
import IC.Principal
import Tests.Random

namespace Tests.Bls12381
open IC.Bls12381

/-- Fields of which the tests take random elements. -/
class Random (F : Type) where
  any : Gen F

/-- Also negative numbers, and ones that are larger than `p`: these stand for their remainders. -/
instance : Random Fp := ⟨return ⟨(← below (6 * p) : Nat) - 3 * (p : Int)⟩⟩
instance : Random Fp2 := ⟨return ⟨← Random.any, ← Random.any⟩⟩
instance : Random Fp12 := ⟨return ⟨← Random.any, ← Random.any, ← Random.any, ← Random.any, ← Random.any, ← Random.any⟩⟩

/-- A random point of the curve, which is hardly ever in the group. There is one for about every other x-coordinate. -/
partial def anyPoint [Curve F] [Random F] [Inhabited F] : Gen (Point F) := do
  match Point.ofX? (← Random.any (F := F)) (← once 2) with
  | some P => return P
  | none => anyPoint

def anyBytes (size : Nat) : Gen ByteArray := return numberBytes (← below (256 ^ size)) size

/-- Changes one of the bits. -/
def flip (bytes : ByteArray) (bit : Nat) : ByteArray := bytes.set! (bit / 8) (bytes[bit / 8]! ^^^ (1 <<< (bit % 8).toUInt8))

/-- The first of these for which something does not hold. It tries all of them at the same time, on as many processors as there are. -/
def firstWrong (xs : List α) (holds : α → Bool) : Option α :=
  ((xs.map fun x => (x, Task.spawn fun _ => holds x)).find? (!·.2.get)).map (·.1)

/-! ## Keys and signatures

The library only checks signatures. These make some for the tests. They are not for secrets: how long they take depends on the key. -/

private def flags (larger : Bool) : Nat := if larger then 0b101 <<< 381 else 0b100 <<< 381

def compressG1 (P : G1) : ByteArray :=
  let (x, y) := P.affine?.get!
  numberBytes (flags (Curve.isLarger y) + x.toNat) 48

def compressG2 (P : G2) : ByteArray :=
  let (x, y) := P.affine?.get!
  numberBytes (flags (Curve.isLarger y) + x.im.toNat) 48 ++ numberBytes x.re.toNat 48

def publicKey (secret : Nat) : ByteArray := compressG2 (G2.generator.mul secret)

def sign (secret : Nat) (message : ByteArray) : ByteArray := compressG1 ((hashToG1 message domain).mul secret)

end Tests.Bls12381

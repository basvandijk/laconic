import IC.Curve.Point

/-!
What the two curves for ECDSA signatures have in common, secp256k1 and secp256r1. Their numbers have 256 bits, and the sign of `y` is whether it is odd.
-/

namespace IC.Curve
variable {p : Nat} [Curve (Residue p)]

/-- The point with these 33 bytes: a 2 if `y` is even or a 3 if it is odd, and `x`. SEC 1 calls this the compressed form. -/
@[inline] def decompress? (bytes : ByteArray) : Option (Point (Residue p)) := do
  guard (bytes.size == 33 && (bytes[0]! == 2 || bytes[0]! == 3))
  Point.ofX? (← Residue.ofNat? (number bytes 1 33)) (bytes[0]! == 3)

/-- The coordinates of `m * P + n * Q`. -/
@[inline] def combine (m : Nat) (P : Point (Residue p)) (n : Nat) (Q : Point (Residue p)) : Option (Nat × Nat) := do
  let (x, y) ← (sumOfMultiples .infinity Point.double Point.add m P n Q).affine?
  return (x.toNat, y.toNat)

/-- Whether this is an ECDSA signature of a message with this hash. `n` is the number of points of the curve. -/
@[inline] def verifyEcdsa (generator : Point (Residue p)) (n : Nat) (publicKey hash signature : ByteArray) : Bool := Option.isSome do
  guard (hash.size == 32 && signature.size == 64)
  let P ← decompress? publicKey
  let r := number signature 0 32
  let s := number signature 32 64
  guard (0 < r && r < n && 0 < s && s < n)
  let i : Residue n := inverse ⟨s⟩
  let (x, _) ← combine (i * ⟨number hash 0 32⟩).toNat generator (i * ⟨r⟩).toNat P
  guard (x % n == r)

end IC.Curve

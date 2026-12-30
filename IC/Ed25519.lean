import IC.Curve.Field
import IC.Sha512

/-!
Signatures of Ed25519 (RFC 8032). A canister can make them with threshold keys (`IC.Management.signWithSchnorr` with `.ed25519`). Solana and many others
use them.

This module only checks signatures. `import IC` does not contain it.
-/

namespace IC.Ed25519
open Curve

/-- The prime number of the field. -/
def p : Nat := 2 ^ 255 - 19

/-- The number of multiples of the base point, which is prime too. The curve has 8 times as many points. -/
def n : Nat := 2 ^ 252 + 27742317777372353535851937790883648493

/-- The integers modulo `p`. -/
abbrev Fp := Residue p

/-- The curve is `-x² + y² = 1 + d * x² * y²`. -/
def d : Fp := -121665 * inverse 121666

/-- A point of the curve: it is at `(x / z, y / z)`, and `t = x * y / z`. -/
structure Point where
  (x y z t : Fp)
  deriving Inhabited

namespace Point

/-- The neutral element. -/
def zero : Point := ⟨0, 1, 1, 0⟩

instance : BEq Point := ⟨fun P Q => P.x * Q.z == Q.x * P.z && P.y * Q.z == Q.y * P.z⟩
instance : Neg Point := ⟨fun P => ⟨-P.x, P.y, P.z, -P.t⟩⟩

/-- The formulas of the RFC. They are right for all points, also for equal ones and for the neutral one. -/
def add (P Q : Point) : Point :=
  let a := (P.y - P.x) * (Q.y - Q.x)
  let b := (P.y + P.x) * (Q.y + Q.x)
  let c := 2 • P.t * d * Q.t
  let zz := 2 • P.z * Q.z
  let (e, f, g, h) := (b - a, zz - c, zz + c, b + a)
  ⟨e * f, g * h, f * g, e * h⟩

instance : Add Point := ⟨add⟩

/-- `P + P`. -/
def double (P : Point) : Point :=
  let xx := P.x * P.x
  let yy := P.y * P.y
  let g := yy - xx
  let (e, f, h) := (2 • P.x * P.y, g - 2 • (P.z * P.z), -(xx + yy))
  ⟨e * f, g * h, f * g, e * h⟩

/-- The point with these 32 bytes: `y` with the lowest byte first, and in the highest bit whether `x` is odd. By ZIP 215 it does not matter if `y` is `p` or
more, or if the highest bit is 1 although `x` is zero. -/
def decompress? (bytes : ByteArray) : Option Point := do
  guard (bytes.size == 32)
  let bits := numberLowFirst bytes 0 32
  let y : Fp := ⟨bits % 2 ^ 255⟩
  let x ← sqrt? ((y * y - 1) * inverse (d * y * y + 1))
  let x := if x.toNat % 2 == bits / 2 ^ 255 then x else -x
  return ⟨x, y, 1, x * y⟩

end Point

/-- The point that all keys are multiples of. Its `y` is 4 / 5. -/
def base : Point :=
  let x : Fp := 0x216936d3cd6e53fec0a4e231fdd6dc5c692cc7609525a7b2c9562d608f25d51a
  let y : Fp := 0x6666666666666666666666666666666666666666666666666666666666666658
  ⟨x, y, 1, x * y⟩

/-- Whether this is a signature of the message. The public key and the signature are what `IC.Management.schnorrPublicKey` and
`IC.Management.signWithSchnorr` give: 32 bytes and 64.

Somebody who makes keys and signatures in an unusual way can make some that only some programs accept, and even keys for which a signature fits every message.
The rules here are those of [ZIP 215](https://zips.z.cash/zip-0215), which the Internet Computer follows as well. -/
def verify (publicKey message signature : ByteArray) : Bool := Option.isSome do
  guard (signature.size == 64)
  let A ← Point.decompress? publicKey
  let R ← Point.decompress? (signature.extract 0 32)
  let s := numberLowFirst signature 32 64
  guard (s < n)
  let k := numberLowFirst (sha512 (signature.extract 0 32 ++ publicKey ++ message)) 0 64 % n
  -- `s * base = R + k * A`, but 8 times that: then points with a small order make no difference.
  let D := sumOfMultiples .zero Point.double Point.add s base k (-A) + -R
  guard (D.double.double.double == .zero)

end IC.Ed25519

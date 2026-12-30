import IC.Curve.Ecdsa

/-!
Signatures over the curve secp256r1, which is also called P-256. A canister can make them with threshold keys (`IC.Management.signWithEcdsa` with
`.secp256r1`). Passkeys and many certificates use this curve.

This module only checks signatures. `import IC` does not contain it.
-/

namespace IC.Secp256r1
open Curve

/-- The prime number of the field. -/
def p : Nat := 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1

/-- The number of points of the curve, which is prime too. -/
def n : Nat := 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551

/-- The integers modulo `p`. -/
abbrev Fp := Residue p

/-- `y² = x³ - 3 * x + b`. The sign of `y` is whether it is odd. -/
@[always_inline] instance : Curve Fp where
  a := some (-3)
  timesB x := 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b * x
  sign a := a.toNat % 2 == 1

def generator : Point Fp where
  x := 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296
  y := 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5
  z := 1

/-- Whether this is an ECDSA signature of a message with this hash. The hash has 32 bytes, for example `sha256 message`. The public key and the signature
are what `IC.Management.ecdsaPublicKey` and `IC.Management.signWithEcdsa` give: 33 bytes and 64. Those of passkeys come in other forms,
and have to be converted first: signatures in DER, and keys with both coordinates.

Calculate the hash yourself. Whoever may choose it can make a signature for it without the secret key.

Whoever has a signature `(r, s)` can make a second one of it, `(r, n - s)`. With this curve most programs accept both, and so does this function. -/
def verifyEcdsa (publicKey hash signature : ByteArray) : Bool := Curve.verifyEcdsa generator n publicKey hash signature

end IC.Secp256r1

import IC.Curve.Ecdsa
import IC.Sha256

/-!
Signatures over the curve secp256k1. A canister can make two kinds of them with threshold keys: ECDSA signatures (`IC.Management.signWithEcdsa` with
`.secp256k1`), which Bitcoin and Ethereum use, and the Schnorr signatures of BIP 340 (`IC.Management.signWithSchnorr` with `.bip340secp256k1`), which Bitcoin
uses too.

This module only checks signatures. `import IC` does not contain it.
-/

namespace IC.Secp256k1
open Curve

/-- The prime number of the field. -/
def p : Nat := 2 ^ 256 - 2 ^ 32 - 977

/-- The number of points of the curve, which is prime too. -/
def n : Nat := 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141

/-- The integers modulo `p`. -/
abbrev Fp := Residue p

/-- `y² = x³ + 7`. The sign of `y` is whether it is odd. -/
@[always_inline] instance : Curve Fp where
  timesB a := 7 • a
  sign a := a.toNat % 2 == 1

def generator : Point Fp where
  x := 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798
  y := 0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8
  z := 1

/-- Whether this is an ECDSA signature of a message with this hash. The hash has 32 bytes, for example `sha256 message`. The public key and the signature
are what `IC.Management.ecdsaPublicKey` and `IC.Management.signWithEcdsa` give: 33 bytes and 64.

Calculate the hash yourself. Whoever may choose it can make a signature for it without the secret key.

Whoever has a signature `(r, s)` can make a second one of it, `(r, n - s)`. Only the one with the smaller `s` is accepted here, as Bitcoin's nodes and
Ethereum do for transactions. Canisters get this one. Some programs give the other one. It is accepted with `n - s` in place of `s`. -/
def verifyEcdsa (publicKey hash signature : ByteArray) : Bool :=
  number signature 32 64 ≤ n / 2 && Curve.verifyEcdsa generator n publicKey hash signature

/-- Whether this is a Schnorr signature of the message, as BIP 340 defines it. The public key and the signature are what `IC.Management.schnorrPublicKey`
and `IC.Management.signWithSchnorr` give: 33 bytes and 64. The first byte of the key can be left out, as BIP 340 does: it makes no difference.

A signature with `aux` is for another key, which BIP 341 makes from this one. -/
def verifySchnorr (publicKey message signature : ByteArray) : Bool := Option.isSome do
  let key := if publicKey.size == 32 then ⟨#[2]⟩ ++ publicKey else publicKey
  let P : Point Fp ← decompress? key
  guard (signature.size == 64)
  let r := number signature 0 32
  let s := number signature 32 64
  guard (s < n)
  let tag := sha256 "BIP0340/challenge".toUTF8
  let e := number (sha256 (tag ++ tag ++ signature.extract 0 32 ++ key.extract 1 33 ++ message)) 0 32
  -- The key stands for the point with an even `y`. The other one is its negative, which is needed here.
  let (x, y) ← combine s generator e (if Curve.sign P.y then P else -P)
  guard (x == r && y % 2 == 0)

end IC.Secp256k1

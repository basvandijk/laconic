import IC.Bls12381.Hash
import IC.Bls12381.Pairing

/-!
BLS signatures on the curve BLS12-381, as the subnets of the Internet Computer make them: signatures are in `G1` and have 48 bytes, public keys are
in `G2` and have 96 bytes. This is the ciphersuite `BLS_SIG_BLS12381G1_XMD:SHA-256_SSWU_RO_NUL_` of the IETF's draft "BLS Signatures".

Only what is public goes through this code, so it does not matter that some numbers take it longer than others.
-/

namespace IC.Bls12381
open Curve

def domain : ByteArray := "BLS_SIG_BLS12381G1_XMD:SHA-256_SSWU_RO_NUL_".toUTF8

/-- A public key that has been checked, in the form in which it is used. -/
structure PublicKey where
  private mk ::
  private lines : Array Line

/-- Reads a public key of 96 bytes. There is none if they are not an element of `G2`, or if it is the neutral one. -/
def PublicKey.ofBytes? (bytes : ByteArray) : Option PublicKey := return ⟨(← G2.decompress? bytes).lines⟩

private def generatorLines : Array Line := G2.generator.lines

/-- Whether this is the signature of the message that belongs to the key. -/
def PublicKey.verify (key : PublicKey) (message signature : ByteArray) : Bool :=
  match G1.decompress? signature with
  | none => false
  -- `e(signature, generator) = e(hash, key)`
  | some signature => pairing [(-signature, generatorLines), (hashToG1 message domain, key.lines)] == 1

/-- Whether this is the signature of the message that belongs to the public key, which has 96 bytes. -/
def verify (publicKey message signature : ByteArray) : Bool :=
  match PublicKey.ofBytes? publicKey with
  | none => false
  | some key => key.verify message signature

end IC.Bls12381

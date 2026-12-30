/-!
SHA-512, as FIPS 180-4 defines it. The signatures of Ed25519 need it.

`IC.Sha256` is written for speed. This is written to be short.
-/

namespace IC
namespace Sha512

/-- The first 64 bits of the fractional parts of the cube roots of the first 80 primes. -/
def constants : Array UInt64 := #[
  0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc, 0x3956c25bf348b538,
  0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118, 0xd807aa98a3030242, 0x12835b0145706fbe,
  0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2, 0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235,
  0xc19bf174cf692694, 0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
  0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5, 0x983e5152ee66dfab,
  0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4, 0xc6e00bf33da88fc2, 0xd5a79147930aa725,
  0x06ca6351e003826f, 0x142929670a0e6e70, 0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed,
  0x53380d139d95b3df, 0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
  0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30, 0xd192e819d6ef5218,
  0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8, 0x19a4c116b8d2d0c8, 0x1e376c085141ab53,
  0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8, 0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373,
  0x682e6ff3d6b2b8a3, 0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
  0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b, 0xca273eceea26619c,
  0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178, 0x06f067aa72176fba, 0x0a637dc5a2c898a6,
  0x113f9804bef90dae, 0x1b710b35131c471b, 0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc,
  0x431d67c49c100d4c, 0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817]

/-- The state between two blocks: eight words. -/
structure State where
  (a b c d e f g h : UInt64)

/-- The first 64 bits of the fractional parts of the square roots of the first 8 primes. -/
def initial : State :=
  ⟨0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
   0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179⟩

/-- Rotates to the right. -/
@[inline] def rotate (x n : UInt64) : UInt64 := (x >>> n) ||| (x <<< (64 - n))

/-- Eight bytes as a word, the highest first. -/
def word (bytes : ByteArray) (i : Nat) : UInt64 := (8 : Nat).fold (fun k _ word => word <<< 8 ||| bytes[i + k]!.toUInt64) 0

/-- Hashes the block of 128 bytes from `start`. -/
def compress (bytes : ByteArray) (start : Nat) (s : State) : State := Id.run do
  let mut w := Array.ofFn fun i : Fin 16 => word bytes (start + 8 * i)
  let mut { a, b, c, d, e, f, g, h } := s
  for i in [0:80] do
    if i ≥ 16 then
      let (x, y) := (w[i - 15]!, w[i - 2]!)
      let (mix₀, mix₁) := (rotate x 1 ^^^ rotate x 8 ^^^ (x >>> 7), rotate y 19 ^^^ rotate y 61 ^^^ (y >>> 6))
      w := w.push (mix₁ + w[i - 7]! + mix₀ + w[i - 16]!)
    let t := h + (rotate e 14 ^^^ rotate e 18 ^^^ rotate e 41) + ((e &&& f) ^^^ (~~~e &&& g)) + constants[i]! + w[i]!
    let u := (rotate a 28 ^^^ rotate a 34 ^^^ rotate a 39) + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
    (h, g, f, e, d, c, b, a) := (g, f, e, d + t, c, b, a, t + u)
  return ⟨s.a + a, s.b + b, s.c + c, s.d + d, s.e + e, s.f + f, s.g + g, s.h + h⟩

/-- Appends the lowest `size` bytes of a number, the highest first. -/
def push (bytes : ByteArray) (size n : Nat) : ByteArray := size.fold (fun i _ bytes => bytes.push (n >>> (8 * (size - 1 - i))).toUInt8) bytes

end Sha512

open Sha512 in
/-- The SHA-512 hash: 64 bytes. -/
def sha512 (bytes : ByteArray) : ByteArray :=
  -- A bit 1, zeros, and the number of bits in 16 bytes, so that the whole consists of blocks.
  let padded := push (bytes.push 0x80 ++ ⟨.replicate ((239 - bytes.size % 128) % 128) 0⟩) 16 (8 * bytes.size)
  let s := (padded.size / 128).fold (fun i _ s => compress padded (128 * i) s) initial
  [s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h].foldl (fun bytes word => push bytes 8 word.toNat) .empty

end IC

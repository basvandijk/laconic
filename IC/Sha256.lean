/-!
SHA-256, as FIPS 180-4 defines it.
-/

namespace IC

/-- A SHA-256 hash: 32 bytes, as eight words. -/
structure Digest where
  (a b c d e f g h : UInt32)
  deriving DecidableEq, Hashable, Repr, Inhabited

namespace Sha256

/-- The first 32 bits of the fractional parts of the cube roots of the first 64 primes. -/
def constants : List UInt32 := [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- The first 32 bits of the fractional parts of the square roots of the first 8 primes. -/
def initial : Digest :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

/-- Rotates to the right. -/
@[inline] def rotate (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

@[inline] def sumA (x : UInt32) : UInt32 := rotate x 2 ^^^ rotate x 13 ^^^ rotate x 22
@[inline] def sumE (x : UInt32) : UInt32 := rotate x 6 ^^^ rotate x 11 ^^^ rotate x 25
@[inline] def mix₀ (x : UInt32) : UInt32 := rotate x 7 ^^^ rotate x 18 ^^^ (x >>> 3)
@[inline] def mix₁ (x : UInt32) : UInt32 := rotate x 17 ^^^ rotate x 19 ^^^ (x >>> 10)
@[inline] def choose (x y z : UInt32) : UInt32 := z ^^^ (x &&& (y ^^^ z))
@[inline] def majority (x y z : UInt32) : UInt32 := (x &&& y) ||| (z &&& (x ||| y))

/-- A block of 64 bytes, as sixteen words. -/
structure Block where
  (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32)

open Lean in
/-- The 64 rounds. In round `i` the two new words of the state are `a(i)` and `e(i)`, and the other six are
those of the rounds before it, so the state of the standard before round `i` is `a(i-1) … a(i-4), e(i-1) … e(i-4)`. -/
local macro "rounds% " s:ident b:ident : term => do
  let name (letter : String) (i : Int) : Ident := mkIdent (.mkSimple s!"{letter}{if i < 0 then "_" else ""}{i.natAbs}")
  let (w, a, e) := (name "w", name "a", name "e")
  let field (x : Ident) (f : String) : MacroM Term := do let f := mkIdent (.mkSimple f); `($(x).$f)
  let sum (f v : String) (i : Int) : MacroM Term := do `($(← field s f) + $(name v i))
  let mut result ← `((Digest.mk $(← sum "a" "a" 63) $(← sum "b" "a" 62) $(← sum "c" "a" 61) $(← sum "d" "a" 60)
    $(← sum "e" "e" 63) $(← sum "f" "e" 62) $(← sum "g" "e" 61) $(← sum "h" "e" 60)))
  for i in (List.range 64).reverse do
    let k := Syntax.mkNumLit (toString (constants[i]!).toNat)
    let i : Int := i
    result ← `(let t := $(e (i-4)) + sumE $(e (i-1)) + choose $(e (i-1)) $(e (i-2)) $(e (i-3)) + $k + $(w i)
      let $(e i) := $(a (i-4)) + t
      let $(a i) := t + sumA $(a (i-1)) + majority $(a (i-1)) $(a (i-2)) $(a (i-3))
      $result)
    if i ≥ 16 then
      result ← `(let $(w i) := mix₁ $(w (i-2)) + $(w (i-7)) + mix₀ $(w (i-15)) + $(w (i-16)); $result)
  for (i, f) in [((-1 : Int), "a"), (-2, "b"), (-3, "c"), (-4, "d")] do result ← `(let $(a i) := $(← field s f); $result)
  for (i, f) in [((-1 : Int), "e"), (-2, "f"), (-3, "g"), (-4, "h")] do result ← `(let $(e i) := $(← field s f); $result)
  for i in List.range 16 do result ← `(let $(w i) := $(← field b s!"w{i}"); $result)
  return result

/-- Hashes one more block. No proof has to look into it, and it is too large for that. -/
@[irreducible] def compress (s : Digest) (b : Block) : Digest := rounds% s b

/-- Four bytes as a word, the highest first. -/
@[inline] def word (bytes : ByteArray) (i : USize) (h : i.toNat + 4 ≤ bytes.size) : UInt32 :=
  have next (k : USize) (hk : k.toNat < 4) : (i + k).toNat < bytes.size := by
    rw [USize.toNat_add]; exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (by omega)
  (bytes.uget i (by omega)).toUInt32 <<< 24 ||| (bytes.uget (i+1) (next 1 (by simp))).toUInt32 <<< 16
    ||| (bytes.uget (i+2) (next 2 (by simp))).toUInt32 <<< 8 ||| (bytes.uget (i+3) (next 3 (by simp))).toUInt32

/-- The 64 bytes from `i`. -/
@[inline] def block (bytes : ByteArray) (i : USize) (h : i.toNat + 64 ≤ bytes.size) : Block :=
  have next (k : USize) (hk : k.toNat ≤ 60) : (i + k).toNat + 4 ≤ bytes.size := by
    rw [USize.toNat_add]; have := Nat.mod_le (i.toNat + k.toNat) (2 ^ System.Platform.numBits); omega
  ⟨word bytes i (by omega), word bytes (i+4) (next 4 (by simp)), word bytes (i+8) (next 8 (by simp)), word bytes (i+12) (next 12 (by simp)),
   word bytes (i+16) (next 16 (by simp)), word bytes (i+20) (next 20 (by simp)), word bytes (i+24) (next 24 (by simp)), word bytes (i+28) (next 28 (by simp)),
   word bytes (i+32) (next 32 (by simp)), word bytes (i+36) (next 36 (by simp)), word bytes (i+40) (next 40 (by simp)), word bytes (i+44) (next 44 (by simp)),
   word bytes (i+48) (next 48 (by simp)), word bytes (i+52) (next 52 (by simp)), word bytes (i+56) (next 56 (by simp)), word bytes (i+60) (next 60 (by simp))⟩

/-- Hashes the blocks from number `i` on. What is left at the end is less than a block. -/
def blocks (bytes : ByteArray) (i : Nat) (s : Digest) : Digest :=
  let start := (64 * i).toUSize
  if h : start.toNat + 64 ≤ bytes.size then if i < bytes.size then blocks bytes (i + 1) (compress s (block bytes start h)) else s else s
termination_by bytes.size - i

def zeros : ByteArray := ⟨.replicate 64 0⟩

/-- Appends a bit 1, zeros, and the number of bits of a message with `size` bytes (in 8 bytes), so that the whole
consists of blocks. -/
def pad (size : Nat) (rest : ByteArray) : ByteArray :=
  let bits := (8 * size).toUInt64
  let byte (bytes : ByteArray) (shift : UInt64) := bytes.push (bits >>> shift).toUInt8
  byte (byte (byte (byte (byte (byte (byte (byte (rest.push 0x80 ++ zeros.extract 0 ((119 - size % 64) % 64)) 56) 48) 40) 32) 24) 16) 8) 0

end Sha256

/-- The SHA-256 hash, as words. -/
def Digest.of (bytes : ByteArray) : Digest :=
  if bytes.size < 64 then Sha256.blocks (Sha256.pad bytes.size bytes) 0 Sha256.initial
  else Sha256.blocks (Sha256.pad bytes.size (bytes.extract (bytes.size / 64 * 64) bytes.size)) 0 (Sha256.blocks bytes 0 Sha256.initial)

namespace Digest

@[inline] def pushWord (bytes : ByteArray) (w : UInt32) : ByteArray :=
  (((bytes.push (w >>> 24).toUInt8).push (w >>> 16).toUInt8).push (w >>> 8).toUInt8).push w.toUInt8

/-- Appends the 32 bytes. -/
def pushTo (x : Digest) (bytes : ByteArray) : ByteArray :=
  pushWord (pushWord (pushWord (pushWord (pushWord (pushWord (pushWord (pushWord bytes x.a) x.b) x.c) x.d) x.e) x.f) x.g) x.h

def bytes (x : Digest) : ByteArray := x.pushTo (.emptyWithCapacity 32)

theorem pushWord_inj {bytes bytes' : ByteArray} {w w' : UInt32} : pushWord bytes w = pushWord bytes' w' ↔ bytes = bytes' ∧ w = w' := by
  have push {a b : ByteArray} {x y : UInt8} (h : a.push x = b.push y) : a = b ∧ x.toNat = y.toNat := by
    have h := congrArg ByteArray.data h
    simp only [ByteArray.data_push, Array.push_eq_push] at h
    exact ⟨ByteArray.ext h.2, congrArg _ h.1⟩
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => h ▸ h' ▸ rfl⟩
  have ⟨h, h₀⟩ := push h; have ⟨h, h₁⟩ := push h; have ⟨h, h₂⟩ := push h; have ⟨h, h₃⟩ := push h
  refine ⟨h, UInt32.toNat_inj.1 ?_⟩
  have := w.toNat_lt
  have := w'.toNat_lt
  simp [Nat.shiftRight_eq_div_pow] at h₀ h₁ h₂ h₃
  omega

/-- What is before a hash, and the hash, can be read from both together. -/
theorem pushTo_inj {x y : Digest} {bytes bytes' : ByteArray} : x.pushTo bytes = y.pushTo bytes' ↔ bytes = bytes' ∧ x = y := by
  cases x; cases y; simp [pushTo, pushWord_inj, and_assoc]

theorem bytes_inj {x y : Digest} : x.bytes = y.bytes ↔ x = y := by simp [bytes, pushTo_inj]

/-- The hash with these bytes, if they are 32. -/
def ofBytes? (bytes : ByteArray) : Option Digest :=
  if h : bytes.size = 32 then
    let word (i : USize) (hi : i.toNat ≤ 28) := Sha256.word bytes i (by omega)
    some ⟨word 0 (by simp), word 4 (by simp), word 8 (by simp), word 12 (by simp), word 16 (by simp), word 20 (by simp), word 24 (by simp), word 28 (by simp)⟩
  else none

end Digest

/-- The SHA-256 hash: 32 bytes. -/
def sha256 (bytes : ByteArray) : ByteArray := (Digest.of bytes).bytes

end IC

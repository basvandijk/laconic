import IC.Sha256

/-!
How SHA-256 reads the bytes of a message: words and blocks by the numbers of their bytes, without fixed-width indexes.
-/

namespace IC.Sha256

/-! ## Words -/

/-- The word at byte `i`. Beyond the end of the bytes there are zeros, but `block` never reads there. -/
def wordAt (bytes : List UInt8) (i : Nat) : UInt32 :=
  let byte (i : Nat) := (bytes[i]?.getD 0).toUInt32
  byte i <<< 24 ||| byte (i + 1) <<< 16 ||| byte (i + 2) <<< 8 ||| byte (i + 3)

/-- The 64 bytes from `i`. -/
def blockAt (bytes : List UInt8) (i : Nat) : Block :=
  ⟨wordAt bytes i, wordAt bytes (i+4), wordAt bytes (i+8), wordAt bytes (i+12), wordAt bytes (i+16), wordAt bytes (i+20), wordAt bytes (i+24), wordAt bytes (i+28),
   wordAt bytes (i+32), wordAt bytes (i+36), wordAt bytes (i+40), wordAt bytes (i+44), wordAt bytes (i+48), wordAt bytes (i+52), wordAt bytes (i+56), wordAt bytes (i+60)⟩

theorem lt_size {n : Nat} (h : n < 2 ^ 32) : n < 2 ^ System.Platform.numBits := by
  rcases System.Platform.numBits_eq with eq | eq <;> rw [eq] <;> omega

theorem toNat_add {i k : USize} (h : i.toNat + k.toNat < 2 ^ 32) : (i + k).toNat = i.toNat + k.toNat := by
  rw [USize.toNat_add, Nat.mod_eq_of_lt (lt_size h)]

theorem word_eq {bytes : ByteArray} {i : USize} {h} (lt : i.toNat + 4 < 2 ^ 32) : word bytes i h = wordAt bytes.data.toList i.toNat := by
  have byte (j : USize) (k : Nat) (hj : j.toNat < bytes.size) (eq : j.toNat = k) : bytes.uget j hj = bytes.data.toList[k]?.getD 0 := by
    subst eq
    have : j.toNat < bytes.data.size := hj
    rw [Array.getElem?_toList, Array.getElem?_eq_getElem this]; rfl
  have next (k : USize) (hk : k.toNat ≤ 3) := toNat_add (i := i) (k := k) (by omega)
  simp only [word, wordAt]
  rw [byte _ _ _ rfl, byte (i + 1) (i.toNat + 1) _ ((next 1 (by simp)).trans (by simp)),
    byte (i + 2) (i.toNat + 2) _ ((next 2 (by simp)).trans (by simp)), byte (i + 3) (i.toNat + 3) _ ((next 3 (by simp)).trans (by simp))]

theorem block_eq {bytes : ByteArray} {i : USize} {h} (lt : i.toNat + 64 < 2 ^ 32) : block bytes i h = blockAt bytes.data.toList i.toNat := by
  have next (k : USize) (h') (hk : k.toNat ≤ 60) : word bytes (i + k) h' = wordAt bytes.data.toList (i.toNat + k.toNat) := by
    have eq := toNat_add (i := i) (k := k) (by omega)
    rw [word_eq (by omega), eq]
  simp only [block, blockAt]
  rw [word_eq (by omega), next 4 _ (by simp), next 8 _ (by simp), next 12 _ (by simp), next 16 _ (by simp), next 20 _ (by simp),
    next 24 _ (by simp), next 28 _ (by simp), next 32 _ (by simp), next 36 _ (by simp), next 40 _ (by simp), next 44 _ (by simp),
    next 48 _ (by simp), next 52 _ (by simp), next 56 _ (by simp), next 60 _ (by simp)]
  simp

/-! ## Blocks -/

theorem toNat_toUSize {n : Nat} (h : n < 2 ^ 32) : n.toUSize.toNat = n := by
  simp [Nat.toUSize, Nat.mod_eq_of_lt (lt_size h)]

theorem blocks_next {bytes : ByteArray} {i : Nat} {s : Digest} (h : 64 * i + 64 ≤ bytes.size) (lt : 64 * i + 64 < 2 ^ 32) :
    blocks bytes i s = blocks bytes (i + 1) (compress s (blockAt bytes.data.toList (64 * i))) := by
  have eq := toNat_toUSize (n := 64 * i) (by omega)
  rw [blocks]
  simp only [eq]
  rw [dite_eq_left h, ite_eq_left (by omega), block_eq (by omega), eq]

theorem blocks_end {bytes : ByteArray} {i : Nat} {s : Digest} (h : bytes.size < 64 * i + 64) (lt : 64 * i + 64 < 2 ^ 32) :
    blocks bytes i s = s := by
  have eq := toNat_toUSize (n := 64 * i) (by omega)
  rw [blocks]
  simp only [eq]
  rw [dite_eq_right (by omega)]

/-! ## Bytes of words -/

theorem testBit_byte (x n : UInt32) (i : Nat) :
    (x >>> n).toUInt8.toUInt32.toNat.testBit i = (decide (i < 8) && x.toNat.testBit (n.toNat % 32 + i)) := by
  rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem testBit_left (x n : UInt32) (i : Nat) :
    (x <<< n).toNat.testBit i = (decide (i < 32) && decide (n.toNat % 32 ≤ i) && x.toNat.testBit (i - n.toNat % 32)) := by
  rw [UInt32.toNat_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Bool.and_assoc]

/-- The last byte of a word, and the first three of the next one. -/
theorem word_of_bytes (x y : UInt32) : x.toUInt8.toUInt32 <<< 24 ||| (y >>> 24).toUInt8.toUInt32 <<< 16 |||
    (y >>> 16).toUInt8.toUInt32 <<< 8 ||| (y >>> 8).toUInt8.toUInt32 = x <<< 24 ||| y >>> 8 := by
  have hx := testBit_byte x 0
  simp only [show x >>> 0 = x by simp] at hx
  apply UInt32.toNat_inj.1
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt32.toNat_or, Nat.testBit_or, testBit_left, testBit_byte, hx, UInt32.toNat_shiftRight, Nat.testBit_shiftRight]
  have high (h : 24 ≤ i) : y.toNat.testBit (8 + i) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))
  simp
  rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨ 32 ≤ i) with h | h | h | h | h
  · simp [show i < 32 by omega, show ¬ 24 ≤ i by omega, show ¬ 16 ≤ i by omega, show ¬ 8 ≤ i by omega, h]
  · simp [show i < 32 by omega, show ¬ 24 ≤ i by omega, show ¬ 16 ≤ i by omega, show i - 8 < 8 by omega, show ¬ i < 8 by omega, h.1,
      show 16 + (i - 8) = 8 + i by omega]
  · simp [show i < 32 by omega, show ¬ 24 ≤ i by omega, show i - 16 < 8 by omega, show ¬ i - 8 < 8 by omega, show ¬ i < 8 by omega, h.1,
      show 24 + (i - 16) = 8 + i by omega]
  · simp [h.1, h.2, show i - 24 < 8 by omega, show ¬ i - 16 < 8 by omega, show ¬ i - 8 < 8 by omega, show ¬ i < 8 by omega, high h.1]
  · simp [show ¬ i < 32 by omega, show ¬ i < 8 by omega, high (by omega)]

/-! ## The bytes of a hash and of the padding -/

theorem data_pushTo (d : Digest) (bytes : ByteArray) : (d.pushTo bytes).data.toList = bytes.data.toList ++ [
    (d.a >>> 24).toUInt8, (d.a >>> 16).toUInt8, (d.a >>> 8).toUInt8, d.a.toUInt8, (d.b >>> 24).toUInt8, (d.b >>> 16).toUInt8, (d.b >>> 8).toUInt8, d.b.toUInt8,
    (d.c >>> 24).toUInt8, (d.c >>> 16).toUInt8, (d.c >>> 8).toUInt8, d.c.toUInt8, (d.d >>> 24).toUInt8, (d.d >>> 16).toUInt8, (d.d >>> 8).toUInt8, d.d.toUInt8,
    (d.e >>> 24).toUInt8, (d.e >>> 16).toUInt8, (d.e >>> 8).toUInt8, d.e.toUInt8, (d.f >>> 24).toUInt8, (d.f >>> 16).toUInt8, (d.f >>> 8).toUInt8, d.f.toUInt8,
    (d.g >>> 24).toUInt8, (d.g >>> 16).toUInt8, (d.g >>> 8).toUInt8, d.g.toUInt8, (d.h >>> 24).toUInt8, (d.h >>> 16).toUInt8, (d.h >>> 8).toUInt8, d.h.toUInt8] := by
  simp [Digest.pushTo, Digest.pushWord, ByteArray.data_push]

/-- What comes after a message of `size` bytes: a bit 1, zeros, and the number of its bits. -/
def padding (size : Nat) : List UInt8 :=
  let bits := (8 * size).toUInt64
  (0x80 : UInt8) :: List.replicate ((119 - size % 64) % 64) (0 : UInt8) ++ [(bits >>> 56).toUInt8, (bits >>> 48).toUInt8, (bits >>> 40).toUInt8, (bits >>> 32).toUInt8,
    (bits >>> 24).toUInt8, (bits >>> 16).toUInt8, (bits >>> 8).toUInt8, (bits >>> 0).toUInt8]

theorem data_pad (size : Nat) (rest : ByteArray) : (pad size rest).data.toList = rest.data.toList ++ padding size := by
  have h : zeros.data.toList.take ((119 - size % 64) % 64) = .replicate ((119 - size % 64) % 64) 0 := by
    rw [show zeros.data.toList = .replicate 64 0 from rfl, List.take_replicate, Nat.min_eq_left (by omega)]
  simp [pad, padding, ByteArray.data_push, ByteArray.data_append, h]

end IC.Sha256

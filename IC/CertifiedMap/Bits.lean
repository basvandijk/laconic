import IC.CertifiedMap.Trie

/-!
What the bits of labels say about their equality and order.
-/

namespace IC.CertifiedMap.Trie

/-- Do two labels have the same bits before bit `n`? -/
def Agree (n : Nat) (x y : ByteArray) : Prop := ∀ i < n, bitAt x i = bitAt y i

namespace Agree
variable {n : Nat} {x y z : ByteArray}

theorem refl : Agree n x x := fun _ _ => rfl
theorem symm (h : Agree n x y) : Agree n y x := fun i hi => (h i hi).symm
theorem trans (h : Agree n x y) (h' : Agree n y z) : Agree n x z := fun i hi => (h i hi).trans (h' i hi)
theorem mono {m : Nat} (h : Agree n x y) (hm : m ≤ n) : Agree m x y := fun i hi => h i (Nat.lt_of_lt_of_le hi hm)

end Agree

/-! ## Bits and bytes -/

theorem bitAt_size (x : ByteArray) (p : Nat) : bitAt x (9 * p) = decide (p < x.size) := by
  have h₁ : 9 * p / 9 = p := by omega
  have h₂ : 9 * p % 9 = 0 := by omega
  simp only [bitAt, h₁, h₂]
  split <;> simp [*]

theorem bitAt_byte (x : ByteArray) (p k : Nat) (hk : k < 8) (h : p < x.size) :
    bitAt x (9 * p + (8 - k)) = x[p].toNat.testBit k := by
  have h₁ : (9 * p + (8 - k)) / 9 = p := by omega
  have h₂ : (9 * p + (8 - k)) % 9 = 8 - k := by omega
  have h₃ : 8 - (8 - k) = k := by omega
  have h₄ : (8 - k == 0) = false := by simp; omega
  simp only [bitAt, h₁, h₂, h₃, h₄, h, dite_true, Bool.false_or]
  generalize x[p] = b
  have : k.toUInt8.toNat = k := by simp; omega
  rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt8.toNat_inj]
  simp [Nat.testBit, this, Nat.mod_eq_of_lt hk, Nat.and_comm]

theorem highest_spec : ∀ b : Fin 256, b ≠ 0 →
    let h := highest (UInt8.ofFin b)
    1 ≤ h ∧ h ≤ 8 ∧ b.val.testBit (8 - h) ∧ ∀ i : Fin 9, 8 - h < i.val → b.val.testBit i = false := by
  decide +kernel

/-! ## Order -/

theorem compare_eq_lt {x y : ByteArray} {p : Nat} (before : ∀ q < p, ∃ h h', x[q]'h = y[q]'h') (hy : p < y.size)
    (at_p : ∀ h : p < x.size, x[p] < y[p]) : compare x y = .lt := by
  suffices ∀ n i, i + n = p → IC.compareBytes x y i = .lt from this p 0 (by omega)
  intro n
  induction n with
  | zero =>
    intro i hi
    obtain rfl : i = p := by omega
    unfold IC.compareBytes
    split
    · next h => rw [Std.compare_eq_lt.2 (at_p h)]; rfl
    · rfl
  | succ n ih =>
    intro i hi
    have ⟨h, h', eq⟩ := before i (by omega)
    unfold IC.compareBytes
    rw [dite_eq_left h, dite_eq_left h', eq, Std.ReflOrd.compare_self]
    exact ih (i + 1) (by omega)

theorem lt_of_testBit {a b k : Nat} (ha : a.testBit k = false) (hb : b.testBit k = true)
    (h : ∀ j, k < j → a.testBit j = b.testBit j) : a < b := by
  have rest : a / 2 ^ k / 2 = b / 2 ^ k / 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    exact Nat.eq_of_testBit_eq fun i => by rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]; exact h _ (by omega)
  simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, decide_eq_false_iff_not] at ha hb
  exact Nat.lt_of_div_lt_div (c := 2 ^ k) (by omega)

/-- If two labels agree before bit `n`, they have the same bytes before that. -/
theorem Agree.bytes {x y : ByteArray} {n : Nat} (h : Agree n x y) (hy : n / 9 ≤ y.size) :
    ∀ q < n / 9, ∃ h h', x[q]'h = y[q]'h' := by
  intro q hq
  have h' : q < y.size := by omega
  have hx : q < x.size := by simpa [bitAt_size, h'] using h (9 * q) (by omega)
  refine ⟨hx, h', UInt8.toNat_inj.1 (Nat.eq_of_testBit_eq fun k => ?_)⟩
  by_cases hk : k < 8
  · rw [← bitAt_byte x q k hk hx, ← bitAt_byte y q k hk h']; exact h _ (by omega)
  · have small (b : UInt8) : b.toNat.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [small, small]

/-- The label that has a 0 where another has a 1 for the first time comes first. -/
theorem Agree.compare_eq_lt {x y : ByteArray} {n : Nat} (h : Agree n x y) (hx : bitAt x n = false) (hy : bitAt y n = true) :
    compare x y = .lt := by
  have size : n / 9 < y.size := by
    unfold bitAt at hy; dsimp only at hy; split at hy
    · assumption
    · contradiction
  refine CertifiedMap.Trie.compare_eq_lt (h.bytes (by omega)) size fun size' => ?_
  obtain ⟨k, hk, hn⟩ : ∃ k < 8, n = 9 * (n / 9) + (8 - k) := by
    have : n % 9 ≠ 0 := by
      intro h0
      have hn : n = 9 * (n / 9) := by omega
      rw [hn, bitAt_size] at hx
      simp at hx; omega
    exact ⟨8 - n % 9, by omega, by omega⟩
  rw [hn, bitAt_byte _ _ _ hk size'] at hx
  rw [hn, bitAt_byte _ _ _ hk size] at hy
  refine UInt8.lt_iff_toNat_lt.2 (lt_of_testBit hx hy fun j hj => ?_)
  by_cases hj' : j < 8
  · rw [← bitAt_byte x _ j hj' size', ← bitAt_byte y _ j hj' size]; exact h _ (by omega)
  · have small (b : UInt8) : b.toNat.testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [small, small]

/-! ## The first difference -/

/-- Labels that have the same bytes before number `p` agree before the bits of that byte. -/
theorem agree_of_bytes {x y : ByteArray} {p : Nat} (h : ∀ q < p, ∃ h h', x[q]'h = y[q]'h') : Agree (9 * p) x y := by
  intro i hi
  have ⟨h, h', eq⟩ := h (i / 9) (by omega)
  simp only [bitAt, h, h', eq]

/-- Is this the first bit in which two labels differ, or are they equal? -/
def IsDifference (x y : ByteArray) : Option Nat → Prop
  | none => x = y
  | some d => Agree d x y ∧ bitAt x d ≠ bitAt y d

/-- The label with a 0 at the first difference comes first. -/
theorem IsDifference.compare_eq {x y : ByteArray} {d : Nat} (h : IsDifference x y (some d)) :
    compare y x = if bitAt x d then .lt else .gt := by
  have ⟨agree, ne⟩ := h
  split
  · next hx => exact agree.symm.compare_eq_lt (by simpa [hx] using ne.symm) hx
  · next hx => rw [Std.OrientedOrd.eq_swap, agree.compare_eq_lt (by simpa using hx) (by simpa [hx] using ne.symm)]; rfl

theorem isDifference (x y : ByteArray) (p : Nat) (h : ∀ q < p, ∃ h h', x[q]'h = y[q]'h') : IsDifference x y (difference x y p) := by
  have agree := agree_of_bytes h
  unfold difference
  split
  · next hx =>
    split
    · next hy =>
      split
      · next eq =>
        refine isDifference x y (p + 1) fun q hq => ?_
        by_cases hq' : q = p
        · subst hq'; exact ⟨hx, hy, eq⟩
        · exact h q (by omega)
      · next ne =>
        have ⟨h₁, h₂, h₃, h₄⟩ := highest_spec (x[p] ^^^ y[p]).toFin (by
          intro h0
          exact ne (UInt8.xor_eq_zero_iff.1 (UInt8.toFin_inj.1 h0)))
        rw [UInt8.ofFin_toFin] at h₁ h₂ h₃ h₄
        generalize highest (x[p] ^^^ y[p]) = j at *
        have bits (i : Nat) (hi : 1 ≤ i ∧ i ≤ 8) : (bitAt x (9 * p + i) ^^ bitAt y (9 * p + i)) = (x[p] ^^^ y[p]).toNat.testBit (8 - i) := by
          obtain ⟨k, hk, rfl⟩ : ∃ k < 8, i = 8 - k := ⟨8 - i, by omega, by omega⟩
          rw [bitAt_byte x p k hk hx, bitAt_byte y p k hk hy, UInt8.toNat_xor, Nat.testBit_xor]
          congr <;> omega
        refine ⟨fun i hi => ?_, ?_⟩
        · by_cases hi' : i < 9 * p + 1
          · by_cases hi'' : i < 9 * p
            · exact agree i hi''
            · obtain rfl : i = 9 * p := by omega
              simp [bitAt_size, hx, hy]
          · have := bits (i - 9 * p) (by omega)
            rw [show 9 * p + (i - 9 * p) = i by omega] at this
            have zero := h₄ ⟨8 - (i - 9 * p), by omega⟩ (by simp; omega)
            simp only [UInt8.toFin_val] at zero
            rw [zero] at this
            simpa using this
        · have := bits j ⟨h₁, h₂⟩
          simp only [UInt8.toFin_val] at h₃
          rw [h₃] at this
          simpa using this
    · next hy => exact ⟨agree, by simp [bitAt_size, hx, hy]⟩
  · next hx =>
    split
    · next hy => exact ⟨agree, by simp [bitAt_size, hx, hy]⟩
    · next hy =>
      have size : x.size = y.size := by
        have (n : Nat) (hn : n < p) : n < x.size ∧ n < y.size := have ⟨h, h', _⟩ := h n hn; ⟨h, h'⟩
        by_cases hp : p = 0
        · omega
        · have := this (p - 1) (by omega); omega
      exact ByteArray.ext_getElem size fun i hi hi' => (h i (by omega)).2.2
termination_by x.size - p

theorem difference_eq {x y : ByteArray} {d : Option Nat} (h : difference x y = d) : IsDifference x y d :=
  h ▸ isDifference x y 0 (by simp)

end IC.CertifiedMap.Trie

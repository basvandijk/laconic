/-
What the functions on cells in the heap do, and where a leaf is divided (IC/StableTree/Node.lean, IC/StableTree/Basic.lean).
None of them uses the memory.
-/
import Proofs.Node

namespace IC.StableTree

variable {S : Nat}

theorem entryCell_list {key value : ByteArray} {isOutside : Bool} :
    (entryCell key value isOutside).list = (⟨key.list, value.list, isOutside⟩ : Cell).bytes := by
  simp [entryCell, Cell.bytes]

theorem childCell_list {key : ByteArray} {child : Nat} : (childCell key child).list = (⟨key.list, wordBytes child, false⟩ : Cell).bytes := by
  simp [childCell, entryCell_list]

theorem child_wordBytes {key : Bytes} {child : Nat} (h : child < 2 ^ 64) : (⟨key, wordBytes child, false⟩ : Cell).child = child :=
  -- The value is read as if it had been written to a page of zeros.
  View.word_patch_wordBytes (v := fun _ => 0) (o := 0) h

private theorem getElem!_list {b : ByteArray} {i : Nat} (h : i < b.list.length) : b[i]! = b.list[i] :=
  getElem!_pos b i (by simpa using h)

/-- A cell begins with the size of its key. -/
private theorem shortOf_cell {cell : ByteArray} {c : Cell} (h : cell.list = c.bytes) (hf : c.Fits) : shortOf cell = c.key.length := by
  have := hf.key
  have hs := c.length_bytes
  simp only [Cell.size] at hs
  rw [shortOf, getElem!_list (by rw [h]; omega), getElem!_list (by rw [h]; omega)]
  simp [h, Cell.bytes, shortBytes]; omega

private theorem Cell.drop_bytes (c : Cell) : c.bytes.drop 4 = c.key ++ c.value := by simp [bytes, shortBytes]

theorem keyOf_list {cell : ByteArray} {c : Cell} (h : cell.list = c.bytes) (hf : c.Fits) : (keyOf cell).list = c.key := by
  simp [keyOf, shortOf_cell h hf, h, List.drop_take, c.drop_bytes]

theorem withKey_list {key cell : ByteArray} {c : Cell} (h : cell.list = c.bytes) (hf : c.Fits) :
    (withKey key cell).list = ({ c with key := key.list } : Cell).bytes := by
  have hv : (cell.extract (4 + shortOf cell) cell.size).list = c.value := by
    rw [list_extract, ← length_list, List.take_length, shortOf_cell h hf, h, ← List.drop_drop, c.drop_bytes, List.drop_left]
  simp [withKey, hv, h, Cell.bytes, shortBytes]

/-- One byte more than two keys share is enough to tell them apart. This is about their bytes from the one with the number `i` on. -/
private theorem common_ok {a b : ByteArray} (i : Nat) (h : a.list.drop i < b.list.drop i) :
    ∃ n, separator.common a b i = i + n ∧ a.list.drop i < (b.list.drop i).take (n + 1) := by
  have hb : i < b.list.length := by
    false_or_by_contra
    rw [List.drop_eq_nil_of_le (as := b.list) (by omega)] at h
    exact List.not_lt_nil _ h
  rw [List.drop_eq_getElem_cons hb] at h ⊢
  unfold separator.common
  split
  · next hc =>
    have ha : i < a.list.length := by simpa using hc.1
    have he : a.list[i] = b.list[i] := by rw [← getElem!_list ha, ← getElem!_list hb, hc.2.2]
    rw [List.drop_eq_getElem_cons ha, he] at h ⊢
    have ⟨n, hn, hlt⟩ := common_ok (i + 1) (List.cons_lt_cons_self.1 h)
    exact ⟨n + 1, by omega, by rw [List.take_succ_cons, List.cons_lt_cons_self]; exact hlt⟩
  · next hc =>
    refine ⟨0, rfl, ?_⟩
    rw [List.take_succ_cons, List.take_zero]
    by_cases ha : i < a.list.length
    · rw [List.drop_eq_getElem_cons ha, List.cons_lt_cons_iff] at h ⊢
      refine .inl (h.resolve_right fun h => hc ⟨by simpa using ha, by simpa using hb, ?_⟩)
      rw [getElem!_list ha, getElem!_list hb, h.1]
    · rw [List.drop_eq_nil_of_le (by omega)]
      exact List.nil_lt_cons ..
termination_by a.size - i

/-- The separator is above the first key, not above the second one, and not longer than this. -/
theorem separator_ok {a b : ByteArray} (h : a.list < b.list) :
    a.list < (separator a b).list ∧ (separator a b).list ≤ b.list ∧ (separator a b).size ≤ b.size := by
  have ⟨n, hn, hlt⟩ := common_ok 0 h
  have hs : (separator a b).list = b.list.take (n + 1) := by simp [separator, hn]
  refine ⟨hs ▸ hlt, hs ▸ (List.take_prefix ..).le, ?_⟩
  rw [← length_list, hs, ← length_list]
  exact List.length_take_le' ..

theorem Holds.size {cells : Array ByteArray} {cs : List Cell} (h : Holds cells cs) : cells.size = cs.length := by
  simpa using congrArg List.length h.bytes

theorem Holds.getElem {cells : Array ByteArray} {cs : List Cell} (h : Holds cells cs) {i : Nat} (hi : i < cs.length) : cells[i]!.list = cs[i].bytes := by
  have hi' : i < cells.size := h.size ▸ hi
  simpa [hi'] using List.getElem_of_eq h.bytes (i := i) (by simpa using hi')

/-- What one more cell takes, as `fillOf` and `middleOf` count it. -/
private theorem Holds.taken_succ {cells : Array ByteArray} {cs : List Cell} (h : Holds cells cs) {i : Nat} (hi : i < cs.length) :
    taken (cs.take (i + 1)) = taken (cs.take i) + cells[i]!.size + 2 := by
  rw [← length_list, h.getElem hi, Cell.length_bytes, ← List.take_append_getElem hi]
  simp only [taken, sizes_append, sizes_cons, sizes_nil, List.length_append, List.length_cons, List.length_nil]; omega

private theorem taken_split (cs : List Cell) (i : Nat) : taken cs = taken (cs.take i) + taken (cs.drop i) := by
  rw (occs := [1]) [← List.take_append_drop i cs]
  simp only [taken, sizes_append, List.length_append]; omega

theorem fillOf_eq {cells : Array ByteArray} {cs : List Cell} (h : Holds cells cs) {first last : Nat} (hl : last ≤ cs.length) :
    fillOf cells first last = taken ((cs.take last).drop first) := by
  have go (n i sum : Nat) (hn : i + n ≤ cs.length) : fillOf.go cells n i sum + taken (cs.take i) = sum + taken (cs.take (i + n)) := by
    induction n generalizing i sum with
    | zero => rfl
    | succ n ih =>
      have := ih (i + 1) (sum + cells[i]!.size + 2) (by omega)
      rw [h.taken_succ (by omega), show i + 1 + n = i + (n + 1) by omega] at this
      rw [fillOf.go]; omega
  by_cases hf : first ≤ last
  · have hg := go (last - first) first 0 (by omega)
    have hs := taken_split (cs.take last) first
    rw [Nat.add_sub_cancel' hf] at hg
    rw [List.take_take, Nat.min_eq_left hf] at hs
    rw [fillOf]; omega
  · rw [fillOf, Nat.sub_eq_zero_of_le (by omega), List.drop_eq_nil_of_le (by simp; omega)]; rfl

/-- Neither part gets more than half of all and half of the largest cell. -/
theorem middleOf_ok {cells : Array ByteArray} {cs : List Cell} {m : Nat} (h : Holds cells cs) (hne : cs ≠ []) (hm : ∀ c ∈ cs, c.size + 2 ≤ m) :
    ∃ i, middleOf cells (taken cs) = i ∧ i < cs.length ∧ 2 * taken (cs.take i) ≤ taken cs + m ∧ 2 * taken (cs.drop i) ≤ taken cs + m := by
  have go (n i : Nat) (hn : i + n = cs.length) (hpos : 0 < n) (hi : 2 * taken (cs.take i) ≤ taken cs + m) : ∃ j,
      middleOf.go cells (taken cs) n i (taken (cs.take i)) = j ∧ j < cs.length ∧ 2 * taken (cs.take j) ≤ taken cs + m ∧
        taken cs ≤ 2 * taken (cs.take j) + m := by
    induction n generalizing i with
    | zero => omega
    | succ n ih =>
      have hs := h.taken_succ (i := i) (by omega)
      have := hm cs[i] (List.getElem_mem _)
      have : cells[i]!.size = cs[i].size := by rw [← length_list, h.getElem (by omega), Cell.length_bytes]
      rw [middleOf.go, ← hs]
      split
      · exact ⟨i, rfl, by omega, hi, by omega⟩
      · -- With the last cell it would have been enough.
        have : n ≠ 0 := by rintro rfl; rw [List.take_of_length_le (i := i + 1) (by omega)] at *; omega
        exact ih (i + 1) (by omega) (by omega) (by omega)
  have ⟨j, hj, hlt, h₁, h₂⟩ := go cells.size 0 (by simp [h.size]) (h.size ▸ List.length_pos_iff.2 hne) (by simp [taken])
  have := taken_split cs j
  exact ⟨j, hj, hlt, h₁, by omega⟩

/-- A leaf can always be divided so that there is room for a cell that takes no more than half of a page. -/
theorem Division.isGood_of {cells : Array ByteArray} {cs : List Cell} {i new : Nat} {order : Order} (h : Holds cells cs) (hi : i ≤ cs.length) (hne : cs ≠ [])
    (hfull : taken cs ≤ S - 16) (hnew : 2 * new ≤ S - 16) :
    (Division.of cells i new (S - 16) (fillOf cells 0 i) (fillOf cells i cells.size) order).isGood cells i new (S - 16) = true := by
  unfold Division.of
  extract_lets wish
  split
  · assumption
  · have hs := taken_split cs i
    have hpos : 0 < taken cs := by have := List.length_pos_iff.2 hne; simp only [taken]; omega
    -- The new cell goes to the side that takes less. That is never the one with all cells, so none of the pages is left empty.
    have h₀ (e : i = 0) : taken (cs.take i) = 0 := by subst e; rfl
    have h₁ (e : i = cs.length) : taken (cs.drop i) = 0 := by subst e; simp [taken]
    simp only [isGood, h.size, fillOf_eq h hi, fillOf_eq h (Nat.le_refl _), List.take_length, List.drop_zero]
    split <;> rename_i hr <;> simp at hr ⊢ <;> omega

end IC.StableTree

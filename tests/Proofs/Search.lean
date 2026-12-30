/-
The search in a page finds the place of a key.
-/
import Proofs.Node

namespace IC.StableTree

variable {S : Nat} {s : Mem} {p : Page} {n : Nat}

/-- The cells `as` are those up to a key, and `bs` those behind it. The ones before the cell with the number `first` do not count. -/
structure Splits (cs : List Cell) (first : Nat) (key : Bytes) (place : Place) (as bs : List Cell) : Prop where
  eq : cs = as ++ bs
  index : place.index = as.length
  first_le : first ≤ as.length
  le : ∀ c ∈ as.drop first, c.key ≤ key
  lt : ∀ c ∈ bs, key < c.key
  found : place.isFound = true → ∃ as' c, as = as' ++ [c] ∧ first ≤ as'.length ∧ c.key = key
  notFound : place.isFound = false → ∀ c ∈ as.drop first, c.key < key

/-- The cells from the one with the number `first` on are in order. -/
def SortedFrom (cs : List Cell) (first : Nat) : Prop := (cs.drop first).Pairwise fun a b => a.key < b.key

/-- When the first part of a program has run, the rest is left. -/
private theorem run_first {α β : Type} {x : Model S α} {f : α → Model S β} {s' : Mem} {a : α} (h : x s = some (a, s')) : (x >>= f) s = f a s' := by
  show (x s).bind _ = _
  rw [h]; rfl

/-- A cell is where its slot says, and all of it is in the page. -/
private theorem NodeOk.cell_at_slot {v : View} {i : Nat} (hv : NodeOk S v) (hi : i < (cellsOf v).length) :
    16 + 2 * i + 2 ≤ S ∧ (cellsOf v)[i] = cellAt v (slotOf v i) ∧ slotOf v i + 4 + v.short (slotOf v i) + valueBytes (v.short (slotOf v i + 2)) ≤ S := by
  have := hv.layout.fits
  have he := hv.layout.isAt i hi
  have := (hv.layout.inside i hi).2
  rw [← he, size_cellAt] at this
  exact ⟨by omega, he.symm, by omega⟩

private theorem compareKey_cell {key : ByteArray} {i : Nat} (hp : At s p n) (hv : NodeOk S (s.page n)) (hi : i < (cellsOf (s.page n)).length) :
    (Memory.compareKey p (16 + 2 * i) key : Model S Ordering) s = some (compare (cellsOf (s.page n))[i].key key.list, s) := by
  have ⟨ho, he, hs⟩ := hv.cell_at_slot hi
  rw [compareKey_eq hp ho rfl (by omega), he]; rfl

/-- How the key of one cell compares with a key says this of the cells before it, or behind it, since they are in order. -/
private theorem SortedFrom.compared {cs : List Cell} {first i : Nat} {key : Bytes} (hs : SortedFrom cs first) (h : first ≤ i) (hi : i < cs.length) :
    match compare cs[i].key key with
    | .lt => ∀ c ∈ (cs.take (i + 1)).drop first, c.key < key
    | .eq => Splits cs first key ⟨i + 1, true⟩ (cs.take (i + 1)) (cs.drop (i + 1))
    | .gt => ∀ c ∈ cs.drop i, key < c.key := by
  have h₁ : cs.drop i = cs[i] :: cs.drop (i + 1) := List.drop_eq_getElem_cons hi
  have h₂ : (cs.take (i + 1)).drop first = (cs.take i).drop first ++ [cs[i]] := by
    rw [List.take_succ_eq_append_getElem hi, List.drop_append_of_le_length (by simp; omega)]
  have h₃ : cs.drop first = (cs.take i).drop first ++ cs[i] :: cs.drop (i + 1) := by
    rw [← h₁, ← List.drop_append_of_le_length (by simp; omega), List.take_append_drop]
  rw [SortedFrom, h₃, List.pairwise_append, List.pairwise_cons] at hs
  obtain ⟨-, ⟨hb, -⟩, ha⟩ := hs
  split <;> rename_i hc
  · rw [compare_bytes_lt] at hc
    grind
  · rw [Std.compare_eq_iff_eq] at hc
    refine ⟨by simp, by simp; omega, by simp; omega, ?_, hc ▸ hb, fun _ => ⟨cs.take i, cs[i], by simp, by simp; omega, hc⟩, nofun⟩
    grind
  · rw [Std.compare_eq_gt] at hc
    grind

/-- The place of a key that no cell has. -/
private theorem Splits.none {cs : List Cell} {first i : Nat} {key : Bytes} (h : first ≤ i) (hi : i ≤ cs.length)
    (ha : ∀ c ∈ (cs.take i).drop first, c.key < key) (hb : ∀ c ∈ cs.drop i, key < c.key) : Splits cs first key ⟨i, false⟩ (cs.take i) (cs.drop i) :=
  ⟨by simp, by simp; omega, by simp; omega, fun c hc => Std.le_of_lt (ha c hc), hb, nofun, fun _ => ha⟩

/-- Only some of the cells are searched, since the ones before them have smaller keys, and the ones behind them larger ones. -/
private theorem searchFrom_between {key : ByteArray} {first low high : Nat} (hp : At s p n) (hv : NodeOk S (s.page n))
    (hs : SortedFrom (cellsOf (s.page n)) first) (h : first ≤ low) (hl : low ≤ high) (hh : high ≤ (cellsOf (s.page n)).length)
    (ha : ∀ c ∈ ((cellsOf (s.page n)).take low).drop first, c.key < key.list) (hb : ∀ c ∈ (cellsOf (s.page n)).drop high, key.list < c.key) :
    ∃ place as bs, searchFrom (m := Model S) p key low high s = some (place, s) ∧ Splits (cellsOf (s.page n)) first key.list place as bs := by
  unfold searchFrom
  split
  · have hc := hs.compared (key := key.list) (i := (low + high) / 2) (by omega) (by omega)
    rw [run_first (compareKey_cell hp hv (by omega))]
    split at hc <;> rename_i e <;> simp only [e]
    · exact searchFrom_between hp hv hs (by omega) (by omega) hh hc hb
    · exact ⟨_, _, _, rfl, hc⟩
    · exact searchFrom_between hp hv hs h (by omega) (by omega) ha hc
  · obtain rfl : low = high := by omega
    exact ⟨_, _, _, rfl, .none h hh ha hb⟩
termination_by high - low

theorem searchFrom_ok {key : ByteArray} {first : Nat} (hp : At s p n) (hv : NodeOk S (s.page n)) (h : first ≤ countOf (s.page n))
    (hs : SortedFrom (cellsOf (s.page n)) first) :
    ∃ place as bs, searchFrom (m := Model S) p key first (countOf (s.page n)) s = some (place, s) ∧ Splits (cellsOf (s.page n)) first key.list place as bs :=
  searchFrom_between hp hv hs (Nat.le_refl _) h (by simp) (by simp) (by simp [← length_cellsOf])

/-- It does not matter whether the last cell comes first. -/
theorem search_ok {key : ByteArray} {first : Nat} {isLast : Bool} (hp : At s p n) (hS : 16 ≤ S) (hv : NodeOk S (s.page n)) (h : first ≤ countOf (s.page n))
    (hs : SortedFrom (cellsOf (s.page n)) first) :
    ∃ place as bs, search (m := Model S) p key first isLast s = some (place, s) ∧ Splits (cellsOf (s.page n)) first key.list place as bs := by
  rw [search, run_first (short_eq hp (by omega))]
  split
  · next hf =>
    have hf : first < countOf (s.page n) := by simp at hf; exact hf.2
    have hi : countOf (s.page n) - 1 < (cellsOf (s.page n)).length := by rw [length_cellsOf]; omega
    have hc := hs.compared (key := key.list) (by omega) hi
    rw [Nat.sub_add_cancel (by omega)] at hc
    rw [run_first (compareKey_cell hp hv hi)]
    split at hc <;> rename_i e <;> simp only [e]
    · exact ⟨_, _, _, rfl, .none h (by simp) hc (by simp [← length_cellsOf])⟩
    · exact ⟨_, _, _, rfl, hc⟩
    · exact searchFrom_between hp hv hs (Nat.le_refl _) (by omega) (by omega) (by simp) hc
  · exact searchFrom_ok hp hv h hs

theorem slot_eq {i : Nat} (hp : At s p n) (hv : NodeOk S (s.page n)) (hi : i < (cellsOf (s.page n)).length) :
    slot (m := Model S) p i s = some (slotOf (s.page n) i, s) :=
  short_eq hp (hv.cell_at_slot hi).1

theorem childAt_eq {i : Nat} (hp : At s p n) (hv : NodeOk S (s.page n)) (hi : i < (cellsOf (s.page n)).length)
    (h : (cellsOf (s.page n))[i].value.length = 8) : childAt (m := Model S) p i s = some ((cellsOf (s.page n))[i].child, s) := by
  have ⟨_, he, hs⟩ := hv.cell_at_slot hi
  have h₈ : valueBytes ((s.page n).short (slotOf (s.page n) i + 2)) = 8 := by simpa [he, cellAt] using h
  rw [childAt, run_first (slot_eq hp hv hi), run_first (short_eq hp (by omega)), word_eq hp (by omega), he, Cell.child, cellAt, View.word_of_extract (by omega)]
  rfl

theorem keyAt_eq {i : Nat} (hp : At s p n) (hv : NodeOk S (s.page n)) (hi : i < (cellsOf (s.page n)).length) :
    keyAt (m := Model S) p i s = some ((cellsOf (s.page n))[i].key.array, s) := by
  have ⟨_, he, hs⟩ := hv.cell_at_slot hi
  rw [keyAt, run_first (slot_eq hp hv hi), run_first (short_eq hp (by omega)), read_eq hp (by omega), he]
  rfl

/-- `childAt_eq` for a cell behind some others. -/
theorem childAt_behind {as bs : List Cell} {c : Cell} (hp : At s p n) (hv : NodeOk S (s.page n)) (hcs : cellsOf (s.page n) = as ++ c :: bs)
    (h : c.value.length = 8) : childAt (m := Model S) p as.length s = some (c.child, s) := by
  have := childAt_eq hp hv (i := as.length) (by simp [hcs]) (by simp [hcs, h])
  simpa [hcs] using this

/-- `keyAt_eq` for a cell behind some others. -/
theorem keyAt_behind {as bs : List Cell} {c : Cell} (hp : At s p n) (hv : NodeOk S (s.page n)) (hcs : cellsOf (s.page n) = as ++ c :: bs) :
    keyAt (m := Model S) p as.length s = some (c.key.array, s) := by
  have := keyAt_eq hp hv (i := as.length) (by simp [hcs])
  simpa [hcs] using this

end IC.StableTree

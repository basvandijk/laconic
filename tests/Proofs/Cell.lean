/-
What a page says: its cells, and that they lie apart.
-/
import Proofs.Bytes

namespace IC.StableTree

/-! ## Cells -/

/-- A cell of a page: an entry, or what says which page is below. -/
structure Cell where
  key : Bytes
  /-- The value; or the first and the last of its pages, and its size; or the number of the page below. -/
  value : Bytes
  /-- Is the value outside of the tree? -/
  isOutside : Bool

namespace Cell

/-- How many bytes a cell has. -/
def size (c : Cell) : Nat := 4 + c.key.length + c.value.length

/-- The bytes of a cell. -/
def bytes (c : Cell) : Bytes := shortBytes c.key.length ++ shortBytes (if c.isOutside then 65535 else c.value.length) ++ c.key ++ c.value

/-- The sizes fit into two bytes each. -/
structure Fits (c : Cell) : Prop where
  key : c.key.length < 65536
  value : if c.isOutside then c.value.length = 24 else c.value.length < 65535

@[simp] theorem length_bytes (c : Cell) : c.bytes.length = c.size := by simp [bytes, size]; omega

theorem size_pos (c : Cell) : 0 < c.size := by simp only [size]; omega

end Cell

/-- The cell at this offset. -/
def cellAt (v : View) (o : Nat) : Cell :=
  ⟨v.extract (o + 4) (v.short o), v.extract (o + 4 + v.short o) (valueBytes (v.short (o + 2))), v.short (o + 2) = 65535⟩

section
variable {v v' : View} {o o' : Nat} {bs : Bytes} {c : Cell}

theorem size_cellAt : (cellAt v o).size = 4 + v.short o + valueBytes (v.short (o + 2)) := by simp [cellAt, Cell.size]

theorem fits_cellAt : (cellAt v o).Fits where
  key := by simpa [cellAt] using View.short_lt
  value := by
    have := v.short_lt (o := o + 2)
    by_cases h : v.short (o + 2) = 65535
    · simp [cellAt, h, valueBytes]
    · simp [cellAt, h, valueBytes]; omega

theorem cellAt_congr (h : ∀ i, o ≤ i → i < o + (cellAt v o).size → v' i = v i) : cellAt v' o = cellAt v o := by
  have hs := size_cellAt (v := v) (o := o)
  have h₁ : v'.short o = v.short o := View.short_congr fun i _ _ => h i (by omega) (by omega)
  have h₂ : v'.short (o + 2) = v.short (o + 2) := View.short_congr fun i _ _ => h i (by omega) (by omega)
  simp only [cellAt, h₁, h₂, Cell.mk.injEq, and_true]
  exact ⟨View.extract_congr fun i _ _ => h i (by omega) (by omega), View.extract_congr fun i _ _ => h i (by omega) (by omega)⟩

/-- The bytes at this offset are the ones of the cell there. -/
theorem extract_cellAt : v.extract o (cellAt v o).size = (cellAt v o).bytes := by
  have h₂ : shortBytes (if (cellAt v o).isOutside then 65535 else (cellAt v o).value.length) = v.extract (o + 2) 2 := by
    rw [← View.shortBytes_short]
    by_cases h : v.short (o + 2) = 65535 <;> simp [cellAt, h, valueBytes]
  rw [Cell.bytes, h₂, size_cellAt, show 4 + v.short o + valueBytes (v.short (o + 2)) = 2 + 2 + v.short o + valueBytes (v.short (o + 2)) by omega]
  simp only [cellAt, View.length_extract, View.shortBytes_short, View.extract_add, Nat.add_assoc, List.append_assoc]
  rw [show 2 + (2 + v.short o) = 4 + v.short o by omega]

/-- Where the bytes of a cell are, there is the cell. -/
theorem cellAt_of_extract (hc : c.Fits) (h : v.extract o c.size = c.bytes) : cellAt v o = c := by
  have hs : c.size = 2 + 2 + c.key.length + c.value.length := by simp only [Cell.size]
  rw [hs, View.extract_add, View.extract_add, View.extract_add, Cell.bytes] at h
  have ⟨h, h₄⟩ := List.append_inj h (by simp)
  have ⟨h, h₃⟩ := List.append_inj h (by simp)
  have ⟨h₁, h₂⟩ := List.append_inj h (by simp)
  have k : v.short o = c.key.length := by
    rw [← View.short_patch_shortBytes (v := v) (o := o) hc.key, ← h₁]
    exact View.short_congr fun i _ _ => by rw [View.patch_inside (by omega) (by simp; omega)]; simp; congr 1; omega
  have hv := hc.value
  have w : v.short (o + 2) = if c.isOutside then 65535 else c.value.length := by
    rw [← View.short_patch_shortBytes (v := v) (o := o + 2) (n := if c.isOutside then 65535 else c.value.length) (by split <;> simp_all; omega), ← h₂]
    exact View.short_congr fun i _ _ => by rw [View.patch_inside (by omega) (by simp; omega)]; simp; congr 1; omega
  have hb : valueBytes (v.short (o + 2)) = c.value.length := by
    rw [w]; split at hv <;> simp_all [valueBytes]; omega
  obtain ⟨key, value, isOutside⟩ := c
  simp only [cellAt, hb, k, Cell.mk.injEq]
  refine ⟨by simpa using h₃, ?_, ?_⟩
  · rw [show o + 4 + key.length = o + (2 + 2 + key.length) by omega]; exact h₄
  · rw [w]; cases isOutside <;> simp_all; omega

end

/-! ## Pages -/

-- What the start of a page says. These are only other ways to write it, so that nobody has to unfold them.
@[inherit_doc View.short] notation:max "levelOf " v:max => View.short v 0
@[inherit_doc View.short] notation:max "countOf " v:max => View.short v 2
@[inherit_doc View.short] notation:max "usedOf " v:max => View.short v 4
@[inherit_doc View.short] notation:max "garbageOf " v:max => View.short v 6
@[inherit_doc View.short] notation:max "slotOf " v:max i:max => View.short v (16 + 2 * i)

/-- The cells of a page. -/
def cellsOf (v : View) : List Cell := (List.range (countOf v)).map fun i => cellAt v (slotOf v i)

/-- The slots of a page say where these cells are. They lie apart in the last `used` bytes. -/
structure Layout (S : Nat) (v : View) (used : Nat) (cs : List Cell) : Prop where
  fits : 16 + 2 * cs.length + used ≤ S
  isAt : ∀ i (h : i < cs.length), cellAt v (slotOf v i) = cs[i]
  inside : ∀ i (h : i < cs.length), S - used ≤ slotOf v i ∧ slotOf v i + cs[i].size ≤ S
  apart : ∀ i j (hi : i < cs.length) (hj : j < cs.length), i ≠ j → slotOf v i + cs[i].size ≤ slotOf v j ∨ slotOf v j + cs[j].size ≤ slotOf v i

/-- What all these cells take together, without their slots. -/
def sizes (cs : List Cell) : Nat := (cs.map Cell.size).sum

/-- A page whose start says what is in it. -/
structure NodeOk (S : Nat) (v : View) : Prop where
  layout : Layout S v (usedOf v) (cellsOf v)
  used : usedOf v = garbageOf v + sizes (cellsOf v)

@[simp] theorem sizes_nil : sizes [] = 0 := rfl
@[simp] theorem sizes_cons (c : Cell) (cs : List Cell) : sizes (c :: cs) = c.size + sizes cs := rfl
@[simp] theorem sizes_append (as bs : List Cell) : sizes (as ++ bs) = sizes as + sizes bs := by simp [sizes]
@[simp] theorem length_cellsOf (v : View) : (cellsOf v).length = countOf v := by simp [cellsOf]

/-- What a layout says is what the page says, if this has the right number of cells. -/
theorem Layout.cellsOf_eq {S : Nat} {v : View} {used : Nat} {cs : List Cell} (h : Layout S v used cs) (hn : countOf v = cs.length) : cellsOf v = cs := by
  apply List.ext_getElem
  · simp [hn]
  · intro i hi hi'
    simp only [cellsOf, List.getElem_map, List.getElem_range]
    exact h.isAt i hi'

end IC.StableTree

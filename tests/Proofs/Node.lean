/-
What the operations on a page (IC/StableTree/Node.lean) do to its cells.

Each statement says which cells the page has afterwards, and that these are all that has changed: the memory is
`s.set n v'`, so no other page is touched, and `v'.word 8`, which the first page of a tree has for its number of entries,
stays as it is.
-/
import Proofs.Defs

namespace IC.StableTree

variable {S : Nat} {s : Mem} {p : Page} {n : Nat}

theorem View.short_patch_inside {v : View} {o o' : Nat} {bs : Bytes} (h : o' ≤ o) (h' : o + 2 ≤ o' + bs.length) :
    (v.patch o' bs).short o = (View.of bs).short (o - o') := by
  simp only [View.short, View.of]
  rw [View.patch_inside h (by omega), View.patch_inside (by omega) (by omega), List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
  simp [show o + 1 - o' = o - o' + 1 by omega]

/-- Shows that two parts of a page lie apart, or that a number is small enough. -/
macro "apart" : tactic => `(tactic| ((try simp only [View.length_extract, length_shortBytes, length_wordBytes, Cell.length_bytes]); omega))

/-- Reads numbers of a page to which something was written, where that is not in their place, or is exactly them. -/
macro "read_patches" : tactic =>
  `(tactic| simp (disch := apart) only [View.short_patch_apart, View.short_patch_shortBytes, View.word_patch_apart, View.word_patch_wordBytes])

/-! ## Pages that have changed -/

private theorem Mem.set_self (s : Mem) (n : Nat) : s.set n (s.page n) = s := by
  simp only [Mem.set]; congr 1; funext q; split <;> simp_all

private theorem View.patch_apart {v : View} {o i : Nat} {bs : Bytes} (h : i < o ∨ o + bs.length ≤ i) : v.patch o bs i = v i :=
  h.elim View.patch_of_lt View.patch_of_ge

private theorem View.extract_patch_cell {v : View} {o : Nat} {c : Cell} : (v.patch o c.bytes).extract o c.size = c.bytes := by
  rw [← c.length_bytes, View.extract_patch]

/-- A byte that was copied from another place. -/
private theorem View.patch_extract {v v' : View} {o o' k i : Nat} (h : o' ≤ i) (h' : i < o' + k) : v'.patch o' (v.extract o k) i = v (o + (i - o')) := by
  rw [View.patch_inside h (by apart), View.getElem_extract]

/-- A number that was copied from another place. -/
private theorem View.short_patch_extract {v v' : View} {o o' k i : Nat} (h : o' ≤ i) (h' : i + 2 ≤ o' + k) :
    (v'.patch o' (v.extract o k)).short i = v.short (o + (i - o')) := by
  rw [View.short_patch_inside h (by apart), View.short_of_extract (by omega)]

/-- Reads numbers, single bytes, and the bytes of a cell in a page `v'`. `h` is `… = v'`, and says what was written to it. -/
local macro "read_page " h:ident : tactic =>
  `(tactic| simp (disch := apart) only [← $h, View.patch_apart, View.patch_extract, View.short_patch_apart, View.short_patch_extract,
    View.short_patch_shortBytes, View.word_patch_apart, View.extract_patch_apart, View.extract_patch_cell])

/-- A page has the cells that are laid out in it, if its start says how many they are and what they take. -/
private theorem Layout.node {v : View} {cs : List Cell} (h : Layout S v (usedOf v) cs) (hn : countOf v = cs.length)
    (hu : usedOf v = garbageOf v + sizes cs) : NodeOk S v ∧ cellsOf v = cs := by
  have e := h.cellsOf_eq hn
  exact ⟨⟨e.symm ▸ h, e.symm ▸ hu⟩, e⟩

/-- The cells `ms` in the middle are gone. The others are where they were, but the slots of those behind have moved. -/
private theorem Layout.remove {v v' : View} {used : Nat} {as ms bs : List Cell} (h : Layout S v used (as ++ (ms ++ bs)))
    (before : ∀ j < as.length, slotOf v' j = slotOf v j) (behind : ∀ j < bs.length, slotOf v' (as.length + j) = slotOf v (as.length + ms.length + j))
    (same : ∀ i, S - used ≤ i → i < S → v' i = v i) : Layout S v' used (as ++ bs) := by
  -- Each cell is one that was there.
  have which (j : Nat) (hj : j < (as ++ bs).length) : ∃ i, ∃ hi : i < (as ++ (ms ++ bs)).length,
      (j = i ∧ i < as.length ∨ j + ms.length = i ∧ as.length + ms.length ≤ i) ∧ slotOf v' j = slotOf v i ∧ (as ++ bs)[j] = (as ++ (ms ++ bs))[i] := by
    rcases Nat.lt_or_ge j as.length with h' | h'
    · exact ⟨j, by grind, by omega, before j h', by grind⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h'
      exact ⟨as.length + ms.length + k, by grind, by omega, behind k (by grind), by grind⟩
  refine ⟨by have := h.fits; simp at this ⊢; omega, fun j hj => ?_, fun j hj => ?_, fun j k hj hk hne => ?_⟩
  · obtain ⟨i, hi, _, e, e'⟩ := which j hj
    have := h.inside i hi
    rw [e, e']
    rw [← h.isAt i hi] at this ⊢
    exact cellAt_congr fun k _ _ => same k (by omega) (by omega)
  · obtain ⟨i, hi, _, e, e'⟩ := which j hj
    rw [e, e']; exact h.inside i hi
  · obtain ⟨i, hi, _, e, e'⟩ := which j hj
    obtain ⟨l, hl, _, f, f'⟩ := which k hk
    rw [e, e', f, f']; exact h.apart i l hi hl (by omega)

/-- There is a new cell in the middle, `c`, which begins at `o`, maybe instead of the cells `ms`. The others are where they were, but the slots of
those behind may have moved. -/
private theorem Layout.put {v v' : View} {used used' o : Nat} {as ms bs : List Cell} {c : Cell} (h : Layout S v used (as ++ (ms ++ bs)))
    (le : used ≤ used') (fits : 16 + 2 * (as.length + 1 + bs.length) + used' ≤ S) (inside : S - used' ≤ o ∧ o + c.size ≤ S)
    (before : ∀ j < as.length, slotOf v' j = slotOf v j) (here : slotOf v' as.length = o)
    (behind : ∀ j < bs.length, slotOf v' (as.length + 1 + j) = slotOf v (as.length + ms.length + j))
    (new : cellAt v' o = c) (same : ∀ i, S - used ≤ i → i < S → i < o ∨ o + c.size ≤ i → v' i = v i)
    (apart : ∀ i (hi : i < (as ++ (ms ++ bs)).length), i < as.length ∨ as.length + ms.length ≤ i →
      slotOf v i + (as ++ (ms ++ bs))[i].size ≤ o ∨ o + c.size ≤ slotOf v i) :
    Layout S v' used' (as ++ c :: bs) := by
  -- Each cell is the new one, or one that was there.
  have which (j : Nat) (hj : j < (as ++ c :: bs).length) : (j = as.length ∧ slotOf v' j = o ∧ (as ++ c :: bs)[j] = c) ∨
      ∃ i, ∃ hi : i < (as ++ (ms ++ bs)).length, (j = i ∧ i < as.length ∨ j + ms.length = i + 1 ∧ as.length + ms.length ≤ i) ∧
        slotOf v' j = slotOf v i ∧ (as ++ c :: bs)[j] = (as ++ (ms ++ bs))[i] := by
    rcases Nat.lt_trichotomy j as.length with h' | rfl | h'
    · exact .inr ⟨j, by grind, by omega, before j h', by grind⟩
    · exact .inl ⟨rfl, here, by simp⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h'
      exact .inr ⟨as.length + ms.length + k, by grind, by omega, behind k (by grind), by grind⟩
  refine ⟨by simp; omega, fun j hj => ?_, fun j hj => ?_, fun j k hj hk hne => ?_⟩
  · rcases which j hj with ⟨_, e, e'⟩ | ⟨i, hi, _, e, e'⟩ <;> rw [e, e']
    · exact new
    · have := h.inside i hi
      have := apart i hi (by omega)
      rw [← h.isAt i hi] at *
      exact cellAt_congr fun k _ _ => same k (by omega) (by omega) (by omega)
  · rcases which j hj with ⟨_, e, e'⟩ | ⟨i, hi, _, e, e'⟩ <;> rw [e, e']
    · exact inside
    · have := h.inside i hi; omega
  · rcases which j hj with ⟨_, e, e'⟩ | ⟨i, hi, _, e, e'⟩ <;> rcases which k hk with ⟨_, f, f'⟩ | ⟨l, hl, _, f, f'⟩ <;> rw [e, e', f, f']
    · omega
    · exact (apart l hl (by omega)).symm
    · exact apart i hi (by omega)
    · exact h.apart i l hi hl (by omega)

/-- Only the slots and the cells matter for the layout. -/
private theorem Layout.congr {v v' : View} {used : Nat} {cs : List Cell} (h : Layout S v used cs) (same : ∀ i, 16 ≤ i → i < S → v' i = v i) :
    Layout S v' used cs := by
  have := h.fits
  have h : Layout S v used (cs ++ ([] ++ [])) := by simpa using h
  simpa using h.remove (v' := v') (fun j _ => View.short_congr fun i _ _ => same i (by omega) (by omega)) nofun fun i _ => same i (by omega)

/-- Bytes 8 to 15 are no part of a node, and neither is what is behind the page. -/
private theorem NodeOk.congr {v v' : View} (hv : NodeOk S v) (same : ∀ i < S, i < 8 ∨ 16 ≤ i → v' i = v i) :
    NodeOk S v' ∧ cellsOf v' = cellsOf v ∧ levelOf v' = levelOf v := by
  have := hv.layout.fits
  have hshort (o : Nat) (h : o ≤ 6) : v'.short o = v.short o := View.short_congr fun i _ _ => same i (by omega) (by omega)
  have hl := hv.layout.congr (v' := v') fun i _ h => same i h (by omega)
  rw [← hshort 4 (by omega)] at hl
  have ⟨h, h'⟩ := hl.node (by rw [hshort 2 (by omega), length_cellsOf]) (by rw [hshort 4 (by omega), hshort 6 (by omega)]; exact hv.used)
  exact ⟨h, h', hshort 0 (by omega)⟩

/-! ## Changes in place -/

/-- A cell is added in the middle of a page that has room for it. -/
theorem insertCell_ok {cell : ByteArray} {c : Cell} {as bs : List Cell} (hp : At s p n) (hS : S ≤ 65536) (hv : NodeOk S (s.page n))
    (hcs : cellsOf (s.page n) = as ++ bs) (hc : cell.list = c.bytes) (hf : c.Fits)
    (room : 18 + 2 * countOf (s.page n) + usedOf (s.page n) + c.size ≤ S) :
    Post (insertCell (m := Model S) p as.length cell) s fun _ s' => ∃ v', s' = s.set n v' ∧ NodeOk S v' ∧ cellsOf v' = as ++ c :: bs ∧
      levelOf v' = levelOf (s.page n) ∧ garbageOf v' = garbageOf (s.page n) ∧ v'.word 8 = (s.page n).word 8 := by
  have hlen : countOf (s.page n) = as.length + bs.length := by rw [← length_cellsOf, hcs, List.length_append]
  have hsize : cell.size = c.size := by rw [← length_list, hc, c.length_bytes]
  have := hv.layout.fits
  have hpos := c.size_pos
  rw [length_cellsOf] at this
  unfold insertCell
  refine .step (short_eq hp (by omega)) ?_
  refine .step (short_eq hp (by omega)) ?_
  simp only [hsize, Memory.pageSize]
  refine .step (move_eq hp (by omega) (by omega)) ?_
  refine .step (setShort_eq (hp.set ..) (by omega) (by omega)) ?_
  refine .step (hsize ▸ write_all_eq (hp.set .. |>.set ..) (by omega)) ?_
  refine .step (setShort_eq (hp.set .. |>.set .. |>.set ..) (by omega) (by omega)) ?_
  refine .of_eq (setShort_eq (hp.set .. |>.set .. |>.set .. |>.set ..) (by omega) (by omega)) ?_
  simp only [Mem.set_set, Mem.set_page, hc]
  refine ⟨_, rfl, ?_⟩
  generalize s.page n = v at *
  generalize hv' : View.patch _ 4 _ = v'
  have hcount : countOf v' = countOf v + 1 := by read_page hv'
  have hused : usedOf v' = usedOf v + c.size := by read_page hv'
  have hgarbage : garbageOf v' = garbageOf v := by read_page hv'
  have hsum := hv.used
  have hl := hv.layout
  rw [hcs] at hsum hl
  have hl' : Layout S v' (usedOf v') (as ++ c :: bs) := hl.put (ms := []) (o := S - usedOf v - c.size)
    (le := by omega) (fits := by omega) (inside := by omega)
    (before := fun j h => by read_page hv')
    (here := by read_page hv')
    (behind := fun j h => by read_page hv'; congr 1; simp; omega)
    (new := cellAt_of_extract hf (by read_page hv'))
    (same := fun i h h' _ => by read_page hv')
    (apart := fun i hi _ => by have := hl.inside i hi; omega)
  have ⟨h, h'⟩ := hl'.node (by simp; omega) (by simp at hsum ⊢; omega)
  exact ⟨h, h', by read_page hv', hgarbage, by read_page hv'⟩

/-- What an operation answers, and the memory after it, as an equation. -/
private theorem eq_of_post {α : Type} {x : Model S α} {a : α} {s' : Mem} (h : Post x s fun b t => b = a ∧ t = s') : x s = some (a, s') := by
  obtain ⟨_, _, e, rfl, rfl⟩ := h; exact e

private theorem sizeAt_eq {o : Nat} (hp : At s p n) (ho : o + 4 ≤ S) : sizeAt (m := Model S) p o s = some ((cellAt (s.page n) o).size, s) :=
  eq_of_post <| .step (short_eq hp (by omega)) <| .step (short_eq hp (by omega)) <| .pure ⟨size_cellAt.symm, rfl⟩

/-- What `fill` counts is what the cells and their slots take. -/
theorem fill_eq (hp : At s p n) (hS : 16 ≤ S) (hv : NodeOk S (s.page n)) :
    fill (m := Model S) p s = some (taken (cellsOf (s.page n)), s) := by
  have := hv.used
  refine eq_of_post <| .step (short_eq hp (by omega)) <| .step (short_eq hp (by omega)) <| .step (short_eq hp (by omega)) <| .pure ⟨?_, rfl⟩
  simp only [taken, length_cellsOf]; omega

/-- What a page needs for its cells, if garbage does not count, is in it. -/
theorem NodeOk.taken_le {v : View} (hv : NodeOk S v) : taken (cellsOf v) ≤ S - 16 := by
  have := hv.layout.fits
  have := hv.used
  simp only [taken]; omega

/-- What is known of a page, and of a cell in the middle of it. -/
private theorem NodeOk.middle {v : View} {as bs : List Cell} {c : Cell} (hv : NodeOk S v) (hcs : cellsOf v = as ++ c :: bs) :
    Layout S v (usedOf v) (as ++ c :: bs) ∧ countOf v = as.length + 1 + bs.length ∧ 16 + 2 * countOf v + usedOf v ≤ S ∧
      usedOf v = garbageOf v + (sizes as + (c.size + sizes bs)) ∧ cellAt v (slotOf v as.length) = c ∧ S - usedOf v ≤ slotOf v as.length ∧
      slotOf v as.length + c.size ≤ S := by
  obtain ⟨h, hu⟩ := hv
  have hn := length_cellsOf v
  rw [hcs] at h hu hn
  have := h.fits
  have := h.inside as.length (by simp)
  have := h.isAt as.length (by simp)
  simp_all
  omega

/-- A cell is removed. -/
theorem removeCell_ok {c : Cell} {as bs : List Cell} (hp : At s p n) (hS : S ≤ 65536) (hv : NodeOk S (s.page n))
    (hcs : cellsOf (s.page n) = as ++ c :: bs) :
    Post (removeCell (m := Model S) p as.length) s fun _ s' => ∃ v', s' = s.set n v' ∧ NodeOk S v' ∧ cellsOf v' = as ++ bs ∧
      levelOf v' = levelOf (s.page n) ∧ v'.word 8 = (s.page n).word 8 := by
  obtain ⟨hl, hlen, hfits, hsum, hat, hin⟩ := hv.middle hcs
  have hsize : 4 ≤ c.size := by simp only [Cell.size]; omega
  unfold removeCell slot
  refine .step (short_eq hp (by omega)) ?_
  refine .step (short_eq hp (by omega)) ?_
  refine .step (short_eq hp (by omega)) ?_
  refine .step (sizeAt_eq hp (by omega)) ?_
  rw [hat]
  refine .step (move_eq hp (by omega) (by omega)) ?_
  refine .step (setShort_eq (hp.set ..) (by omega) (by omega)) ?_
  refine .step (setShort_eq (hp.set .. |>.set ..) (by omega) (by omega)) ?_
  simp only [Mem.set_set, Mem.set_page]
  refine .pure ⟨_, rfl, ?_⟩
  generalize s.page n = v at *
  generalize hv' : View.patch _ 6 _ = v'
  have hcount : countOf v' = countOf v - 1 := by read_page hv'
  have hused : usedOf v' = usedOf v := by read_page hv'
  have hgarbage : garbageOf v' = garbageOf v + c.size := by read_page hv'
  have hl' : Layout S v' (usedOf v') (as ++ bs) := hused ▸ hl.remove (ms := [c])
    (before := fun j h => by read_page hv')
    (behind := fun j h => by read_page hv'; congr 1; simp; omega)
    (same := fun i h h' => by read_page hv')
  have ⟨h, h'⟩ := hl'.node (by simp; omega) (by simp; omega)
  exact ⟨h, h', by read_page hv', by read_page hv'⟩

/-- A cell is written over another one that is not smaller. What is left of the old one is garbage. -/
private theorem NodeOk.overwrite {v v' : View} {c c' : Cell} {as bs : List Cell} (hv : NodeOk S v) (hcs : cellsOf v = as ++ c :: bs) (hf : c'.Fits)
    (hle : c'.size ≤ c.size) (hgarbage : garbageOf v' = garbageOf v + (c.size - c'.size))
    (same : ∀ i, i < 6 ∨ 8 ≤ i → v' i = v.patch (slotOf v as.length) c'.bytes i) :
    NodeOk S v' ∧ cellsOf v' = as ++ c' :: bs ∧ levelOf v' = levelOf v ∧ v'.word 8 = v.word 8 := by
  obtain ⟨hl, hlen, hfits, hsum, _, hin⟩ := hv.middle hcs
  have old (i : Nat) (h : i < 6 ∨ 8 ≤ i) (h' : i < slotOf v as.length ∨ slotOf v as.length + c'.size ≤ i) : v' i = v i :=
    (same i h).trans (View.patch_apart (by apart))
  have hshort (o : Nat) (h : o ≤ 4 ∨ 8 ≤ o ∧ o + 2 ≤ 16 + 2 * countOf v) : v'.short o = v.short o :=
    View.short_congr fun i _ _ => old i (by omega) (by omega)
  have hcount := hshort 2 (by omega)
  have hused := hshort 4 (by omega)
  have hl' : Layout S v' (usedOf v') (as ++ c' :: bs) := hl.put (ms := [c]) (o := slotOf v as.length)
    (le := by omega) (fits := by omega) (inside := by omega)
    (before := fun j h => hshort _ (by omega))
    (here := hshort _ (by omega))
    (behind := fun j h => hshort _ (by omega))
    (new := cellAt_of_extract hf ((View.extract_congr fun i _ _ => same i (by omega)).trans View.extract_patch_cell))
    (same := fun i _ _ h => old i (by omega) h)
    (apart := fun i hi h => by
      have := hl.apart i as.length hi (by simp) (by simp at h; omega)
      simp at this ⊢; omega)
  have ⟨h, h'⟩ := hl'.node (by simp; omega) (by simp; omega)
  exact ⟨h, h', hshort 0 (by omega), View.word_congr fun i _ _ => old i (by omega) (by omega)⟩

/-- A cell is replaced in its place, if there is room for it. There is if it is not larger. -/
theorem replaceCell_ok {cell : ByteArray} {c c' : Cell} {as bs : List Cell} (hp : At s p n) (hS : S ≤ 65536) (hv : NodeOk S (s.page n))
    (hcs : cellsOf (s.page n) = as ++ c :: bs) (hc : cell.list = c'.bytes) (hf : c'.Fits) :
    Post (replaceCell (m := Model S) p as.length cell) s fun isDone s' =>
      if isDone then ∃ v', s' = s.set n v' ∧ NodeOk S v' ∧ cellsOf v' = as ++ c' :: bs ∧ levelOf v' = levelOf (s.page n) ∧ v'.word 8 = (s.page n).word 8
      else s' = s ∧ c.size < c'.size := by
  obtain ⟨hl, hlen, hfits, hsum, hat, hin⟩ := hv.middle hcs
  have hsize : cell.size = c'.size := by rw [← length_list, hc, c'.length_bytes]
  have hpos : 4 ≤ c.size := by simp only [Cell.size]; omega
  have hpos' := c'.size_pos
  unfold replaceCell slot
  refine .step (short_eq hp (by omega)) ?_
  refine .step (sizeAt_eq hp (by omega)) ?_
  simp only [hat, hsize, Memory.pageSize]
  split
  · refine .step (hsize ▸ write_all_eq hp (by omega)) (.pure ?_)
    rw [hc]
    exact ⟨_, rfl, hv.overwrite hcs hf (by omega) (by read_patches; omega) fun _ _ => rfl⟩
  refine .step (short_eq hp (by omega)) ?_
  split
  · refine .step (hsize ▸ write_all_eq hp (by omega)) ?_
    refine .step (setShort_eq (hp.set ..) (by omega) (by omega)) (.pure ?_)
    simp only [Mem.set_set, Mem.set_page, hc]
    exact ⟨_, rfl, hv.overwrite hcs hf (by omega) (by read_patches) fun _ _ => View.patch_apart (by apart)⟩
  refine .step (short_eq hp (by omega)) ?_
  refine .step (short_eq hp (by omega)) ?_
  split
  · refine .step (hsize ▸ write_all_eq hp (by omega)) ?_
    refine .step (setShort_eq (hp.set ..) (by omega) (by omega)) ?_
    refine .step (setShort_eq (hp.set .. |>.set ..) (by omega) (by omega)) ?_
    refine .step (setShort_eq (hp.set .. |>.set .. |>.set ..) (by omega) (by omega)) (.pure ?_)
    simp only [Mem.set_set, Mem.set_page, hc]
    refine ⟨_, rfl, ?_⟩
    generalize s.page n = v at *
    generalize hv' : View.patch _ 6 _ = v'
    have hcount : countOf v' = countOf v := by read_page hv'
    have hused : usedOf v' = usedOf v + c'.size := by read_page hv'
    have hgarbage : garbageOf v' = garbageOf v + c.size := by read_page hv'
    have hl' : Layout S v' (usedOf v') (as ++ c' :: bs) := hl.put (ms := [c]) (o := S - usedOf v - c'.size)
      (le := by omega) (fits := by omega) (inside := by omega)
      (before := fun j h => by read_page hv')
      (here := by read_page hv')
      (behind := fun j h => by read_page hv'; rfl)
      (new := cellAt_of_extract hf (by read_page hv'))
      (same := fun i h h' _ => by read_page hv')
      (apart := fun i hi _ => by have := hl.inside i hi; omega)
    have ⟨h, h'⟩ := hl'.node (by simp; omega) (by simp; omega)
    exact ⟨h, h', by read_page hv', by read_page hv'⟩
  · exact .pure ⟨rfl, by omega⟩

/-! ## Changes of whole pages -/

private theorem Layout.nil {v : View} (hS : 16 ≤ S) : Layout S v 0 [] := ⟨by simpa, nofun, nofun, nofun⟩

/-- The start of a page is written for the cells that are laid out in it. -/
private theorem header_ok {level : Nat} {cs : List Cell} (hp : At s p n) (h : Layout S (s.page n) (sizes cs) cs) (hl : level < 65536) (hn : cs.length < 65536)
    (hu : sizes cs < 65536) :
    Post (do Memory.setShort p 0 level; Memory.setShort p 2 cs.length; Memory.setShort p 4 (sizes cs); Memory.setShort p 6 0 : Model S Unit) s fun _ s' =>
      ∃ v', s' = s.set n v' ∧ NodeOk S v' ∧ cellsOf v' = cs ∧ levelOf v' = level ∧ v'.word 8 = (s.page n).word 8 ∧ garbageOf v' = 0 := by
  have := h.fits
  refine .step (setShort_eq hp (by omega) hl) ?_
  refine .step (setShort_eq (hp.set ..) (by omega) hn) ?_
  refine .step (setShort_eq (hp.set .. |>.set ..) (by omega) hu) ?_
  refine .of_eq (setShort_eq (hp.set .. |>.set .. |>.set ..) (by omega) (by omega)) ?_
  simp only [Mem.set_set, Mem.set_page]
  refine ⟨_, rfl, ?_⟩
  generalize hv' : View.patch _ 6 _ = v'
  have hused : usedOf v' = sizes cs := by read_page hv'
  have hgarbage : garbageOf v' = 0 := by read_page hv'
  have ⟨h, h'⟩ := Layout.node (hused ▸ h.congr fun i _ _ => by read_page hv') (by read_page hv') (by omega)
  exact ⟨h, h', by read_page hv', by read_page hv', hgarbage⟩

/-- A page becomes empty. -/
theorem makeNode_ok {level : Nat} (hp : At s p n) (hS : 16 ≤ S) (hl : level < 65536) :
    Post (makeNode (m := Model S) p level) s fun _ s' => ∃ v', s' = s.set n v' ∧ NodeOk S v' ∧ cellsOf v' = [] ∧ levelOf v' = level ∧
      v'.word 8 = (s.page n).word 8 :=
  (header_ok (cs := []) hp (.nil hS) hl (by simp) (by simp)).mono fun _ _ ⟨v', h, h₁, h₂, h₃, h₄, _⟩ => ⟨v', h, h₁, h₂, h₃, h₄⟩

/-- These arrays are the cells. -/
structure Holds (cells : Array ByteArray) (cs : List Cell) : Prop where
  bytes : cells.toList.map ByteArray.list = cs.map Cell.bytes
  fits : ∀ c ∈ cs, c.Fits

/-- The cells from the one with the number `i` on are read, behind those that have been. -/
private theorem loadFrom_ok (hp : At s p n) (hv : NodeOk S (s.page n)) : ∀ (k i : Nat) (cells : Array ByteArray), i + k = countOf (s.page n) →
    cells.toList.map ByteArray.list = ((cellsOf (s.page n)).take i).map Cell.bytes →
    Post (loadFrom (m := Model S) p k i cells) s fun cells' s' => s' = s ∧ cells'.toList.map ByteArray.list = (cellsOf (s.page n)).map Cell.bytes
  | 0, i, cells, hi, h => .pure ⟨rfl, by rw [h, List.take_of_length_le (by simp; omega)]⟩
  | k + 1, i, cells, hi, h => by
    have hi' : i < (cellsOf (s.page n)).length := by simp; omega
    have := hv.layout.fits
    have hin := hv.layout.inside i hi'
    have hat := hv.layout.isAt i hi'
    rw [← hat] at hin
    have hsize : 4 ≤ (cellAt (s.page n) (slotOf (s.page n) i)).size := by simp only [Cell.size]; omega
    unfold loadFrom slot
    refine .step (short_eq hp (by omega)) ?_
    refine .step (sizeAt_eq hp (by omega)) ?_
    refine .step (read_eq hp (by omega)) ?_
    refine loadFrom_ok hp hv k (i + 1) _ (by omega) ?_
    rw [extract_cellAt, hat, List.take_add_one, List.getElem?_eq_getElem hi']
    simp only [Array.toList_push, List.map_append, h, List.map_cons, List.map_nil, list_array, Option.toList_some]

/-- All cells of a page are read. -/
theorem load_ok (hp : At s p n) (hS : S ≤ 65536) (hv : NodeOk S (s.page n)) :
    Post (load (m := Model S) p) s fun cells s' => s' = s ∧ Holds cells (cellsOf (s.page n)) := by
  have := hv.layout.fits
  unfold load
  refine .step (short_eq hp (by omega)) ?_
  refine (loadFrom_ok hp hv _ 0 _ (by omega) (by simp)).mono fun cells s' ⟨h, h'⟩ => ⟨h, h', ?_⟩
  simp only [cellsOf, List.mem_map]
  rintro _ ⟨_, _, rfl⟩
  exact fits_cellAt

/-- Cells are written behind those that are there. This says nothing of the start of the page, where nothing changes. -/
theorem append_ok {cells : Array ByteArray} {cs ds : List Cell} {k i used : Nat} (hp : At s p n) (hS : S ≤ 65536) (hl : Layout S (s.page n) used cs)
    (hd : ((cells.toList.drop i).take k).map ByteArray.list = ds.map Cell.bytes) (hk : ds.length = k) (hf : ∀ c ∈ ds, c.Fits)
    (room : 16 + 2 * (cs.length + ds.length) + used + sizes ds ≤ S) :
    Post (append (m := Model S) p cells k i cs.length used) s fun used' s' => ∃ v', s' = s.set n v' ∧ used' = used + sizes ds ∧
      Layout S v' used' (cs ++ ds) ∧ ∀ j < 16, v' j = s.page n j := by
  subst hk
  induction ds generalizing s cs i used with
  | nil => exact .pure ⟨s.page n, (s.set_self n).symm, by simp, by simpa using hl, fun _ _ => rfl⟩
  | cons d ds ih =>
    have ⟨hi, hd'⟩ : cells[i]!.list = d.bytes ∧ ((cells.toList.drop (i + 1)).take ds.length).map ByteArray.list = ds.map Cell.bytes := by
      rcases Nat.lt_or_ge i cells.toList.length with h | h
      · rw [List.drop_eq_getElem_cons h] at hd
        simpa [getElem!_pos cells i h] using hd
      · simp [List.drop_eq_nil_of_le h] at hd
    have hsize : cells[i]!.size = d.size := by rw [← length_list, hi, d.length_bytes]
    have hpos := d.size_pos
    simp only [List.length_cons, sizes_cons] at room ⊢
    unfold append
    simp only [hsize, Memory.pageSize]
    refine .step (setShort_eq hp (by omega) (by omega)) ?_
    refine .step (hsize ▸ write_all_eq (hp.set ..) (by omega)) ?_
    simp only [Mem.set_page, Mem.set_set, hi]
    generalize hv' : View.patch (View.patch _ _ _) _ _ = v'
    have hl : Layout S (s.page n) used (cs ++ ([] ++ [])) := by simpa using hl
    have hl' : Layout S v' (used + d.size) (cs ++ [d]) := hl.put (o := S - used - d.size)
      (le := by omega) (fits := by simp; omega) (inside := by omega)
      (before := fun j h => by read_page hv')
      (here := by read_page hv')
      (behind := nofun)
      (new := cellAt_of_extract (hf d (by simp)) (by read_page hv'))
      (same := fun i h h' _ => by read_page hv')
      (apart := fun i hi _ => by have := hl.inside i hi; omega)
    have := ih (hp.set n v') (by simpa using hl') (fun c hc => hf c (by simp [hc])) (by simp; omega) hd'
    rw [List.length_append] at this
    refine this.mono fun used' s' ⟨v'', h, h', hl'', h''⟩ => ⟨v'', by simpa using h, by omega, by simpa using hl'', fun j hj => (h'' j hj).trans ?_⟩
    rw [Mem.set_page]; read_page hv'

/-- `store_ok`, and that the page has no garbage. -/
private theorem store_compact {cells : Array ByteArray} {cs : List Cell} {level first last : Nat} (hp : At s p n) (hS : S ≤ 65536) (hS' : 16 ≤ S)
    (hc : Holds cells cs) (h : first ≤ last) (h' : last ≤ cells.size) (hl : level < 65536) (room : taken ((cs.take last).drop first) ≤ S - 16) :
    Post (store (m := Model S) p level cells first last) s fun _ s' => ∃ v', s' = s.set n v' ∧ NodeOk S v' ∧ cellsOf v' = (cs.take last).drop first ∧
      levelOf v' = level ∧ v'.word 8 = (s.page n).word 8 ∧ garbageOf v' = 0 := by
  have hlen : cells.size = cs.length := by simpa using congrArg List.length hc.bytes
  have hd : ((cells.toList.drop first).take (last - first)).map ByteArray.list = ((cs.take last).drop first).map Cell.bytes := by
    rw [List.take_drop, Nat.add_sub_cancel' h, List.map_drop, List.map_take, hc.bytes, List.map_drop, List.map_take]
  have hds : last - first = ((cs.take last).drop first).length := by simp; omega
  have hf : ∀ c ∈ (cs.take last).drop first, c.Fits := fun c h => hc.fits c (List.mem_of_mem_take (List.mem_of_mem_drop h))
  unfold store
  rw [hds] at hd ⊢
  generalize (cs.take last).drop first = ds at *
  simp only [taken] at room
  refine .seq (append_ok (cs := []) hp hS (.nil hS') hd rfl hf (by simp; omega)) ?_
  rintro _ _ ⟨v, rfl, rfl, hl', hv⟩
  rw [Nat.zero_add] at hl' ⊢
  refine (header_ok (hp.set n v) (by simpa using hl') hl (by omega) (by omega)).mono fun _ _ ⟨v', h, h₁, h₂, h₃, h₄, h₅⟩ => ?_
  exact ⟨v', by simpa using h, h₁, h₂, h₃, by rw [h₄, Mem.set_page]; exact View.word_congr fun i _ _ => hv i (by omega), h₅⟩

/-- A page gets some cells of an array, and no others. -/
theorem store_ok {cells : Array ByteArray} {cs : List Cell} {level first last : Nat} (hp : At s p n) (hS : S ≤ 65536) (hS' : 16 ≤ S)
    (hc : Holds cells cs) (h : first ≤ last) (h' : last ≤ cells.size) (hl : level < 65536) (room : taken ((cs.take last).drop first) ≤ S - 16) :
    Post (store (m := Model S) p level cells first last) s fun _ s' => ∃ v', s' = s.set n v' ∧ NodeOk S v' ∧ cellsOf v' = (cs.take last).drop first ∧
      levelOf v' = level ∧ v'.word 8 = (s.page n).word 8 :=
  (store_compact hp hS hS' hc h h' hl room).mono fun _ _ ⟨v', h, h₁, h₂, h₃, h₄, _⟩ => ⟨v', h, h₁, h₂, h₃, h₄⟩

/-- The free room of a page is brought together, if that is necessary. -/
theorem makeWay_ok {room : Nat} (hp : At s p n) (hS : S ≤ 65536) (hS' : 16 ≤ S) (hv : NodeOk S (s.page n)) (hr : taken (cellsOf (s.page n)) + room ≤ S - 16) :
    Post (makeWay (m := Model S) p room) s fun _ s' => ∃ v', s' = s.set n v' ∧ NodeOk S v' ∧ cellsOf v' = cellsOf (s.page n) ∧
      levelOf v' = levelOf (s.page n) ∧ v'.word 8 = (s.page n).word 8 ∧ 16 + 2 * countOf v' + usedOf v' + room ≤ S := by
  unfold makeWay
  refine .step (short_eq hp (by omega)) ?_
  refine .step (short_eq hp (by omega)) ?_
  simp only [Memory.pageSize]
  split
  · refine .seq (load_ok hp hS hv) fun cells s' ⟨h, hc⟩ => ?_
    rw [h]
    refine .step (short_eq hp (by omega)) ?_
    have hlen : cells.size = (cellsOf (s.page n)).length := by simpa using congrArg List.length hc.bytes
    have hall : ((cellsOf (s.page n)).take cells.size).drop 0 = cellsOf (s.page n) := by rw [hlen, List.take_length, List.drop_zero]
    refine (store_compact hp hS hS' hc (Nat.zero_le _) (Nat.le_refl _) View.short_lt (by rw [hall]; omega)).mono ?_
    rintro _ _ ⟨v', h, h₁, h₂, h₃, h₄, h₅⟩
    have := h₁.used
    rw [hall] at h₂
    rw [h₂, h₅] at this
    simp only [taken] at hr
    exact ⟨v', h, h₁, h₂, h₃, h₄, by rw [← length_cellsOf, h₂]; omega⟩
  · exact .pure ⟨s.page n, (s.set_self n).symm, hv, rfl, rfl, rfl, by omega⟩

/-- A cell is added to a page that has room for it somewhere. -/
theorem addCell_ok {cell : ByteArray} {c : Cell} {as bs : List Cell} (hp : At s p n) (hS : S ≤ 65536) (hS' : 16 ≤ S) (hv : NodeOk S (s.page n))
    (hcs : cellsOf (s.page n) = as ++ bs) (hc : cell.list = c.bytes) (hf : c.Fits) (room : taken (as ++ bs) + c.size + 2 ≤ S - 16) :
    Post (addCell (m := Model S) p as.length cell) s fun _ s' => ∃ v', s' = s.set n v' ∧ NodeOk S v' ∧ cellsOf v' = as ++ c :: bs ∧
      levelOf v' = levelOf (s.page n) ∧ v'.word 8 = (s.page n).word 8 := by
  have hsize : cell.size = c.size := by rw [← length_list, hc, c.length_bytes]
  unfold addCell
  refine .seq (makeWay_ok hp hS hS' hv (by rw [hcs]; omega)) ?_
  rintro _ _ ⟨v, rfl, hv', hcs', hl, hw, room'⟩
  rw [← s.set_page (n := n) (v := v)] at hv' hcs' room'
  refine (insertCell_ok (hp.set n v) hS hv' (hcs'.trans hcs) hc hf (by omega)).mono ?_
  rintro _ _ ⟨v', h, h₁, h₂, h₃, _, h₄⟩
  rw [Mem.set_page] at h₃ h₄
  exact ⟨v', by simpa using h, h₁, h₂, h₃.trans hl, h₄.trans hw⟩

/-- A page gets the cells of another one. -/
theorem copyNode_ok {q : Page} {m : Nat} (hp : At s p n) (hq : At s q m) (hS : 16 ≤ S) (hv : NodeOk S (s.page n)) :
    Post (copyNode (m := Model S) p q) s fun _ s' => ∃ v', s' = s.set m v' ∧ NodeOk S v' ∧ cellsOf v' = cellsOf (s.page n) ∧
      levelOf v' = levelOf (s.page n) ∧ v'.word 8 = (s.page m).word 8 := by
  unfold copyNode
  simp only [Memory.pageSize]
  refine .step (read_eq hp (by omega)) ?_
  refine .step (read_eq hp (by omega)) ?_
  refine .step (write_eq hq (by omega) (by simp [← length_list])) ?_
  refine .of_eq (write_eq (hq.set ..) (by omega) (by simp [← length_list])) ?_
  simp only [Mem.set_set, Mem.set_page, list_array, List.drop_zero]
  rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)]
  refine ⟨_, rfl, ?_⟩
  generalize hv' : View.patch _ 16 _ = v'
  have ⟨h₁, h₂, h₃⟩ := hv.congr (v' := v') fun i _ h => by rcases h with h | h <;> (read_page hv'; congr 1; omega)
  exact ⟨h₁, h₂, h₃, by read_page hv'⟩

/-- Bytes 8 to 15 are no part of a node. -/
theorem NodeOk.setWord {v : View} {k : Nat} (hv : NodeOk S v) :
    NodeOk S (v.patch 8 (wordBytes k)) ∧ cellsOf (v.patch 8 (wordBytes k)) = cellsOf v ∧ levelOf (v.patch 8 (wordBytes k)) = levelOf v :=
  hv.congr fun _ _ _ => View.patch_apart (by apart)

end IC.StableTree

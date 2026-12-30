/-
The store of pages (IC/StableTree/Store.lean): its accounts stay right, and no operation touches a page in use.

The proofs treat page 0 apart from all others. What `Accounts` says of these is `Lists`: which pages are free, which belong to dropped trees, and
which are in use. An operation moves pages from one of these lists to another, and then gives page 0 the numbers for that.
-/
import Proofs.Context
import Proofs.Node
import Proofs.Search

namespace IC.StableTree

variable {S : Nat} {s s' : Mem} {used rest : List Nat}

/-! ## Lists of pages -/

private theorem flatMap_same {α β : Type} {as : List α} {f g : α → List β} (h : ∀ a ∈ as, f a = g a) : as.flatMap f = as.flatMap g := by
  simp only [List.flatMap, List.map_congr_left h]

private theorem Linked.of_same {o page : Nat} {qs : List Nat} (h : Linked s o page qs) (hq : ∀ q ∈ qs, s'.page q = s.page q) : Linked s' o page qs := by
  induction qs generalizing page with
  | nil => exact h
  | cons q qs ih =>
    refine ⟨h.1, h.2.1, ?_⟩
    rw [hq q List.mem_cons_self]
    exact ih h.2.2 fun r hr => hq r (List.mem_cons_of_mem _ hr)

private theorem length_of_chain {n page : Nat} : (chain s n page).length = n := by
  induction n generalizing page <;> simp_all [chain]

/-- A chain and what is behind it are one list if the last page of the chain says so. -/
private theorem linked_chain {n first last : Nat} {behind : List Nat} (hl : (chain s n first).getLast? = some last) (hn : (0 :: chain s n first).Nodup)
    (hs : ∀ q ∈ chain s n first, q ≠ last → s'.page q = s.page q) (hb : Linked s' 0 ((s'.page last).word 0) behind) :
    Linked s' 0 first (chain s n first ++ behind) := by
  induction n generalizing first with
  | zero => cases hl
  | succ n ih =>
    simp only [chain, List.nodup_cons, List.mem_cons, not_or, List.getLast?_cons, Option.some.injEq] at hl hn hs ⊢
    refine ⟨rfl, Ne.symm hn.1.1, ?_⟩
    cases h : (chain s n ((s.page first).word 0)).getLast? with
    | none => rw [h] at hl; subst hl; rwa [List.getLast?_eq_none_iff.1 h]
    | some q =>
      obtain rfl : q = last := by rw [h] at hl; exact hl
      rw [hs first (.inl rfl) (by rintro rfl; exact hn.2.1 (List.mem_of_getLast? h))]
      exact ih h (by simp [hn]) fun q hq => hs q (.inr hq)

/-! ## All pages but page 0 -/

/-- What `Accounts` says if page 0 has these numbers: the first page that has never been used, the first free one, how many are free, and the first
page of the first dropped tree. -/
private def Lists (S : Nat) (s : Mem) (next free count tree : Nat) (used : List Nat) : Prop :=
  ∃ frees trees : List Nat, Linked s 0 free frees ∧ frees.length = count ∧ Linked s 8 tree trees ∧ (∀ q ∈ trees, DroppedOk S s (levelOf (s.page q)) q) ∧
    (0 :: (frees ++ trees.flatMap (treePages S s) ++ used)).Perm (List.range next)

section
variable {next free count tree q level : Nat}

/-- Shows that two lists have the same pages, since they have each page equally often. `h` says this of the lists from which they are made. -/
local macro "by_count " h:term : tactic => `(tactic| (
  rw [List.perm_iff_count]
  intro a
  have := List.Perm.count_eq $h a
  simp only [List.count_cons, List.count_append, List.flatMap_cons, List.count_nil, treePages] at this ⊢
  omega))

private theorem Lists.perm {used' : List Nat} (h : Lists S s next free count tree used) (hp : used.Perm used') : Lists S s next free count tree used' :=
  have ⟨frees, trees, hf, hc, ht, hd, hp'⟩ := h
  ⟨frees, trees, hf, hc, ht, hd, ((hp.symm.append_left _).cons 0).trans hp'⟩

private theorem Lists.nodup (h : Lists S s next free count tree used) : (0 :: used).Nodup := by
  have ⟨_, _, _, _, _, _, hp⟩ := h
  have := hp.nodup_iff.2 List.nodup_range
  grind

private theorem Lists.lt (h : Lists S s next free count tree used) (hq : q ∈ 0 :: used) : q < next := by
  have ⟨_, _, _, _, _, _, hp⟩ := h
  exact List.mem_range.1 (hp.mem_iff.1 (by grind))

/-- Page 0 and the pages in use can be changed. -/
private theorem Lists.change (h : Lists S s next free count tree used) (hp : ∀ q, q ≠ 0 → q ∉ used → s'.page q = s.page q) :
    Lists S s' next free count tree used := by
  have ⟨frees, trees, hf, hc, ht, hd, hp'⟩ := h
  have hnd := hp'.nodup_iff.2 List.nodup_range
  simp only [List.nodup_cons, List.nodup_append, List.mem_append, not_or] at hnd
  have hall (q) (hq : q ∈ trees) : ∀ r ∈ treePages S s q, s'.page r = s.page r := fun r hr => hp r (by grind) (by grind)
  have hone (q) (hq : q ∈ trees) : s'.page q = s.page q := hall q hq q mem_pagesOf
  refine ⟨frees, trees, hf.of_same fun q hq => hp q (by grind) (by grind), hc, ht.of_same hone, fun q hq => ?_, ?_⟩
  · rw [hone q hq]; exact (hd q hq).congr (hall q hq)
  · rwa [flatMap_same fun q hq => by simp only [treePages, hone q hq]; exact pagesOf_congr (hall q hq)]

/-- The first free page is taken. -/
private theorem Lists.take (h : Lists S s next q count tree used) (hq : q ≠ 0) :
    0 < count ∧ q < next ∧ Lists S s next ((s.page q).word 0) (count - 1) tree (q :: used) := by
  have ⟨frees, trees, hf, hc, ht, hd, hp⟩ := h
  cases frees with
  | nil => exact absurd hf hq
  | cons r frees =>
    obtain ⟨rfl, _, hf⟩ := hf
    simp only [List.length_cons] at hc
    exact ⟨by omega, List.mem_range.1 (hp.mem_iff.1 (by simp)), frees, trees, hf, by omega, ht, hd, by by_count hp⟩

/-- No page is free, so one is taken that has never been used. -/
private theorem Lists.takeNext (h : Lists S s next 0 count tree used) : count = 0 ∧ Lists S s (next + 1) 0 count tree (next :: used) := by
  have ⟨frees, trees, hf, hc, ht, hd, hp⟩ := h
  cases frees with
  | nil => exact ⟨hc.symm, [], trees, rfl, hc, ht, hd, by rw [List.range_succ]; by_count hp⟩
  | cons r frees => exact absurd hf.1.symm hf.2.1

/-- Pages in use become free. -/
private theorem Lists.give {pages : List Nat} (h : Lists S s next free count tree (pages ++ used))
    (hp : ∀ frees, Linked s 0 free frees → Linked s 0 q (pages ++ frees)) : Lists S s next q (count + pages.length) tree used := by
  have ⟨frees, trees, hf, hc, ht, hd, hp'⟩ := h
  exact ⟨pages ++ frees, trees, hp frees hf, by rw [List.length_append]; omega, ht, hd, by by_count hp'⟩

/-- A tree in use is dropped. Its first page says which one is behind it. -/
private theorem Lists.drop (h : Lists S s next free count tree (pagesOf S s level q ++ used)) (hd : DroppedOk S s level q) (hq : (s.page q).word 8 = tree) :
    Lists S s next free count q used := by
  have h0 : q ≠ 0 := by have := h.nodup; have : q ∈ pagesOf S s level q := mem_pagesOf; grind
  obtain rfl : levelOf (s.page q) = level := by cases level <;> exact hd.2.1
  have ⟨frees, trees, hf, hc, ht, hd', hp⟩ := h
  exact ⟨frees, q :: trees, hf, hc, ⟨rfl, h0, hq ▸ ht⟩, List.forall_mem_cons.2 ⟨hd, hd'⟩, by by_count hp⟩

/-- The other way round: the first dropped tree is as if in use. -/
private theorem Lists.undrop (h : Lists S s next free count q used) (hq : q ≠ 0) (hl : levelOf (s.page q) = level) :
    DroppedOk S s level q ∧ Lists S s next free count ((s.page q).word 8) (pagesOf S s level q ++ used) := by
  have ⟨frees, trees, hf, hc, ht, hd, hp⟩ := h
  cases trees with
  | nil => exact absurd ht hq
  | cons r trees =>
    obtain ⟨rfl, _, ht⟩ := ht
    subst hl
    have ⟨hd, hd'⟩ := List.forall_mem_cons.1 hd
    exact ⟨hd, frees, trees, hf, hc, ht, hd', by by_count hp⟩

/-- Page 0 gets the numbers for the lists. -/
private theorem Lists.accounts {v : View} (h : Lists S s next free count tree used) (hs : s.size ≤ 2 ^ 32) (hn : next ≤ s.size)
    (hv : v.word 0 = storeMark (Model S) ∧ v.word 8 = next ∧ v.word 16 = free ∧ v.word 24 = count ∧ v.word 32 = tree) :
    Accounts S (s.set 0 v) used ∧ freePages (s.set 0 v) = count + (s.size - next) := by
  obtain ⟨hm, rfl, rfl, rfl, rfl⟩ := hv
  have := h.change (s' := s.set 0 v) fun q hq _ => Mem.set_page_of_ne hq
  exact ⟨⟨hs, by rwa [Mem.set_page], by rwa [Mem.set_page], by rwa [Mem.set_page]⟩, by simp only [freePages, Mem.set_page, Mem.set_size]⟩

private theorem Accounts.toLists (h : Accounts S s used) :
    Lists S s ((s.page 0).word 8) ((s.page 0).word 16) ((s.page 0).word 24) ((s.page 0).word 32) used := h.lists

end

/-! ## Accounts -/

theorem Accounts.perm {used' : List Nat} (h : Accounts S s used) (hp : used.Perm used') : Accounts S s used' :=
  ⟨h.size_le, h.mark, h.next_le, h.toLists.perm hp⟩

theorem Accounts.nodup (h : Accounts S s used) : used.Nodup := (List.nodup_cons.1 h.toLists.nodup).2

/-- A page in use is one that there is, and not page 0. -/
theorem Accounts.lt (h : Accounts S s used) {q : Nat} (hq : q ∈ used) : q ≠ 0 ∧ q < s.size :=
  ⟨fun e => (List.nodup_cons.1 h.toLists.nodup).1 (e ▸ hq), Nat.lt_of_lt_of_le (h.toLists.lt (List.mem_cons_of_mem _ hq)) h.next_le⟩

theorem Accounts.size_pos (h : Accounts S s used) : 0 < s.size := Nat.lt_of_lt_of_le (h.toLists.lt List.mem_cons_self) h.next_le

/-- Each page is in use, or free, or page 0, or part of a dropped tree. -/
theorem Accounts.length_le (h : Accounts S s used) : used.length + freePages s + 1 ≤ s.size := by
  have ⟨_, _, _, hc, _, _, hp⟩ := h.lists
  have := hp.length_eq
  have := h.next_le
  simp only [List.length_cons, List.length_append, List.length_range, freePages] at *
  omega

theorem Accounts.length_eq (h : Accounts S s used) : used.length + freePages s + 1 = s.size ↔ (s.page 0).word 32 = 0 := by
  have ⟨_, trees, _, hc, ht, _, hp⟩ := h.lists
  have := hp.length_eq
  have := h.next_le
  cases trees with
  | nil =>
    have ht : (s.page 0).word 32 = 0 := ht
    simp only [ht, List.flatMap_nil, List.length_cons, List.length_append, List.length_range, List.length_nil, freePages, iff_true] at *
    omega
  | cons q trees =>
    have := ht.1 ▸ ht.2.1
    have := List.length_pos_of_mem (mem_pagesOf (S := S) (s := s) (level := levelOf (s.page q)) (page := q))
    simp only [List.flatMap_cons, List.length_cons, List.length_append, List.length_range, freePages, treePages] at *
    omega

/-- Pages in use can be changed. The memory may get more pages. -/
theorem Accounts.change (h : Accounts S s used) (hp : ∀ q, q ∉ used → s'.page q = s.page q) (hs : s.size ≤ s'.size) (hs' : s'.size ≤ 2 ^ 32) :
    Accounts S s' used := by
  have h0 := hp 0 fun h' => (h.lt h').1 rfl
  have := h.toLists.change fun q _ hq => hp q hq
  exact ⟨hs', h0 ▸ h.mark, h0 ▸ Nat.le_trans h.next_le hs, by rw [h0]; exact this⟩

theorem Keeps.refl (s : Mem) (rest : List Nat) : Keeps s s rest := ⟨fun _ _ => rfl, rfl, Nat.le_refl _, rfl⟩

theorem Keeps.trans {s'' : Mem} (h : Keeps s s' rest) (h' : Keeps s' s'' rest) : Keeps s s'' rest :=
  ⟨fun q hq => (h'.page q hq).trans (h.page q hq), h'.limit.trans h.limit, Nat.le_trans h.size h'.size, h'.moves.trans h.moves⟩

theorem Keeps.mono {rest' : List Nat} (h : Keeps s s' rest) (hr : ∀ q ∈ rest', q ∈ rest) : Keeps s s' rest' :=
  ⟨fun q hq => h.page q (hr q hq), h.limit, h.size, h.moves⟩

private theorem Keeps.set {q : Nat} {v : View} (h : q ∉ rest) : Keeps s (s.set q v) rest :=
  ⟨fun _ hr => Mem.set_page_of_ne fun e => h (e ▸ hr), rfl, Nat.le_refl _, rfl⟩

/-- The handle of a page. -/
theorem locate_ok {n : Nat} (hn : n < s.size) (hs : s.size ≤ 2 ^ 32) : ∃ p, (Memory.locate n : Model S Page) s = some (p, s) ∧ At s p n ∧ p = n.toUInt64 :=
  ⟨_, locate_eq hn, ⟨by simp; omega, hn⟩, rfl⟩

/-! ## The first page of a dropped tree -/

private abbrev nthCell (v : View) (i : Nat) : Cell := cellAt v (slotOf v i)

/-- The pages below a cell: those of its value if it is in a leaf, and else those of a tree. -/
private def below (S : Nat) (s : Mem) : (level : Nat) → Cell → List Nat
  | 0, c => c.pages S s
  | level + 1, c => pagesOf S s level c.child

/-- What `DroppedOk` says of each cell. -/
private def BelowOk (S : Nat) (s : Mem) : (level : Nat) → Cell → Prop
  | 0, c => c.OutsideOk S s
  | level + 1, c => c.value.length = 8 ∧ c.isOutside = false ∧ DroppedOk S s level c.child

section
variable {level q n : Nat} {v v' : View}

private theorem nthCell_mem {i : Nat} (hi : i < countOf v) : nthCell v i ∈ cellsOf v := List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩

private theorem pagesOf_below : pagesOf S s level q = q :: (cellsOf (s.page q)).flatMap (below S s level) := by cases level <;> rfl

private theorem droppedOk_below :
    DroppedOk S s level q ↔ Inside S (s.page q) ∧ levelOf (s.page q) = level ∧ ∀ c ∈ cellsOf (s.page q), BelowOk S s level c := by cases level <;> rfl

private theorem below_same {c : Cell} (h : ∀ r ∈ below S s level c, s'.page r = s.page r) :
    below S s' level c = below S s level c ∧ (BelowOk S s level c → BelowOk S s' level c) := by
  cases level with
  | zero =>
    have := Cell.pages_congr h
    exact ⟨this, fun h' ho => by rw [this]; exact h' ho⟩
  | succ level => exact ⟨pagesOf_congr h, fun h' => ⟨h'.1, h'.2.1, h'.2.2.congr h⟩⟩

/-- The first 16 bytes of a page can change. If they say that it has fewer cells, these are the first ones. -/
private theorem Inside.change (h : Inside S v) (hv : ∀ i, 16 ≤ i → v' i = v i) (hc : countOf v' ≤ countOf v) :
    Inside S v' ∧ (∀ i, slotOf v' i = slotOf v i) ∧ (∀ i, i < countOf v → nthCell v' i = nthCell v i) ∧ cellsOf v' = (cellsOf v).take (countOf v') := by
  have hslot (i) : slotOf v' i = slotOf v i := View.short_congr fun j _ _ => hv j (by omega)
  have hcell (i) (hi : i < countOf v) : nthCell v' i = nthCell v i := by
    rw [nthCell, hslot]
    exact cellAt_congr fun j _ _ => hv j (by have := h.behind i hi; omega)
  have := h.slots
  have := h.cells
  have := h.behind
  refine ⟨by constructor <;> grind, hslot, hcell, ?_⟩
  rw [cellsOf, cellsOf, ← List.map_take, List.take_range, Nat.min_eq_left hc]
  exact List.map_congr_left fun i hi => hcell i (by have := List.mem_range.1 hi; omega)

/-- So can those of the first page of a dropped tree. What is below its cells stays as it is. -/
private theorem DroppedOk.change (h : DroppedOk S s level q) (hn : (pagesOf S s level q).Nodup) (hv : ∀ i, 16 ≤ i → v i = s.page q i)
    (hl : levelOf v = levelOf (s.page q)) (hc : countOf v ≤ countOf (s.page q)) :
    DroppedOk S (s.set q v) level q ∧ pagesOf S (s.set q v) level q = q :: ((cellsOf (s.page q)).take (countOf v)).flatMap (below S s level) ∧
      ∀ c ∈ cellsOf (s.page q), below S (s.set q v) level c = below S s level c ∧ BelowOk S (s.set q v) level c := by
  have ⟨hi, hl', hb⟩ := droppedOk_below.1 h
  have ⟨hi', _, _, hcs⟩ := hi.change hv hc
  rw [pagesOf_below, List.nodup_cons] at hn
  have hcells (c) (hc : c ∈ cellsOf (s.page q)) : below S (s.set q v) level c = below S s level c ∧ BelowOk S (s.set q v) level c :=
    have ⟨h₁, h₂⟩ := below_same (s' := s.set q v) fun r hr => Mem.set_page_of_ne fun e => hn.1 (List.mem_flatMap_of_mem hc (e ▸ hr))
    ⟨h₁, h₂ (hb c hc)⟩
  refine ⟨droppedOk_below.2 ?_, ?_, hcells⟩
  · rw [Mem.set_page, hcs]
    exact ⟨hi', hl.trans hl', fun c hc => (hcells c (List.mem_of_mem_take hc)).2⟩
  · rw [pagesOf_below, Mem.set_page, hcs, flatMap_same fun c hc => (hcells c (List.mem_of_mem_take hc)).1]

/-- The first page of the first dropped tree loses the cell with the number `n`, and those behind it, below which there is nothing. What is below the cell is
then as if in use. -/
private theorem Accounts.cut {c : Cell} (h : Accounts S s used) (hq : (s.page 0).word 32 = q) (h0 : q ≠ 0) (hl : levelOf (s.page q) = level)
    (hn : n < countOf (s.page q)) (hc : nthCell (s.page q) n = c) (hr : ∀ i, n < i → i < countOf (s.page q) → below S s level (nthCell (s.page q) i) = [])
    (hv : (s.page q).patch 2 (shortBytes n) = v) :
    Accounts S (s.set q v) (below S (s.set q v) level c ++ used) ∧ BelowOk S (s.set q v) level c ∧ cellAt v (slotOf (s.page q) n) = c := by
  have ⟨hd, hu⟩ := Lists.undrop (hq ▸ h.toLists) h0 hl
  have hnd := hu.nodup
  have hmem : q ∈ pagesOf S s level q := mem_pagesOf
  have := (s.page q).short_lt (o := 2)
  have hcount : countOf v = n := by subst hv; read_patches
  have hold (i) (_ : 16 ≤ i) : v i = s.page q i := by subst hv; exact View.patch_of_ge (by apart)
  have ⟨h₁, h₂, h₃⟩ := hd.change (v := v) (by grind) hold (by subst hv; read_patches) (by omega)
  have ⟨h₄, h₅⟩ := h₃ c (hc ▸ nthCell_mem hn)
  have ⟨_, hslot, hcell, _⟩ := (droppedOk_below.1 hd).1.change hold (by omega)
  have hsplit : cellsOf (s.page q) = (cellsOf (s.page q)).take n ++ c :: (cellsOf (s.page q)).drop (n + 1) := by
    have : (cellsOf (s.page q))[n]'(by simpa using hn) = c := by simpa [cellsOf] using hc
    rw [← this, ← List.drop_eq_getElem_cons, List.take_append_drop]
  have hrest : ((cellsOf (s.page q)).drop (n + 1)).flatMap (below S s level) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_drop_iff_getElem.1 hd
    simp only [length_cellsOf] at hi
    simpa [cellsOf] using hr (n + 1 + i) (by omega) (by omega)
  have hp : (pagesOf S s level q ++ used).Perm (pagesOf S (s.set q v) level q ++ (below S (s.set q v) level c ++ used)) := by
    rw [h₂, h₄, hcount, pagesOf_below]
    conv => lhs; rw [hsplit]
    simp [hrest]
  have hu := ((hu.change (s' := s.set q v) fun r _ hr => Mem.set_page_of_ne (by grind)).perm hp).drop h₁ (by rw [Mem.set_page]; subst hv; read_patches)
  have h0' : (s.set q v).page 0 = s.page 0 := Mem.set_page_of_ne h0.symm
  exact ⟨⟨h.size_le, h0' ▸ h.mark, h0' ▸ h.next_le, by rw [h0', hq]; exact hu⟩, h₅, by rw [← hslot, ← hc]; exact hcell n hn⟩

/-- What there is to know of the first dropped tree. -/
private theorem Accounts.first (h : Accounts S s used) (h0 : (s.page 0).word 32 ≠ 0) (hl : levelOf (s.page ((s.page 0).word 32)) = level) :
    ∃ q p, (s.page 0).word 32 = q ∧ q ≠ 0 ∧ q ∉ used ∧ DroppedOk S s level q ∧ (Memory.locate q : Model S Page) s = some (p, s) ∧ At s p q := by
  have ⟨hd, hu⟩ := h.toLists.undrop h0 hl
  have hmem := mem_pagesOf (S := S) (s := s) (level := level) (page := (s.page 0).word 32)
  have ⟨p, e, hp, _⟩ := locate_ok (S := S) (Nat.lt_of_lt_of_le (hu.lt (List.mem_cons_of_mem _ (List.mem_append_left _ hmem))) h.next_le) h.size_le
  exact ⟨_, p, rfl, h0, by have := hu.nodup; grind, hd, e, hp⟩

end

/-! ## Pages are taken and given back -/

variable [PageSize S]

theorem allocate_ok (h : Accounts S s used) (hf : 1 ≤ freePages s) :
    Post (allocate (m := Model S)) s fun q s' => Accounts S s' (q :: used) ∧ Keeps s s' used ∧ freePages s' + 1 = freePages s ∧ s'.size = s.size := by
  have hS := PageSize.ge (S := S)
  have hsize := h.size_le
  have hnext := h.next_le
  have hmark := h.mark
  have h0 : 0 ∉ used := fun h' => (h.lt h').1 rfl
  have ⟨store, e, hs, _⟩ := locate_ok (S := S) h.size_pos hsize
  unfold allocate
  refine .step e (.step (word_eq hs (by omega)) ?_)
  split
  · next hq =>
    have ⟨hc, hl⟩ := Lists.takeNext (hq ▸ h.toLists)
    have hn : (s.page 0).word 8 < s.size := by simp only [freePages] at hf; omega
    refine .step (word_eq hs (by omega)) (.step (setWord_eq hs (by omega) (by omega)) (.pure ?_))
    generalize hv : View.patch _ 8 _ = v
    have ⟨ha, hf'⟩ := hl.accounts (v := v) hsize hn (by subst hv; read_patches; simp [hmark, hq])
    exact ⟨ha, .set h0, by rw [hf', freePages]; omega, rfl⟩
  · next hq =>
    have ⟨hc, hlt, hl⟩ := h.toLists.take hq
    generalize (s.page 0).word 16 = q at *
    have ⟨p, e', hp, _⟩ := locate_ok (S := S) (Nat.lt_of_lt_of_le hlt hnext) hsize
    have := (s.page q).word_lt (o := 0)
    have := (s.page 0).word_lt (o := 24)
    refine .step e' (.step (word_eq hp (by omega)) (.step (word_eq hs (by omega)) ?_))
    refine .step (setWord_eq hs (by omega) (by omega)) (.step (setWord_eq (hs.set ..) (by omega) (by omega)) (.pure ?_))
    rw [Mem.set_page, Mem.set_set]
    generalize hv : View.patch _ 24 _ = v
    have ⟨ha, hf'⟩ := hl.accounts (v := v) hsize hnext (by subst hv; read_patches; simp [hmark])
    exact ⟨ha, .set h0, by rw [hf', freePages]; omega, rfl⟩

/-- A chain of pages is given back at once. -/
theorem release_ok {first last n : Nat} (h : Accounts S s (chain s n first ++ used)) (hl : (chain s n first).getLast? = some last) :
    Post (release (m := Model S) first last n) s fun _ s' => Accounts S s' used ∧ Keeps s s' used ∧ freePages s' = freePages s + n ∧ s'.size = s.size := by
  have hS := PageSize.ge (S := S)
  have hsize := h.size_le
  have hnext := h.next_le
  have hmark := h.mark
  have hnd := h.toLists.nodup
  have hlength := h.length_le
  simp only [List.length_append, length_of_chain, freePages] at hlength
  have hmem := List.mem_of_getLast? hl
  have hfirst := h.lt (q := first) (by cases n with | zero => cases hl | succ n => exact List.mem_cons_self)
  have hlast := h.lt (List.mem_append_left _ hmem)
  have ⟨store, e, hs, _⟩ := locate_ok (S := S) h.size_pos hsize
  have ⟨p, e', hp, _⟩ := locate_ok (S := S) hlast.2 hsize
  unfold release
  refine .step e (.step (word_eq hs (by omega)) (.step (word_eq hs (by omega)) (.step e' ?_)))
  refine .step (setWord_eq hp (by omega) View.word_lt) (.step (setWord_eq (hs.set ..) (by omega) (by omega)) ?_)
  refine .of_eq (setWord_eq (hs.set .. |>.set ..) (by omega) (by omega)) ?_
  simp only [Mem.set_page_of_ne hlast.1.symm, Mem.set_page, Mem.set_set]
  generalize hv : View.patch _ 24 _ = v
  generalize hu : View.patch _ 0 _ = u
  have hw : u.word 0 = (s.page 0).word 16 := by subst hu; exact View.word_patch_wordBytes View.word_lt
  have hl' : Lists S (s.set last u) _ _ _ _ (chain s n first ++ used) := h.toLists.change fun q _ hq => Mem.set_page_of_ne (by grind)
  -- The pages that were free are behind the last page of the chain now.
  have := hl'.give fun frees hf => linked_chain hl (by grind) (fun q _ hq => Mem.set_page_of_ne hq) (by rw [Mem.set_page, hw]; exact hf)
  rw [length_of_chain] at this
  have ⟨ha, hf⟩ := this.accounts (v := v) hsize hnext (by subst hv; read_patches; simp [hmark])
  exact ⟨ha, .trans (.set (by grind)) (.set (by grind)), by rw [hf, freePages, Mem.set_size]; omega, rfl⟩

/-- The tree is the first dropped one then, so it is taken apart next. -/
private theorem abandon_first {level q : Nat} (hd : DroppedOk S s level q) (h : Accounts S s (pagesOf S s level q ++ used)) :
    Post (abandon (m := Model S) q) s fun _ s' => (Accounts S s' used ∧ Keeps s s' used ∧ freePages s' = freePages s ∧ s'.size = s.size) ∧
      (s'.page 0).word 32 = q ∧ levelOf (s'.page q) = level := by
  have hS := PageSize.ge (S := S)
  have hsize := h.size_le
  have hnext := h.next_le
  have hmark := h.mark
  have hnd := h.toLists.nodup
  have hmem : q ∈ pagesOf S s level q := mem_pagesOf
  have hq := h.lt (List.mem_append_left _ hmem)
  have ⟨store, e, hs, _⟩ := locate_ok (S := S) h.size_pos hsize
  have ⟨p, e', hp, _⟩ := locate_ok (S := S) hq.2 hsize
  have := (s.page 0).word_lt (o := 32)
  unfold abandon
  refine .step e (.step (word_eq hs (by omega)) (.step e' ?_))
  refine .step (setWord_eq hp (by omega) (by omega)) (.of_eq (setWord_eq (hs.set ..) (by omega) (by omega)) ?_)
  rw [Mem.set_page_of_ne hq.1.symm]
  generalize hv : View.patch _ 32 _ = v
  generalize hu : View.patch _ 8 _ = u
  have hw : u.word 8 = (s.page 0).word 32 := by subst hu; read_patches
  have hl : levelOf u = levelOf (s.page q) := by subst hu; read_patches
  have hc : countOf u = countOf (s.page q) := by subst hu; read_patches
  have ⟨h₁, h₂, _⟩ := hd.change (by grind) (fun i _ => by subst hu; exact View.patch_of_ge (by apart)) hl (by omega)
  rw [hc, List.take_of_length_le (by simp), ← pagesOf_below] at h₂
  have := h.toLists.change (s' := s.set q u) fun r _ hr => Mem.set_page_of_ne (by grind)
  have := Lists.drop (h₂ ▸ this) h₁ (by rw [Mem.set_page, hw])
  have ⟨ha, hf⟩ := this.accounts (v := v) hsize hnext (by subst hv; read_patches; simp [hmark])
  refine ⟨⟨ha, .trans (.set (by grind)) (.set (by grind)), hf, rfl⟩, ?_, ?_⟩
  · rw [Mem.set_page]; subst hv; read_patches
  · rw [Mem.set_page_of_ne hq.1, Mem.set_page, hl, (droppedOk_below.1 hd).2.1]

/-- The pages of a tree that is dropped are no longer in use. -/
theorem abandon_ok {q : Nat} (hd : DroppedOk S s (levelOf (s.page q)) q) (h : Accounts S s (treePages S s q ++ used)) :
    Post (abandon (m := Model S) q) s fun _ s' => Accounts S s' used ∧ Keeps s s' used ∧ freePages s' = freePages s ∧ s'.size = s.size :=
  (abandon_first hd h).mono fun _ _ h => h.1

/-! ## Dropped trees are taken apart -/

private theorem word_child {v : View} {o : Nat} (h : 8 ≤ valueBytes (v.short (o + 2))) : v.word (o + 4 + v.short o) = (cellAt v o).child :=
  (View.word_of_extract (i := 0) h).symm

private theorem word_last {v : View} {o : Nat} (h : 16 ≤ valueBytes (v.short (o + 2))) : v.word (o + 4 + v.short o + 8) = (cellAt v o).last :=
  (View.word_of_extract h).symm

private theorem word_outsideSize {v : View} {o : Nat} (h : 24 ≤ valueBytes (v.short (o + 2))) : v.word (o + 4 + v.short o + 16) = (cellAt v o).outsideSize :=
  (View.word_of_extract h).symm

omit [PageSize S] in
/-- The cells from the answer on have no value outside, and the one before it has one. -/
private theorem upToOutside_ok {p : Page} {q n : Nat} (hp : At s p q) (hi : Inside S (s.page q)) (hn : n ≤ countOf (s.page q)) :
    Post (upToOutside (m := Model S) p n) s fun m s' => s' = s ∧ m ≤ n ∧ (∀ i, m ≤ i → i < n → (nthCell (s.page q) i).isOutside = false) ∧
      (0 < m → (nthCell (s.page q) (m - 1)).isOutside = true) := by
  induction n with
  | zero => exact .pure ⟨rfl, Nat.le_refl _, by omega, by omega⟩
  | succ n ih =>
    have := hi.slots
    have := hi.cells n (by omega)
    rw [size_cellAt] at this
    unfold upToOutside
    refine .step (short_eq hp (by omega)) (.step (short_eq hp (by omega)) ?_)
    split
    · next h => exact .pure ⟨rfl, Nat.le_refl _, by omega, fun _ => by simpa [cellAt] using h⟩
    · next h =>
      refine (ih (by omega)).mono fun m s' ⟨e, hm, h₁, h₂⟩ => ⟨e, by omega, fun i hi hn => ?_, h₂⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
      · exact h₁ i hi hn
      · simpa [cellAt] using h

/-- The pages of the value of the cell at `o` are given back. -/
theorem releaseOutside_ok {p : Page} {q o : Nat} {c : Cell} (hp : At s p q) (hc : cellAt (s.page q) o = c) (hi : o + c.size ≤ S)
    (ho : c.isOutside = true) (hc' : c.OutsideOk S s) (h : Accounts S s (c.pages S s ++ used)) :
    Post (releaseOutside (m := Model S) p (o + 4 + c.key.length)) s fun _ s' =>
      Accounts S s' used ∧ Keeps s s' used ∧ s'.size = s.size ∧ freePages s < freePages s' := by
  subst hc
  have hv : valueBytes ((s.page q).short (o + 2)) = 24 := by simp only [cellAt, decide_eq_true_eq] at ho; simp [ho, valueBytes]
  have hk : (cellAt (s.page q) o).key.length = (s.page q).short o := View.length_extract
  rw [size_cellAt] at hi
  have ⟨_, hl⟩ := hc' ho
  simp only [Cell.pages, ho, ite_true] at h hl
  rw [hk]
  unfold releaseOutside
  refine .step (word_eq hp (by omega)) (.step (word_eq hp (by omega)) (.step (word_eq hp (by omega)) ?_))
  rw [word_child (by omega), word_last (by omega), word_outsideSize (by omega)]
  refine (release_ok h hl).mono fun _ s' ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₄, ?_⟩
  have : piecesOf (Model S) (cellAt (s.page q) o).outsideSize ≠ 0 := fun e => by rw [e] at hl; cases hl
  omega

/-- The first dropped tree becomes free if there is nothing below the cells of its first page. -/
private theorem releaseFirst_ok {level q : Nat} {store p : Page} (h : Accounts S s used) (hs : At s store 0) (hp : At s p q) (hq : (s.page 0).word 32 = q)
    (h0 : q ≠ 0) (hl : levelOf (s.page q) = level) (hr : ∀ i, i < countOf (s.page q) → below S s level (nthCell (s.page q) i) = []) :
    Post (do let next ← Memory.word p 8; Memory.setWord store 32 next; release (m := Model S) q q 1) s fun _ s' =>
      Accounts S s' used ∧ Keeps s s' used ∧ s'.size = s.size ∧ freePages s < freePages s' := by
  have hS := PageSize.ge (S := S)
  have hpages : pagesOf S s level q = [q] := by rw [pagesOf_below, List.flatMap_eq_nil_iff.2 (by simpa [cellsOf] using hr)]
  have hu := (Lists.undrop (hq ▸ h.toLists) h0 hl).2
  rw [hpages] at hu
  have hnd := hu.nodup
  have := (s.page q).word_lt (o := 8)
  refine .step (word_eq hp (by omega)) (.step (setWord_eq hs (by omega) (by omega)) ?_)
  generalize hv : View.patch _ 32 _ = v
  have ⟨ha, hf⟩ := hu.accounts (v := v) h.size_le h.next_le (by subst hv; read_patches; simp [h.mark])
  refine (release_ok (n := 1) ha rfl).mono fun _ s' ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, .trans (.set (by grind)) h₂, h₄, ?_⟩
  rw [h₃, hf]
  exact Nat.lt_succ_self _

/-- At least one page becomes free. -/
private theorem takeApartFrom_ok {level : Nat} (h : Accounts S s used) (hne : (s.page 0).word 32 ≠ 0) (hl : levelOf (s.page ((s.page 0).word 32)) = level) :
    Post (takeApartFrom (m := Model S) level) s fun _ s' => Accounts S s' used ∧ Keeps s s' used ∧ s'.size = s.size ∧ freePages s < freePages s' := by
  have hS := PageSize.ge (S := S)
  induction level generalizing s with
  | zero =>
    have ⟨store, e, hs, _⟩ := locate_ok (S := S) h.size_pos h.size_le
    obtain ⟨q, p, hq, h0, hused, hd, e', hp⟩ := h.first hne hl
    have hslots := hd.1.slots
    unfold takeApartFrom
    refine .step e (.step (word_eq hs (by omega)) ?_)
    rw [hq] at hl ⊢
    refine .step e' (.step (short_eq hp (by omega)) (.seq (upToOutside_ok hp hd.1 (Nat.le_refl _)) ?_))
    rintro n s ⟨rfl, hn, hr, ho⟩
    have hr (i) (hi : n ≤ i) (hi' : i < countOf (s.page q)) : below S s 0 (nthCell (s.page q) i) = [] := by simp [below, Cell.pages, hr i hi hi']
    split
    · next hn0 => exact releaseFirst_ok h hs hp hq h0 hl fun i hi => hr i (by omega) hi
    · next hn0 =>
      have hcell := hd.1.cells (n - 1) (by omega)
      have := (s.page q).short_lt (o := 2)
      refine .step (short_eq hp (by omega)) (.step (short_eq hp (by rw [size_cellAt] at hcell; omega)) (.step (setShort_eq hp (by omega) (by omega)) ?_))
      generalize hv : View.patch _ 2 _ = v
      have ⟨ha, hb, hc⟩ := h.cut hq h0 hl (by omega) rfl (fun i hi hi' => hr i (by omega) hi') hv
      have hk : (nthCell (s.page q) (n - 1)).key.length = (s.page q).short (slotOf (s.page q) (n - 1)) := View.length_extract
      rw [← hk]
      refine (releaseOutside_ok (hp.set q v) (by rw [Mem.set_page]; exact hc) hcell (ho (by omega)) hb ha).mono fun _ s' ⟨h₁, h₂, h₃, h₄⟩ =>
        ⟨h₁, .trans (.set hused) h₂, h₃, ?_⟩
      rwa [freePages, Mem.set_page_of_ne h0.symm] at h₄
  | succ level ih =>
    have ⟨store, e, hs, _⟩ := locate_ok (S := S) h.size_pos h.size_le
    obtain ⟨q, p, hq, h0, hused, hd, e', hp⟩ := h.first hne hl
    have hslots := hd.1.slots
    unfold takeApartFrom
    refine .step e (.step (word_eq hs (by omega)) ?_)
    rw [hq] at hl ⊢
    refine .step e' (.step (short_eq hp (by omega)) ?_)
    split
    · next hn0 => exact releaseFirst_ok h hs hp hq h0 hl fun i hi => by omega
    · next hn0 =>
      have hcell := hd.1.cells (countOf (s.page q) - 1) (by omega)
      have hvalue := (hd.2.2 _ (nthCell_mem (i := countOf (s.page q) - 1) (by omega))).1
      have := (s.page q).short_lt (o := 2)
      simp only [cellAt, View.length_extract] at hvalue
      rw [size_cellAt] at hcell
      refine .bind (.step (short_eq hp (by omega)) (.step (short_eq hp (by omega)) (.of_eq (word_eq hp (by omega)) ?_)))
      rw [word_child (by omega)]
      refine .step (setShort_eq hp (by omega) (by omega)) ?_
      generalize hv : View.patch _ 2 _ = v
      have ⟨ha, hb, _⟩ := h.cut hq h0 hl (by omega) rfl (fun i hi hi' => by omega) hv
      have hc0 := (ha.lt (List.mem_append_left _ (mem_pagesOf (level := level)))).1
      refine .seq (abandon_first hb.2.2 ha) fun _ s' ⟨⟨h₁, h₂, h₃, h₄⟩, h₅, h₆⟩ => ?_
      refine (ih h₁ (h₅ ▸ hc0) (h₅ ▸ h₆)).mono fun _ s'' ⟨h₇, h₈, h₉, h₁₀⟩ => ⟨h₇, .trans (.trans (.set hused) h₂) h₈, h₉.trans h₄, ?_⟩
      rwa [h₃, freePages, Mem.set_page_of_ne h0.symm] at h₁₀

theorem takeApart_ok (h : Accounts S s used) :
    Post (takeApart (m := Model S)) s fun isDone s' => Accounts S s' used ∧ Keeps s s' used ∧ s'.size = s.size ∧
      if isDone then freePages s < freePages s' else s' = s ∧ (s.page 0).word 32 = 0 := by
  have hS := PageSize.ge (S := S)
  have ⟨store, e, hs, _⟩ := locate_ok (S := S) h.size_pos h.size_le
  unfold takeApart
  refine .step e (.step (word_eq hs (by omega)) ?_)
  split
  · next h0 => exact .pure ⟨h, .refl .., rfl, rfl, h0⟩
  · next h0 =>
    obtain ⟨q, p, rfl, _, _, _, e', hp⟩ := h.first h0 rfl
    exact .step e' (.step (short_eq hp (by omega)) (.seq (takeApartFrom_ok h h0 rfl) fun _ _ h' => .pure h'))

private theorem available_eq (h : Accounts S s used) : available (m := Model S) s = some (freePages s, s) := by
  have hS := PageSize.ge (S := S)
  have ⟨store, e, hs, _⟩ := locate_ok (S := S) h.size_pos h.size_le
  have : Post (available (m := Model S)) s fun n s' => n = freePages s ∧ s' = s :=
    .step e (.step (word_eq hs (by omega)) (.step (word_eq hs (by omega)) (.step size_eq (.pure ⟨rfl, rfl⟩))))
  obtain ⟨_, _, e, rfl, rfl⟩ := this
  exact e

omit [PageSize S] in
/-- The memory gets more pages, or it cannot have as many. -/
private theorem grow_ok {k : Nat} (h : Accounts S s used) : Post (Memory.grow (m := Model S) k) s fun isDone s' => Accounts S s' used ∧ Keeps s s' used ∧
    if isDone then freePages s' = freePages s + k else s' = s ∧ s.limit < s.size + k := by
  by_cases hk : s.size + k ≤ s.limit
  · refine .of_eq (a := true) (s' := { s with size := s.size + k }) (by simp [Memory.grow, hk]) ?_
    refine ⟨h.change (fun _ _ => rfl) (Nat.le_add_right ..) (Nat.le_trans hk s.limit_le), ⟨fun _ _ => rfl, rfl, Nat.le_add_right .., rfl⟩, ?_⟩
    have := h.next_le
    simp only [freePages, ite_true]
    omega
  · exact .of_eq (a := false) (s' := s) (by simp [Memory.grow, hk]) ⟨h, .refl .., rfl, by omega⟩

/-- `n` pages can be taken, and one more, or the memory cannot get as many. -/
theorem reserve_ok {n : Nat} (h : Accounts S s used) :
    Post (reserve (m := Model S) n) s fun isEnough s' => Accounts S s' used ∧ Keeps s s' used ∧ freePages s ≤ freePages s' ∧
      if isEnough then n < freePages s' else s'.limit < s'.size + (n + 1 - freePages s') ∧ (s'.page 0).word 32 = 0 := by
  -- Each round finds at least one page more, so after the last one there are enough.
  suffices ∀ rounds, n + 1 ≤ freePages s + rounds → Post (reserve.go (m := Model S) n rounds) s _ from this (n + 1) (by omega)
  intro rounds hr
  induction rounds generalizing s with
  | zero =>
    have hn : n < freePages s := by omega
    unfold reserve.go
    exact .step (available_eq h) (.pure ⟨h, .refl .., Nat.le_refl _, by simp [hn]⟩)
  | succ rounds ih =>
    unfold reserve.go
    refine .step (available_eq h) ?_
    split
    · next hn => exact .pure ⟨h, .refl .., Nat.le_refl _, hn⟩
    · next hn =>
      refine .seq (takeApart_ok h) fun isDone s' ⟨h₁, h₂, h₃, h₄⟩ => ?_
      cases isDone with
      | true =>
        have h₄ : freePages s < freePages s' := h₄
        exact (ih h₁ (by omega)).mono fun _ _ ⟨h₅, h₆, h₇, h₈⟩ => ⟨h₅, h₂.trans h₆, by omega, h₈⟩
      | false =>
        obtain ⟨rfl, h0⟩ := h₄
        refine .seq (grow_ok h) fun isDone s' ⟨h₁, h₂, h₃⟩ => ?_
        cases isDone with
        | true =>
          have h₃ : freePages s' = _ + _ := h₃
          exact .pure ⟨h₁, h₂, by omega, show n < _ by omega⟩
        | false =>
          obtain ⟨rfl, _⟩ := h₃
          refine (grow_ok h).mono fun isDone s' ⟨h₁, h₂, h₃⟩ => ?_
          cases isDone with
          | true =>
            have h₃ : freePages s' = _ + _ := h₃
            exact ⟨h₁, h₂, by omega, show n < _ by omega⟩
          | false =>
            obtain ⟨rfl, h₃⟩ := h₃
            exact ⟨h₁, h₂, Nat.le_refl _, h₃, h0⟩

end IC.StableTree

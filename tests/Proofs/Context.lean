/-
Trees and their parts: what a tree says depends on its own pages only, and a part of it can be replaced by another one
that has the same keys as its bounds.
-/
import Proofs.Defs

namespace IC.StableTree

variable {S : Nat} {s s' : Mem} {level page : Nat} {lo : Bytes} {hi : Option Bytes} {key : Bytes}

/-! ## Only the pages of a tree matter for it -/

theorem mem_pagesOf : page ∈ pagesOf S s level page := by
  cases level <;> simp [pagesOf]

private theorem flatMap_congr {α β : Type} {f g : α → List β} {l : List α} (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  rw [List.flatMap_def, List.map_congr_left h, List.flatMap_def]

private theorem chain_congr {n first : Nat} (h : ∀ q ∈ chain s n first, s'.page q = s.page q) : chain s' n first = chain s n first := by
  induction n generalizing first with
  | zero => rfl
  | succ n ih =>
    simp only [chain, List.forall_mem_cons] at h ⊢
    rw [h.1, ih h.2]

theorem Cell.pages_congr {c : Cell} (h : ∀ q ∈ c.pages S s, s'.page q = s.page q) : c.pages S s' = c.pages S s := by
  unfold Cell.pages at h ⊢
  split
  · exact chain_congr (by simpa [*] using h)
  · rfl

theorem Cell.content_congr {c : Cell} (h : ∀ q ∈ c.pages S s, s'.page q = s.page q) : c.content S s' = c.content S s := by
  rw [Cell.content, Cell.pages_congr h, flatMap_congr fun q hq => by rw [h q hq], Cell.content]

private theorem Cell.OutsideOk.congr {c : Cell} (hc : c.OutsideOk S s) (h : ∀ q ∈ c.pages S s, s'.page q = s.page q) : c.OutsideOk S s' := by
  rwa [Cell.OutsideOk, Cell.pages_congr h]

private theorem cellFor_mem (key : Bytes) {cs : List Cell} (h : cs ≠ []) : cellFor key cs ∈ cs := by
  fun_induction cellFor key cs <;> simp_all

private theorem mem_iff_spans (lo : Bytes) (hi : Option Bytes) {cs : List Cell} {c : Cell} : c ∈ cs ↔ ∃ x ∈ spans lo hi cs, x.2.1 = c := by
  fun_induction spans lo hi cs <;> simp_all [eq_comm]

/-- There is a tree below each of the cells. -/
private theorem KidsOk.tree {cs : List Cell} {c : Cell} (h : KidsOk S s level lo hi cs) (hc : c ∈ cs) : ∃ lo hi, TreeOk S s level c.child lo hi := by
  have ⟨x, hx, e⟩ := (mem_iff_spans lo hi).1 hc
  exact ⟨_, _, e ▸ (h x hx).2⟩

/-- Two pages agree in all that a tree has to know of them. -/
private structure NodesAgree (S : Nat) (v v' : View) : Prop where
  cells : cellsOf v' = cellsOf v
  level : levelOf v' = levelOf v
  node : NodeOk S v → NodeOk S v'
  inside : Inside S v → Inside S v'

/-- Two memories agree about a tree. -/
private structure TreesAgree (S : Nat) (s s' : Mem) (level page : Nat) : Prop where
  entries : entriesOf S s' level page = entriesOf S s level page
  pages : pagesOf S s' level page = pagesOf S s level page
  leaves : leavesOf s' level page = leavesOf s level page
  leaf : ∀ {key lo hi}, TreeOk S s level page lo hi → leafOf s' key level page = leafOf s key level page
  tree : ∀ {lo hi}, TreeOk S s level page lo hi → TreeOk S s' level page lo hi
  dropped : DroppedOk S s level page → DroppedOk S s' level page

private theorem NodesAgree.of_eq {v v' : View} (h : v' = v) : NodesAgree S v v' := by
  subst h; exact ⟨rfl, rfl, id, id⟩

private theorem KidsOk.congr {cs : List Cell} (h : KidsOk S s level lo hi cs) (hp : ∀ c ∈ cs, TreesAgree S s s' level c.child) : KidsOk S s' level lo hi cs :=
  fun x hx => ⟨(h x hx).1, (hp _ ((mem_iff_spans lo hi).2 ⟨x, hx, rfl⟩)).tree (h x hx).2⟩

private theorem TreesAgree.of_leaf (h : NodesAgree S (s.page page) (s'.page page))
    (hp : ∀ c ∈ cellsOf (s.page page), ∀ q ∈ c.pages S s, s'.page q = s.page q) : TreesAgree S s s' 0 page where
  entries := by
    simp only [entriesOf, h.cells]
    exact List.map_congr_left fun c hc => by rw [Cell.content_congr (hp c hc)]
  pages := by simp only [pagesOf, h.cells, flatMap_congr fun c hc => Cell.pages_congr (hp c hc)]
  leaves := by simp only [leavesOf, h.cells]
  leaf _ := rfl
  tree ht :=
    { node := h.node ht.node
      level := h.level.trans ht.level
      sorted := h.cells ▸ ht.sorted
      lo := h.cells ▸ ht.lo
      hi := h.cells ▸ ht.hi
      entry := h.cells ▸ fun c hc => { ht.entry c hc with outside := (ht.entry c hc).outside.congr (hp c hc) } }
  dropped hd := ⟨h.inside hd.1, h.level.trans hd.2.1, h.cells ▸ fun c hc => (hd.2.2 c hc).congr (hp c hc)⟩

private theorem TreesAgree.of_inner (h : NodesAgree S (s.page page) (s'.page page))
    (hp : ∀ c ∈ cellsOf (s.page page), TreesAgree S s s' level c.child) : TreesAgree S s s' (level + 1) page where
  entries := by simp only [entriesOf, h.cells, flatMap_congr fun c hc => (hp c hc).entries]
  pages := by simp only [pagesOf, h.cells, flatMap_congr fun c hc => (hp c hc).pages]
  leaves := by simp only [leavesOf, h.cells, flatMap_congr fun c hc => (hp c hc).leaves]
  leaf {key _ _} ht := by
    have hc := cellFor_mem key ht.1.nonempty
    have ⟨_, _, hk⟩ := KidsOk.tree ht.2 hc
    simp only [leafOf, h.cells, (hp _ hc).leaf hk]
  tree ht := ⟨⟨h.node ht.1.node, h.level.trans ht.1.level, h.cells ▸ ht.1.nonempty, h.cells ▸ ht.1.key, h.cells ▸ ht.1.value⟩,
    h.cells ▸ KidsOk.congr ht.2 hp⟩
  dropped hd := ⟨h.inside hd.1, h.level.trans hd.2.1, h.cells ▸ fun c hc => ⟨(hd.2.2 c hc).1, (hd.2.2 c hc).2.1, (hp c hc).dropped (hd.2.2 c hc).2.2⟩⟩

private theorem TreesAgree.of_pages (h : ∀ q ∈ pagesOf S s level page, s'.page q = s.page q) : TreesAgree S s s' level page := by
  induction level generalizing page with
  | zero =>
    simp only [pagesOf, List.forall_mem_cons, List.forall_mem_flatMap] at h
    exact .of_leaf (.of_eq h.1) h.2
  | succ level ih =>
    simp only [pagesOf, List.forall_mem_cons, List.forall_mem_flatMap] at h
    exact .of_inner (.of_eq h.1) fun c hc => ih (h.2 c hc)

theorem entriesOf_congr (h : ∀ q ∈ pagesOf S s level page, s'.page q = s.page q) : entriesOf S s' level page = entriesOf S s level page :=
  (TreesAgree.of_pages h).entries

theorem pagesOf_congr (h : ∀ q ∈ pagesOf S s level page, s'.page q = s.page q) : pagesOf S s' level page = pagesOf S s level page :=
  (TreesAgree.of_pages h).pages

theorem leavesOf_congr (h : ∀ q ∈ pagesOf S s level page, s'.page q = s.page q) : leavesOf s' level page = leavesOf s level page :=
  (TreesAgree.of_pages h).leaves

theorem leafOf_congr (h : ∀ q ∈ pagesOf S s level page, s'.page q = s.page q) (hne : TreeOk S s level page lo hi) :
    leafOf s' key level page = leafOf s key level page :=
  (TreesAgree.of_pages h).leaf hne

theorem TreeOk.congr (h : TreeOk S s level page lo hi) (hp : ∀ q ∈ pagesOf S s level page, s'.page q = s.page q) : TreeOk S s' level page lo hi :=
  (TreesAgree.of_pages hp).tree h

theorem DroppedOk.congr (h : DroppedOk S s level page) (hp : ∀ q ∈ pagesOf S s level page, s'.page q = s.page q) : DroppedOk S s' level page :=
  (TreesAgree.of_pages hp).dropped h

private theorem NodeOk.le_slot {v : View} (h : NodeOk S v) {i : Nat} (hi : i < countOf v) : 16 ≤ slotOf v i := by
  have := h.layout.fits
  have := h.layout.inside i (by simpa using hi)
  omega

private theorem NodeOk.toInside {v : View} (h : NodeOk S v) : Inside S v where
  slots := by have := h.layout.fits; rw [length_cellsOf] at this; omega
  behind _ := h.le_slot
  cells i hi := by rw [h.layout.isAt i (by simpa using hi)]; exact (h.layout.inside i (by simpa using hi)).2

/-- A tree without its order. -/
theorem TreeOk.dropped [PageSize S] (h : TreeOk S s level page lo hi) : DroppedOk S s level page := by
  induction level generalizing page lo hi with
  | zero => exact ⟨h.node.toInside, h.level, fun c hc => (h.entry c hc).outside⟩
  | succ level ih =>
    refine ⟨h.1.node.toInside, h.1.level, fun c hc => ?_⟩
    have ⟨_, _, hk⟩ := KidsOk.tree h.2 hc
    exact ⟨(h.1.value c hc).1, (h.1.value c hc).2, ih hk⟩

/-- Bytes 8 to 15 do not matter if the cells lie behind them. -/
private theorem NodesAgree.of_slots {v v' : View} (hv : ∀ i, i < 8 ∨ 16 ≤ i → v' i = v i) (hs : ∀ i, i < countOf v → 16 ≤ slotOf v i) : NodesAgree S v v' := by
  have hcount : countOf v' = countOf v := View.short_congr fun i _ _ => hv i (by omega)
  have hused : usedOf v' = usedOf v := View.short_congr fun i _ _ => hv i (by omega)
  have hgarbage : garbageOf v' = garbageOf v := View.short_congr fun i _ _ => hv i (by omega)
  have hslot (i : Nat) : slotOf v' i = slotOf v i := View.short_congr fun j _ _ => hv j (by omega)
  have hcell (i : Nat) (hi : i < countOf v) : cellAt v' (slotOf v i) = cellAt v (slotOf v i) :=
    cellAt_congr fun j _ _ => hv j (by have := hs i hi; omega)
  have hcells : cellsOf v' = cellsOf v := by
    simp only [cellsOf, hcount, hslot]
    exact List.map_congr_left fun i hi => hcell i (by simpa using hi)
  refine ⟨hcells, View.short_congr fun i _ _ => hv i (by omega), fun h => ⟨?_, by rw [hcells, hused, hgarbage, h.used]⟩,
    fun h => ⟨hcount ▸ h.slots, fun i hi => by rw [hslot]; exact hs i (hcount ▸ hi), ?_⟩⟩
  · rw [hcells, hused]
    refine ⟨h.layout.fits, fun i hi => ?_, fun i hi => ?_, fun i j hi hj hne => ?_⟩
    · rw [hslot, hcell i (by simpa using hi)]; exact h.layout.isAt i hi
    · rw [hslot]; exact h.layout.inside i hi
    · rw [hslot, hslot]; exact h.layout.apart i j hi hj hne
  · intro i hi
    rw [hcount] at hi
    rw [hslot, hcell i hi]
    exact h.cells i hi

/-- The number of entries of the first page, or another tree's link, is no part of the tree. This is about any change of bytes 8 to 15 of its first page,
as long as this comes in none of its other pages. -/
theorem setFirst_ok {v : View} (hv : ∀ i, i < 8 ∨ 16 ≤ i → v i = s.page page i) (hn : (pagesOf S s level page).Nodup) (hd : DroppedOk S s level page) :
    entriesOf S (s.set page v) level page = entriesOf S s level page ∧ pagesOf S (s.set page v) level page = pagesOf S s level page ∧
      leavesOf (s.set page v) level page = leavesOf s level page ∧ (TreeOk S s level page lo hi → TreeOk S (s.set page v) level page lo hi) ∧
      (DroppedOk S s level page → DroppedOk S (s.set page v) level page) := by
  have hs : ∀ i, i < countOf (s.page page) → 16 ≤ slotOf (s.page page) i := by cases level <;> exact hd.1.behind
  have hp : NodesAgree S (s.page page) ((s.set page v).page page) := by rw [Mem.set_page]; exact .of_slots hv hs
  have h : TreesAgree S s (s.set page v) level page := by
    cases level <;> simp only [pagesOf, List.nodup_cons, List.mem_flatMap, not_exists, not_and] at hn
    · exact .of_leaf hp fun c hc q hq => Mem.set_page_of_ne fun e => hn.1 c hc (e ▸ hq)
    · exact .of_inner hp fun c hc => .of_pages fun q hq => Mem.set_page_of_ne fun e => hn.1 c hc (e ▸ hq)
  exact ⟨h.entries, h.pages, h.leaves, h.tree, h.dropped⟩

/-! ## Cells side by side -/

@[simp] theorem kidsOk_nil : KidsOk S s level lo hi [] := by simp [KidsOk, spans]

theorem kidsOk_one {c : Cell} : KidsOk S s level lo hi [c] ↔ Under hi lo ∧ TreeOk S s level c.child lo hi := by simp [KidsOk, spans]

theorem kidsOk_cons {c d : Cell} {cs : List Cell} :
    KidsOk S s level lo hi (c :: d :: cs) ↔ (lo < d.key ∧ TreeOk S s level c.child lo (some d.key)) ∧ KidsOk S s level d.key hi (d :: cs) := by
  simp [KidsOk, spans, Under]

/-- The key of the first cell does not matter. -/
theorem kidsOk_first {c c' : Cell} {cs : List Cell} (h : c'.child = c.child) : KidsOk S s level lo hi (c :: cs) ↔ KidsOk S s level lo hi (c' :: cs) := by
  cases cs <;> simp only [kidsOk_one, kidsOk_cons, h]

/-- Cells can be split before each of them. -/
theorem kidsOk_append {as bs : List Cell} {c : Cell} (hne : as ≠ []) :
    KidsOk S s level lo hi (as ++ c :: bs) ↔ KidsOk S s level lo (some c.key) as ∧ KidsOk S s level c.key hi (c :: bs) := by
  fun_induction spans lo hi as with
  | case1 => contradiction
  | case2 => simp [kidsOk_one, kidsOk_cons, Under]
  | case3 lo a a' as ih => simp only [List.cons_append, kidsOk_cons, and_assoc] at ih ⊢; rw [ih (by simp)]

/-- From which key on the keys are below a cell that has the cells `as` before it. -/
def loAt (lo : Bytes) (as : List Cell) (c : Cell) : Bytes := if as = [] then lo else c.key

/-- Before which key they are if it has the cells `bs` behind it. -/
def hiAt (hi : Option Bytes) (bs : List Cell) : Option Bytes := match bs with
  | [] => hi
  | d :: _ => some d.key

/-- What holds of cells side by side is what holds of one of them, of those before it, and of those behind it. -/
theorem kidsOk_middle {as bs : List Cell} {c : Cell} : KidsOk S s level lo hi (as ++ c :: bs) ↔
    KidsOk S s level lo (some c.key) as ∧ (Under (hiAt hi bs) (loAt lo as c) ∧ TreeOk S s level c.child (loAt lo as c) (hiAt hi bs)) ∧
      ∀ d ∈ bs.head?, KidsOk S s level d.key hi bs := by
  have first {lo : Bytes} : KidsOk S s level lo hi (c :: bs) ↔
      (Under (hiAt hi bs) lo ∧ TreeOk S s level c.child lo (hiAt hi bs)) ∧ ∀ d ∈ bs.head?, KidsOk S s level d.key hi bs := by
    cases bs <;> simp [kidsOk_one, kidsOk_cons, hiAt, Under]
  by_cases hne : as = []
  · simp [hne, first, loAt]
  · rw [kidsOk_append hne, first, loAt, ite_eq_right hne]

private theorem Under.mono {a b : Bytes} (h : Under hi b) (hab : a ≤ b) : Under hi a := fun k e => Std.lt_of_le_of_lt hab (h k e)

private theorem not_under : ¬ Under hi key ↔ ∃ k, hi = some k ∧ k ≤ key := by cases hi <;> simp [Under]

/-- If there is a cell, the bounds are in order. -/
private theorem KidsOk.under {cs : List Cell} (h : KidsOk S s level lo hi cs) (hne : cs ≠ []) : Under hi lo := by
  fun_induction spans lo hi cs with
  | case1 => contradiction
  | case2 => exact (kidsOk_one.1 h).1
  | case3 lo c d cs ih => have h := kidsOk_cons.1 h; exact (ih h.2 (by simp)).mono (Std.le_of_lt h.1.1)

/-- The bounds of what is below the cells of a page are inside of its own, and they are in order. -/
theorem KidsOk.bounds {as bs : List Cell} {c : Cell} (h : KidsOk S s level lo hi (as ++ c :: bs)) :
    lo ≤ loAt lo as c ∧ Under (hiAt hi bs) (loAt lo as c) ∧ (∀ k, Under (hiAt hi bs) k → Under hi k) ∧
      TreeOk S s level c.child (loAt lo as c) (hiAt hi bs) := by
  have ⟨ha, hc, hb⟩ := kidsOk_middle.1 h
  refine ⟨?_, hc.1, fun k hk => ?_, hc.2⟩
  · unfold loAt
    split
    · exact Std.le_refl _
    · next hne => exact Std.le_of_lt (ha.under hne _ rfl)
  · cases bs with
    | nil => exact hk
    | cons d bs => exact ((hb d rfl).under (by simp)).mono (Std.le_of_lt (hk _ rfl))

theorem KidsOk.sorted {cs : List Cell} (h : KidsOk S s level lo hi cs) :
    (cs.drop 1).Pairwise (fun a b => a.key < b.key) ∧ (∀ c ∈ cs.drop 1, lo < c.key ∧ Under hi c.key) := by
  fun_induction spans lo hi cs with
  | case1 | case2 => simp
  | case3 lo c d cs ih =>
    have h := kidsOk_cons.1 h
    have ih := ih h.2
    simp only [List.drop_succ_cons, List.drop_zero, List.pairwise_cons, List.forall_mem_cons] at ih ⊢
    exact ⟨⟨fun b hb => (ih.2 b hb).1, ih.1⟩, ⟨h.1.1, h.2.under (by simp)⟩, fun b hb => ⟨Std.lt_trans h.1.1 (ih.2 b hb).1, (ih.2 b hb).2⟩⟩

/-- The cell for a key is the last one that `search` counts from the second one on. -/
theorem cellFor_eq {as bs : List Cell} {c : Cell} (h : KidsOk S s level lo hi (as ++ c :: bs)) (hlo : as ≠ [] → c.key ≤ key) (hhi : ∀ d ∈ bs, key < d.key) :
    cellFor key (as ++ c :: bs) = c := by
  have first : cellFor key (c :: bs) = c := by cases bs <;> simp_all [cellFor]
  fun_induction spans lo hi as with
  | case1 => exact first
  | case2 => simp [cellFor, first, Std.not_lt.2 (hlo (by simp))]
  | case3 lo a a' as ih =>
    have h := (kidsOk_cons.1 h).2
    have hc := hlo (by simp)
    have : ¬key < a'.key := Std.not_lt.2 (Std.le_of_lt (Std.lt_of_lt_of_le (h.sorted.2 c (by simp)).1 hc))
    simpa [cellFor, this] using ih h fun _ => hc

theorem KidsOk.split_cellFor {cs : List Cell} (h : KidsOk S s level lo hi cs) (hne : cs ≠ []) (hlo : lo ≤ key) (hhi : Under hi key) :
    ∃ as c bs, cs = as ++ c :: bs ∧ cellFor key cs = c ∧ loAt lo as c ≤ key ∧ Under (hiAt hi bs) key := by
  fun_induction cellFor key cs generalizing lo with
  | case1 => contradiction
  | case2 c => exact ⟨[], c, [], rfl, rfl, hlo, hhi⟩
  | case3 c d cs hd => exact ⟨[], c, d :: cs, rfl, rfl, hlo, by simpa [hiAt, Under]⟩
  | case4 c d cs hd ih =>
    have ⟨as, c', bs, hcs, hc, hlo', hhi'⟩ := ih (kidsOk_cons.1 h).2 (by simp) (Std.not_lt.1 hd)
    refine ⟨c :: as, c', bs, by rw [hcs]; rfl, hc, ?_, hhi'⟩
    cases as <;> simp_all [loAt]

/-! ## The keys of a tree are within its bounds, and in order -/

theorem TreeOk.bounds (h : TreeOk S s level page lo hi) : ∀ e ∈ entriesOf S s level page, lo ≤ e.1 ∧ Under hi e.1 := by
  induction level generalizing page lo hi with
  | zero => exact List.forall_mem_map.2 fun c hc => ⟨h.lo c hc, h.hi c hc⟩
  | succ level ih =>
    refine List.forall_mem_flatMap.2 fun c hc e he => ?_
    have ⟨as, bs, hcs⟩ := List.append_of_mem hc
    have ⟨hlo, _, hhi, hk⟩ := KidsOk.bounds (hcs ▸ h.2)
    exact ⟨Std.le_trans hlo (ih hk e he).1, hhi _ (ih hk e he).2⟩

/-- The same for what is below some cells side by side. -/
private theorem KidsOk.keys {cs : List Cell} (h : KidsOk S s level lo hi cs) :
    ∀ e ∈ cs.flatMap fun c => entriesOf S s level c.child, lo ≤ e.1 ∧ Under hi e.1 := by
  refine List.forall_mem_flatMap.2 fun c hc e he => ?_
  have ⟨as, bs, hcs⟩ := List.append_of_mem hc
  have ⟨hlo, _, hhi, hk⟩ := (hcs ▸ h).bounds
  exact ⟨Std.le_trans hlo (hk.bounds e he).1, hhi _ (hk.bounds e he).2⟩

theorem TreeOk.sorted (h : TreeOk S s level page lo hi) : Sorted (entriesOf S s level page) := by
  induction level generalizing page lo hi with
  | zero => exact List.pairwise_map.2 h.sorted
  | succ level ih =>
    replace h : KidsOk S s level lo hi (cellsOf (s.page page)) := h.2
    rw [entriesOf]
    generalize cellsOf (s.page page) = cs at h ⊢
    fun_induction spans lo hi cs with
    | case1 => exact .nil
    | case2 => simpa using ih (kidsOk_one.1 h).2
    | case3 lo c d cs ih' =>
      have h := kidsOk_cons.1 h
      exact List.pairwise_append.2 ⟨ih h.1.2, ih' h.2, fun x hx y hy => Std.lt_of_lt_of_le ((h.1.2.bounds x hx).2 _ rfl) (h.2.keys y hy).1⟩

private theorem length_flatMap_le {α β γ : Type} {f : α → List β} {g : α → List γ} {n : Nat} {l : List α} (h : ∀ a ∈ l, (f a).length ≤ n * (g a).length) :
    (l.flatMap f).length ≤ n * (l.flatMap g).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    simp only [List.flatMap_cons, List.length_append, Nat.mul_add]
    exact Nat.add_le_add h.1 (ih h.2)

/-- A tree has no more entries than its pages have room for. -/
theorem TreeOk.length_le [PageSize S] (h : TreeOk S s level page lo hi) : (entriesOf S s level page).length ≤ 32768 * (pagesOf S s level page).length := by
  induction level generalizing page lo hi with
  | zero =>
    have := h.node.layout.fits
    have := PageSize.le (S := S)
    simp only [entriesOf, pagesOf, List.length_map, List.length_cons]
    omega
  | succ level ih =>
    have := length_flatMap_le fun c hc => have ⟨_, _, hk⟩ := KidsOk.tree h.2 hc; ih hk
    simp only [entriesOf, pagesOf, List.length_cons]
    omega

/-! ## Parts can be replaced -/

/-- The tree below a cell can be replaced by another one, if this has the same bounds. The other pages, which are `page` and `others`, stay as they are. -/
theorem TreeOk.child {as bs : List Cell} {c : Cell} (h : TreeOk S s (level + 1) page lo hi) (hcs : cellsOf (s.page page) = as ++ c :: bs) :
    Under (hiAt hi bs) (loAt lo as c) ∧ TreeOk S s level c.child (loAt lo as c) (hiAt hi bs) ∧
    ∃ others, (pagesOf S s (level + 1) page).Perm (pagesOf S s level c.child ++ page :: others) ∧
      ∀ s' : Mem, (∀ q ∈ page :: others, s'.page q = s.page q) → TreeOk S s' level c.child (loAt lo as c) (hiAt hi bs) →
        TreeOk S s' (level + 1) page lo hi ∧
        entriesOf S s' (level + 1) page =
          as.flatMap (fun d => entriesOf S s level d.child) ++ (entriesOf S s' level c.child ++ bs.flatMap fun d => entriesOf S s level d.child) ∧
        leavesOf s' (level + 1) page =
          as.flatMap (fun d => leavesOf s level d.child) ++ (leavesOf s' level c.child ++ bs.flatMap fun d => leavesOf s level d.child) ∧
        (pagesOf S s' (level + 1) page).Perm (pagesOf S s' level c.child ++ page :: others) := by
  have ⟨ha, hc, hb⟩ := kidsOk_middle.1 (hcs ▸ h.2)
  have perm (as' bs' cs' : List Nat) : (page :: (as' ++ (cs' ++ bs'))).Perm (cs' ++ page :: (as' ++ bs')) :=
    ((List.perm_append_comm_assoc as' cs' bs').cons page).trans List.perm_middle.symm
  refine ⟨hc.1, hc.2, as.flatMap (fun d => pagesOf S s level d.child) ++ bs.flatMap fun d => pagesOf S s level d.child, ?_, fun s' hp ht => ?_⟩
  · simp only [pagesOf, hcs, List.flatMap_append, List.flatMap_cons, perm]
  · simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_flatMap] at hp
    have ⟨hpage, hpa, hpb⟩ := hp
    have hcs' : cellsOf (s'.page page) = as ++ c :: bs := hpage ▸ hcs
    have hk : KidsOk S s' level lo hi (as ++ c :: bs) :=
      kidsOk_middle.2 ⟨ha.congr fun d hd => .of_pages (hpa d hd), ⟨hc.1, ht⟩, fun d hd => (hb d hd).congr fun d hd => .of_pages (hpb d hd)⟩
    simp only [entriesOf, leavesOf, pagesOf, hcs', List.flatMap_append, List.flatMap_cons]
    refine ⟨⟨hpage ▸ h.1, hcs' ▸ hk⟩, ?_, ?_, ?_⟩
    · rw [flatMap_congr fun d hd => entriesOf_congr (hpa d hd), flatMap_congr fun d hd => entriesOf_congr (hpb d hd)]
    · rw [flatMap_congr fun d hd => leavesOf_congr (hpa d hd), flatMap_congr fun d hd => leavesOf_congr (hpb d hd)]
    · rw [flatMap_congr fun d hd => pagesOf_congr (hpa d hd), flatMap_congr fun d hd => pagesOf_congr (hpb d hd)]
      exact perm ..

/-- `TreeOk.leaf`, and that the bounds of the leaf are within those of the tree, which the induction needs. What the entries, leaves and pages are in `s` is
left out here, since it is what this says of `s' = s`. -/
private theorem TreeOk.leaf_within (h : TreeOk S s level page lo hi) (hlo : lo ≤ key) (hhi : Under hi key) :
    ∃ lo' hi' before behind before' behind' rest,
      (lo ≤ lo' ∧ ∀ k, Under hi' k → Under hi k) ∧ lo' ≤ key ∧ Under hi' key ∧ (0 < level → page ∈ rest) ∧
      LeafOk S s (leafOf s key level page) lo' hi' ∧
      (∀ e ∈ before, e.1 < lo') ∧ (∀ e ∈ behind, ∃ k, hi' = some k ∧ k ≤ e.1) ∧
      ∀ s' : Mem, (∀ q ∈ rest, s'.page q = s.page q) → LeafOk S s' (leafOf s key level page) lo' hi' →
        TreeOk S s' level page lo hi ∧ leafOf s' key level page = leafOf s key level page ∧
        entriesOf S s' level page = before ++ (entriesOf S s' 0 (leafOf s key level page) ++ behind) ∧
        leavesOf s' level page = before' ++ (leavesOf s' 0 (leafOf s key level page) ++ behind') ∧
        (pagesOf S s' level page).Perm (pagesOf S s' 0 (leafOf s key level page) ++ rest) := by
  induction level generalizing page lo hi with
  | zero =>
    exact ⟨lo, hi, [], [], [], [], [], ⟨Std.le_refl _, fun _ => id⟩, hlo, hhi, by simp, h, by simp, by simp,
      fun s' _ h' => ⟨h', rfl, by simp [leafOf], by simp [leafOf], by simp [leafOf]⟩⟩
  | succ level ih =>
    have ⟨as, c, bs, hcs, hc, hlo, hhi⟩ := KidsOk.split_cellFor h.2 h.1.nonempty hlo hhi
    have hl {s' : Mem} (e : s'.page page = s.page page) : leafOf s' key (level + 1) page = leafOf s' key level c.child := by simp only [leafOf, e, hc]
    have hk : KidsOk S s level lo hi (as ++ c :: bs) := hcs ▸ h.2
    have ⟨hlo₁, _, hhi₁, _⟩ := hk.bounds
    have ⟨ha, _, hb⟩ := kidsOk_middle.1 hk
    have ⟨_, ht, others, _, hr⟩ := h.child hcs
    have ⟨lo', hi', before, behind, before', behind', rest, hin, hlo₂, hhi₂, _, hleaf, hbefore, hbehind, hr'⟩ := ih ht hlo hhi
    rw [hl rfl]
    refine ⟨lo', hi', as.flatMap (fun d => entriesOf S s level d.child) ++ before, behind ++ bs.flatMap fun d => entriesOf S s level d.child,
      as.flatMap (fun d => leavesOf s level d.child) ++ before', behind' ++ bs.flatMap fun d => leavesOf s level d.child, rest ++ page :: others,
      ⟨Std.le_trans hlo₁ hin.1, fun k hk => hhi₁ k (hin.2 k hk)⟩, hlo₂, hhi₂, fun _ => by simp, hleaf, ?_, ?_, fun s' hp hleaf' => ?_⟩
    · refine List.forall_mem_append.2 ⟨fun e he => ?_, hbefore⟩
      have hne : as ≠ [] := by rintro rfl; simp at he
      have : loAt lo as c = c.key := by simp [loAt, hne]
      exact Std.lt_of_lt_of_le ((ha.keys e he).2 _ rfl) (this ▸ hin.1)
    · refine List.forall_mem_append.2 ⟨hbehind, fun e he => not_under.1 fun hu => ?_⟩
      cases bs with
      | nil => simp at he
      | cons d bs => exact Std.not_lt.2 ((hb d rfl).keys e he).1 (hin.2 _ hu _ rfl)
    · have ⟨ht', hl', he', hleaves', hp'⟩ := hr' s' (fun q hq => hp q (List.mem_append_left _ hq)) hleaf'
      have ⟨ht'', he'', hleaves'', hp''⟩ := hr s' (fun q hq => hp q (List.mem_append_right _ hq)) ht'
      refine ⟨ht'', by rw [hl (hp page (by simp)), hl'], by simp only [he'', he', List.append_assoc], by simp only [hleaves'', hleaves', List.append_assoc], ?_⟩
      simpa only [List.append_assoc] using hp''.trans (hp'.append_right _)

/-- The leaf for a key can be replaced by another one with the same bounds. The other pages, which are `rest`, stay as they are. -/
theorem TreeOk.leaf (h : TreeOk S s level page lo hi) (hlo : lo ≤ key) (hhi : Under hi key) :
    ∃ lo' hi' before behind before' behind' rest,
      lo' ≤ key ∧ Under hi' key ∧ (0 < level → page ∈ rest) ∧
      LeafOk S s (leafOf s key level page) lo' hi' ∧
      entriesOf S s level page = before ++ (entriesOf S s 0 (leafOf s key level page) ++ behind) ∧
      (∀ e ∈ before, e.1 < lo') ∧ (∀ e ∈ behind, ∃ k, hi' = some k ∧ k ≤ e.1) ∧
      leavesOf s level page = before' ++ (leavesOf s 0 (leafOf s key level page) ++ behind') ∧
      (pagesOf S s level page).Perm (pagesOf S s 0 (leafOf s key level page) ++ rest) ∧
      ∀ s' : Mem, (∀ q ∈ rest, s'.page q = s.page q) → LeafOk S s' (leafOf s key level page) lo' hi' →
        TreeOk S s' level page lo hi ∧ leafOf s' key level page = leafOf s key level page ∧
        entriesOf S s' level page = before ++ (entriesOf S s' 0 (leafOf s key level page) ++ behind) ∧
        leavesOf s' level page = before' ++ (leavesOf s' 0 (leafOf s key level page) ++ behind') ∧
        (pagesOf S s' level page).Perm (pagesOf S s' 0 (leafOf s key level page) ++ rest) := by
  have ⟨lo', hi', before, behind, before', behind', rest, _, hlo', hhi', hpage, hleaf, hbefore, hbehind, hr⟩ := h.leaf_within hlo hhi
  have ⟨_, _, he, hleaves, hp⟩ := hr s (fun _ _ => rfl) hleaf
  exact ⟨lo', hi', before, behind, before', behind', rest, hlo', hhi', hpage, hleaf, he, hbefore, hbehind, hleaves, hp, hr⟩

end IC.StableTree

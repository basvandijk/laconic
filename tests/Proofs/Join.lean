/-
Pages are joined, and a tree gets fewer levels. None of this changes the entries.
-/
import Proofs.Divide

namespace IC.StableTree

/-! ## The cells of a page of any level

A leaf and a page above the leaves say the same things of their cells, in these words: which entries and which pages belong to a cell, and what has
to hold of all of them. So what happens when cells move to another page has to be shown only once. `s` is the memory before, and `t` the one after. -/

section
variable {S : Nat} {s t : Mem} {page level : Nat} {lo : Bytes} {hi : Option Bytes}

/-- The entries that a cell stands for, in a page with this level. -/
private def entriesAt (S : Nat) (s : Mem) : (level : Nat) → Cell → List (Bytes × Bytes)
  | 0, c => [(c.key, c.content S s)]
  | level + 1, c => entriesOf S s level c.child

/-- The pages that belong to a cell, in a page with this level. -/
private def pagesAt (S : Nat) (s : Mem) : (level : Nat) → Cell → List Nat
  | 0, c => c.pages S s
  | level + 1, c => pagesOf S s level c.child

/-- What has to hold of the cells of a page with this level. -/
private def CellsOk (S : Nat) (s : Mem) : (level : Nat) → (lo : Bytes) → (hi : Option Bytes) → List Cell → Prop
  | 0, lo, hi, cs => cs.Pairwise (fun a b => a.key < b.key) ∧ ∀ c ∈ cs, lo ≤ c.key ∧ Under hi c.key ∧ EntryOk S s c
  | level + 1, lo, hi, cs => cs ≠ [] ∧ (∀ c ∈ cs, c.key.length ≤ S / 8 ∧ c.value.length = 8 ∧ c.isOutside = false) ∧ KidsOk S s level lo hi cs

private theorem entriesOf_entriesAt : entriesOf S s level page = (cellsOf (s.page page)).flatMap (entriesAt S s level) := by
  cases level
  · exact List.map_eq_flatMap
  · rfl

private theorem pagesOf_pagesAt : pagesOf S s level page = page :: (cellsOf (s.page page)).flatMap (pagesAt S s level) := by cases level <;> rfl

private theorem treeOk_cells : TreeOk S s level page lo hi ↔
    NodeOk S (s.page page) ∧ levelOf (s.page page) = level ∧ CellsOk S s level lo hi (cellsOf (s.page page)) := by
  cases level
  · exact ⟨fun (h : LeafOk ..) => ⟨h.node, h.level, h.sorted, fun c hc => ⟨h.lo c hc, h.hi c hc, h.entry c hc⟩⟩,
      fun ⟨n, l, s, h⟩ => ⟨n, l, s, fun c hc => (h c hc).1, fun c hc => (h c hc).2.1, fun c hc => (h c hc).2.2⟩⟩
  · exact ⟨fun ⟨h, k⟩ => ⟨h.node, h.level, h.nonempty, fun c hc => ⟨h.key c hc, h.value c hc⟩, k⟩,
      fun ⟨n, l, e, h, k⟩ => ⟨⟨n, l, e, fun c hc => (h c hc).1, fun c hc => (h c hc).2⟩, k⟩⟩

/-! Only the pages that belong to cells matter for them. -/

private theorem flatMap_pagesAt_congr {cs : List Cell} (hs : ∀ q ∈ cs.flatMap (pagesAt S s level), t.page q = s.page q) :
    cs.flatMap (pagesAt S t level) = cs.flatMap (pagesAt S s level) :=
  congrArg List.flatten <| List.map_congr_left fun c hc => by
    have hs q (hq : q ∈ pagesAt S s level c) := hs q (List.mem_flatMap_of_mem hc hq)
    cases level
    · exact Cell.pages_congr hs
    · exact pagesOf_congr hs

private theorem flatMap_entriesAt_congr {cs : List Cell} (hs : ∀ q ∈ cs.flatMap (pagesAt S s level), t.page q = s.page q) :
    cs.flatMap (entriesAt S t level) = cs.flatMap (entriesAt S s level) :=
  congrArg List.flatten <| List.map_congr_left fun c hc => by
    have hs q (hq : q ∈ pagesAt S s level c) := hs q (List.mem_flatMap_of_mem hc hq)
    cases level
    · simp only [entriesAt, Cell.content_congr hs]
    · exact entriesOf_congr hs

private theorem mem_of_mem_spans {cs : List Cell} : ∀ x ∈ spans lo hi cs, x.2.1 ∈ cs := by
  fun_induction spans lo hi cs <;> grind

private theorem KidsOk.of_pages {cs : List Cell} (h : KidsOk S s level lo hi cs) (hs : ∀ q ∈ cs.flatMap (pagesAt S s (level + 1)), t.page q = s.page q) :
    KidsOk S t level lo hi cs :=
  fun x hx => ⟨(h x hx).1, (h x hx).2.congr fun q hq => hs q (List.mem_flatMap_of_mem (mem_of_mem_spans x hx) hq)⟩

private theorem CellsOk.of_pages {cs : List Cell} (h : CellsOk S s level lo hi cs) (hs : ∀ q ∈ cs.flatMap (pagesAt S s level), t.page q = s.page q) :
    CellsOk S t level lo hi cs := by
  cases level
  · refine ⟨h.1, fun c hc => ?_⟩
    have ⟨hlo, hhi, he⟩ := h.2 c hc
    have hc := Cell.pages_congr fun q hq => hs q (List.mem_flatMap_of_mem hc hq)
    exact ⟨hlo, hhi, he.key, he.small, by simpa only [Cell.OutsideOk, hc] using he.outside, he.large⟩
  · exact ⟨h.1, h.2.1, h.2.2.of_pages hs⟩

/-! ## Cells side by side -/

/-- Cells side by side, seen from one of them: what holds of those before it, of what is below it, and of those behind it. -/
private theorem kidsOk_around {as bs : List Cell} {c : Cell} : KidsOk S s level lo hi (as ++ c :: bs) ↔
    KidsOk S s level lo (some c.key) as ∧ (Under (hiAt hi bs) (loAt lo as c) ∧ TreeOk S s level c.child (loAt lo as c) (hiAt hi bs)) ∧
      ∀ d ds, bs = d :: ds → KidsOk S s level d.key hi bs := by
  have h (lo : Bytes) : KidsOk S s level lo hi (c :: bs) ↔ (Under (hiAt hi bs) lo ∧ TreeOk S s level c.child lo (hiAt hi bs)) ∧
      ∀ d ds, bs = d :: ds → KidsOk S s level d.key hi bs := by
    cases bs with
    | nil => simp [kidsOk_one, hiAt]
    | cons d bs => simp [kidsOk_cons, hiAt, Under]
  by_cases hne : as = []
  · subst hne; simp [h, loAt]
  · rw [kidsOk_append hne, h]; simp [loAt, hne]

/-- The cells of a page on the right, as the page on the left gets them. Above the leaves, the first key did not matter until now. -/
private def withFirst (key : Bytes) : (level : Nat) → List Cell → List Cell
  | _ + 1, c :: cs => { c with key } :: cs
  | _, cs => cs

private theorem flatMap_withFirst {key : Bytes} {cs : List Cell} :
    (withFirst key level cs).flatMap (pagesAt S s level) = cs.flatMap (pagesAt S s level) ∧
      (withFirst key level cs).flatMap (entriesAt S s level) = cs.flatMap (entriesAt S s level) := by
  cases level <;> cases cs <;> exact ⟨rfl, rfl⟩

private theorem taken_withFirst {key : Bytes} {cs : List Cell} : taken (withFirst key level cs) ≤ taken cs + if level = 0 then 0 else key.length := by
  cases level <;> cases cs <;> simp [withFirst, taken, Cell.size] <;> omega

/-- The cells of two pages side by side are good ones for one page. The second page has the keys from `mid` on. -/
private theorem CellsOk.append {mid : Bytes} {cs ds : List Cell} (h : CellsOk S s level lo (some mid) cs) (h' : CellsOk S s level mid hi ds)
    (hlo : lo < mid) (hhi : Under hi mid) (hmid : mid.length ≤ S / 8) : CellsOk S s level lo hi (cs ++ withFirst mid level ds) := by
  cases level with
  | zero =>
    have hcs c (hc : c ∈ cs) : c.key < mid := (h.2 c hc).2.1 mid rfl
    have hds d (hd : d ∈ ds) : mid ≤ d.key := (h'.2 d hd).1
    refine ⟨List.pairwise_append.2 ⟨h.1, h'.1, fun a ha b hb => ?_⟩, fun c hc => ?_⟩
    · exact Std.lt_of_lt_of_le (hcs a ha) (hds b hb)
    · rcases List.mem_append.1 hc with hc | hc
      · exact ⟨(h.2 c hc).1, fun k hk => Std.lt_trans (hcs c hc) (hhi k hk), (h.2 c hc).2.2⟩
      · exact ⟨Std.le_of_lt (Std.lt_of_lt_of_le hlo (hds c hc)), (h'.2 c hc).2⟩
  | succ level =>
    cases ds with
    | nil => exact absurd rfl h'.1
    | cons d ds =>
      refine ⟨by simp [withFirst], fun c hc => ?_, (kidsOk_append h.1).2 ⟨h.2.2, (kidsOk_first (by rfl)).1 h'.2.2⟩⟩
      simp only [withFirst, List.mem_append, List.mem_cons] at hc
      rcases hc with hc | rfl | hc
      · exact h.2.1 c hc
      · exact ⟨hmid, (h'.2.1 d (by simp)).2⟩
      · exact h'.2.1 c (by simp [hc])

/-! ## Trees with one page less -/

/-- Of two pages side by side, the first one has got the cells of both, and the page above them has lost the cell of the second one. So the tree does not
have that page any more, and all else holds as before. -/
private theorem TreeOk.joined {as bs : List Cell} {c d : Cell} (h : TreeOk S s (level + 1) page lo hi) (hn : (pagesOf S s (level + 1) page).Nodup)
    (hcs : cellsOf (s.page page) = as ++ c :: d :: bs) (hs : ∀ q, q ≠ page → q ≠ c.child → t.page q = s.page q)
    (hpage : NodeOk S (t.page page) ∧ cellsOf (t.page page) = as ++ c :: bs ∧ levelOf (t.page page) = levelOf (s.page page))
    (hleft : NodeOk S (t.page c.child) ∧ cellsOf (t.page c.child) = cellsOf (s.page c.child) ++ withFirst d.key level (cellsOf (s.page d.child)) ∧
      levelOf (t.page c.child) = levelOf (s.page c.child)) :
    TreeOk S t (level + 1) page lo hi ∧ entriesOf S t (level + 1) page = entriesOf S s (level + 1) page ∧
      (pagesOf S s (level + 1) page).Perm (d.child :: pagesOf S t (level + 1) page) := by
  have ⟨hv, hcs', hl⟩ := hpage
  have ⟨hv', hds, hl'⟩ := hleft
  have ⟨_, hlevel, _, hin, hk⟩ := treeOk_cells.1 h
  have ⟨hA, ⟨hlo, hc⟩, hk⟩ := kidsOk_around.1 (hcs ▸ hk)
  have ⟨_, ⟨hhi, hd⟩, hB⟩ := kidsOk_around (as := []).1 (hk d bs rfl)
  have ⟨_, hlc, hc⟩ := treeOk_cells.1 hc
  have ⟨_, _, hd⟩ := treeOk_cells.1 hd
  -- None of these comes twice, so what belongs to the cells of any of these pages is not in a page that has changed.
  have hpages : pagesOf S s (level + 1) page = page :: (as.flatMap (pagesAt S s (level + 1)) ++
      (c.child :: (cellsOf (s.page c.child)).flatMap (pagesAt S s level) ++
        (d.child :: (cellsOf (s.page d.child)).flatMap (pagesAt S s level) ++ bs.flatMap (pagesAt S s (level + 1))))) := by
    rw [pagesOf_pagesAt, hcs]
    simp only [List.flatMap_append, List.flatMap_cons, pagesAt, ← pagesOf_pagesAt]
  rw [hpages] at hn ⊢
  have hA' : ∀ q ∈ as.flatMap (pagesAt S s (level + 1)), t.page q = s.page q := fun q hq => hs q (by grind) (by grind)
  have hB' : ∀ q ∈ bs.flatMap (pagesAt S s (level + 1)), t.page q = s.page q := fun q hq => hs q (by grind) (by grind)
  have hC : ∀ q ∈ (cellsOf (t.page c.child)).flatMap (pagesAt S s level), t.page q = s.page q := by
    rw [hds, List.flatMap_append, flatMap_withFirst.1]
    exact fun q hq => hs q (by grind) (by grind)
  have hchild : TreeOk S t level c.child (loAt lo as c) (hiAt hi bs) :=
    treeOk_cells.2 ⟨hv', hl'.trans hlc, (hds ▸ hc.append hd (hlo _ rfl) hhi (hin d (by simp [hcs])).1 : CellsOk S s level _ _ _).of_pages hC⟩
  refine ⟨treeOk_cells.2 ⟨hv, hl.trans hlevel, hcs' ▸ ⟨by simp, fun e he => hin e (by rw [hcs]; grind), ?_⟩⟩, ?_, ?_⟩
  · exact kidsOk_around.2 ⟨hA.of_pages hA', ⟨fun k hk => Std.lt_trans (hlo _ rfl) (hhi k hk), hchild⟩, fun e es he => (hB e es he).of_pages hB'⟩
  · rw [entriesOf_entriesAt, entriesOf_entriesAt, hcs, hcs']
    simp only [List.flatMap_append, List.flatMap_cons, flatMap_entriesAt_congr hA', flatMap_entriesAt_congr hB']
    simp only [entriesAt, entriesOf_entriesAt (page := c.child), entriesOf_entriesAt (page := d.child), flatMap_entriesAt_congr hC]
    rw [hds, List.flatMap_append, flatMap_withFirst.2]
    simp only [List.append_assoc]
  · rw [pagesOf_pagesAt (s := t), hcs']
    simp only [List.flatMap_append, List.flatMap_cons, flatMap_pagesAt_congr hA', flatMap_pagesAt_congr hB']
    simp only [pagesAt, pagesOf_pagesAt (page := c.child), flatMap_pagesAt_congr hC]
    rw [hds, List.flatMap_append, flatMap_withFirst.1, List.perm_iff_count]
    intro q
    simp only [List.count_append, List.count_cons]
    omega

/-- The first page has got the cells of the only page below it. So the tree does not have that page any more, and all else holds as before. -/
private theorem TreeOk.lowered {c : Cell} (h : TreeOk S s (level + 1) page lo hi) (hn : (pagesOf S s (level + 1) page).Nodup)
    (hcs : cellsOf (s.page page) = [c]) (hs : ∀ q, q ≠ page → t.page q = s.page q)
    (hpage : NodeOk S (t.page page) ∧ cellsOf (t.page page) = cellsOf (s.page c.child) ∧ levelOf (t.page page) = levelOf (s.page c.child)) :
    TreeOk S t level page lo hi ∧ entriesOf S t level page = entriesOf S s (level + 1) page ∧
      (pagesOf S s (level + 1) page).Perm (c.child :: pagesOf S t level page) := by
  have ⟨hv, hcs', hl⟩ := hpage
  have ⟨_, _, _, _, hk⟩ := treeOk_cells.1 h
  have ⟨_, hlc, hc⟩ := treeOk_cells.1 (kidsOk_one.1 (hcs ▸ hk)).2
  have hpages : pagesOf S s (level + 1) page = page :: c.child :: (cellsOf (s.page c.child)).flatMap (pagesAt S s level) := by
    rw [pagesOf_pagesAt, hcs]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, pagesAt, ← pagesOf_pagesAt]
  rw [hpages] at hn ⊢
  have hC : ∀ q ∈ (cellsOf (s.page c.child)).flatMap (pagesAt S s level), t.page q = s.page q := fun q hq => hs q (by grind)
  refine ⟨treeOk_cells.2 ⟨hv, hl.trans hlc, hcs' ▸ hc.of_pages hC⟩, ?_, ?_⟩
  · rw [entriesOf_entriesAt, entriesOf_entriesAt, hcs, hcs', flatMap_entriesAt_congr hC]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, entriesAt, ← entriesOf_entriesAt]
  · rw [pagesOf_pagesAt (s := t), hcs', flatMap_pagesAt_congr hC]
    exact .swap ..

/-! ## Steps of the programs -/

/-- The start of a page is no part of its layout. -/
private theorem Layout.any_start {v v' : View} {used : Nat} {cs : List Cell} (h : Layout S v used cs) (hv : ∀ i, 16 ≤ i → v' i = v i) :
    Layout S v' used cs := by
  have := h.fits
  have hslot i : slotOf v' i = slotOf v i := View.short_congr fun j _ _ => hv j (by omega)
  refine ⟨h.fits, fun i hi => ?_, fun i hi => ?_, fun i j hi hj => ?_⟩ <;> simp only [hslot]
  · rw [← h.isAt i hi]
    have := h.inside i hi
    exact cellAt_congr fun j _ _ => hv j (by omega)
  · exact h.inside i hi
  · exact h.apart i j hi hj

/-- Cells have been written behind those of a page, and now its start says so. -/
private theorem NodeOk.appended {v w u : View} {ds : List Cell} {n used : Nat} (hv : NodeOk S v) (hS : S ≤ 65536)
    (hw : Layout S w used (cellsOf v ++ ds)) (hs : ∀ j < 16, w j = v j) (hn : n = countOf v + ds.length) (hused : used = usedOf v + sizes ds)
    (hu : u = (w.patch 2 (shortBytes n)).patch 4 (shortBytes used)) :
    NodeOk S u ∧ cellsOf u = cellsOf v ++ ds ∧ levelOf u = levelOf v := by
  have hfits := hw.fits
  simp only [List.length_append, length_cellsOf] at hfits
  have hcount : countOf u = n := by subst hu; read_patches
  have hused' : usedOf u = used := by subst hu; read_patches
  have hgarbage : garbageOf u = garbageOf v := by subst hu; read_patches; exact View.short_congr fun i _ _ => hs i (by omega)
  have hlevel : levelOf u = levelOf v := by subst hu; read_patches; exact View.short_congr fun i _ _ => hs i (by omega)
  have hl : Layout S u used (cellsOf v ++ ds) := hw.any_start fun i hi => by
    subst hu; rw [View.patch_of_ge (by apart), View.patch_of_ge (by apart)]
  have hcs := hl.cellsOf_eq (by simp; omega)
  refine ⟨⟨by rw [hcs, hused']; exact hl, ?_⟩, hcs, hlevel⟩
  have := hv.used
  rw [hcs, sizes_append]; omega

private theorem holds_withFirst {cells : Array ByteArray} {cs : List Cell} {key : ByteArray} (h : Holds cells cs) (hk : key.size < 65536) :
    Holds (cells.modify 0 (withKey key)) (withFirst key.list (level + 1) cs) := by
  have ⟨hb, hf⟩ := h
  cases cs with
  | nil => exact ⟨by simp_all [withFirst], nofun⟩
  | cons c cs =>
    obtain ⟨b, bs, e⟩ := List.exists_cons_of_ne_nil (l := cells.toList) (by intro e; simp [e] at hb)
    simp only [e, List.map_cons, List.cons.injEq] at hb
    constructor
    · simp only [Array.toList_modify, e, List.modify_zero_cons, List.map_cons, withFirst, hb.2, withKey_list hb.1 (hf c (by simp))]
    · simp only [withFirst, List.mem_cons, forall_eq_or_imp] at hf ⊢
      exact ⟨⟨by simpa using hk, hf.1.value⟩, hf.2⟩

/-- What `join` does to the page on the left: this gets more cells behind its own. -/
private theorem appendCells_ok {α : Type} {p : Page} {n : Nat} {cells : Array ByteArray} {ds : List Cell} {y : Model S α} {Q : α → Mem → Prop}
    (hp : At s p n) (hS : 16 ≤ S) (hS' : S ≤ 65536) (hv : NodeOk S (s.page n)) (hd : Holds cells ds)
    (hr : taken (cellsOf (s.page n)) + taken ds ≤ S - 16)
    (h : ∀ v, NodeOk S v ∧ cellsOf v = cellsOf (s.page n) ++ ds ∧ levelOf v = levelOf (s.page n) → Post y (s.set n v) Q) :
    Post (do
      makeWay p (fillOf cells 0 cells.size)
      let count ← Memory.short p 2
      let used ← Memory.short p 4
      let used ← append p cells cells.size 0 count used
      Memory.setShort p 2 (count + cells.size)
      Memory.setShort p 4 used
      y) s Q := by
  have hsize := hd.size
  have hfill := fillOf_eq hd (first := 0) (last := cells.size) (by omega)
  rw [hsize, List.take_length, List.drop_zero, ← hsize] at hfill
  rw [hfill]
  refine .seq (makeWay_ok hp hS' hS hv hr) fun _ _ ⟨v, e, hv', hcs, hl, _, room⟩ => ?_
  rw [e]
  refine .step (short_eq (hp.set ..) (by omega)) ?_
  refine .step (short_eq (hp.set ..) (by omega)) ?_
  simp only [Mem.set_page]
  rw [← length_cellsOf v] at room ⊢
  simp only [taken] at room
  refine .seq (append_ok (ds := ds) (hp.set ..) hS' (by simpa using hv'.layout) (by simpa [List.take_of_length_le] using hd.bytes) hsize.symm hd.fits
    (by omega)) fun used _ ⟨w, e, hused, hw, hs⟩ => ?_
  rw [e]
  simp only [Mem.set_page] at hs
  refine .step (setShort_eq (hp.set .. |>.set ..) (by omega) (by omega)) ?_
  refine .step (setShort_eq (hp.set .. |>.set .. |>.set ..) (by omega) (by omega)) ?_
  simp only [Mem.set_set, Mem.set_page]
  generalize hu : View.patch _ 4 _ = u
  have ⟨hvu, hcu, hlu⟩ := hv'.appended hS' hw hs (by simp [hsize]) hused hu.symm
  exact h u ⟨hvu, by rw [hcu, hcs], by rw [hlu, hl]⟩

private theorem child_mem_pagesOf {c : Cell} (hc : c ∈ cellsOf (s.page page)) : c.child ∈ pagesOf S s (level + 1) page :=
  List.mem_cons_of_mem _ (List.mem_flatMap_of_mem hc mem_pagesOf)

private theorem sameTree_refl {rest : List Nat} (h : TreeOk S s level page lo hi) (ha : Accounts S s (pagesOf S s level page ++ rest)) :
    SameTree S s s level level page lo hi rest := ⟨h, rfl, ha, .refl s rest, rfl, rfl⟩

private theorem sameTree_trans {u : Mem} {level' level'' : Nat} {rest : List Nat} (h : SameTree S s t level level' page lo hi rest)
    (h' : SameTree S t u level' level'' page lo hi rest) : SameTree S s u level level'' page lo hi rest :=
  ⟨h'.tree, h'.entries.trans h.entries, h'.accounts, h.keeps.trans h'.keeps, h'.size.trans h.size, h'.first.trans h.first⟩

end

variable {S : Nat} [PageSize S] {s : Mem} {page level : Nat} {lo : Bytes} {hi : Option Bytes} {rest : List Nat} {key : ByteArray}

omit [PageSize S] in
/-- The page below a cell can be read, and it is another one. -/
private theorem below_ok {c : Cell} (h : TreeOk S s (level + 1) page lo hi) (ha : Accounts S s (pagesOf S s (level + 1) page ++ rest))
    (hc : c ∈ cellsOf (s.page page)) :
    NodeOk S (s.page c.child) ∧ c.child ≠ page ∧ ∃ q, (Memory.locate c.child : Model S Page) s = some (q, s) ∧ At s q c.child := by
  have ⟨as, bs, hcs⟩ := List.append_of_mem hc
  have ⟨_, _, _, _, hk⟩ := treeOk_cells.1 h
  have ⟨q, e, hq, _⟩ := locate_ok (S := S) (ha.lt (List.mem_append_left _ (child_mem_pagesOf hc))).2 ha.size_le
  refine ⟨(treeOk_cells.1 (kidsOk_around.1 (hcs ▸ hk)).2.1.2).1, fun e => ?_, q, e, hq⟩
  have : page ∈ (cellsOf (s.page page)).flatMap (pagesAt S s (level + 1)) := List.mem_flatMap_of_mem hc (e ▸ mem_pagesOf)
  have := pagesOf_pagesAt ▸ ha.nodup
  grind

/-- A tree has got another shape in the pages that it had, and does not have `q` any more, which is given back. -/
private theorem releaseOne_ok {t : Mem} {level' q : Nat} (ha : Accounts S s (pagesOf S s level page ++ rest)) (ht : t = { s with page := t.page })
    (hs : ∀ r, r ∉ pagesOf S s level page → t.page r = s.page r) (hw : (t.page page).word 8 = (s.page page).word 8)
    (h : TreeOk S t level' page lo hi ∧ entriesOf S t level' page = entriesOf S s level page ∧
      (pagesOf S s level page).Perm (q :: pagesOf S t level' page)) :
    Post (release (m := Model S) q q 1) t fun _ s' => SameTree S s s' level level' page lo hi rest ∧ freePages s' = freePages s + 1 ∧
      s'.page page = t.page page := by
  have ⟨htree, hentries, hpages⟩ := h
  have hsize : t.size = s.size := by rw [ht]
  have hat : Accounts S t (pagesOf S s level page ++ rest) := ha.change (fun r hr => hs r (by grind)) (by omega) (hsize ▸ ha.size_le)
  refine (release_ok (first := q) (n := 1) (used := pagesOf S t level' page ++ rest) (hat.perm (hpages.append_right rest)) rfl).mono
    fun _ s' ⟨ha', hk, hf, hs'⟩ => ?_
  have same r (hr : r ∈ pagesOf S t level' page) : s'.page r = t.page r := hk.page r (by grind)
  have hrest r (hr : r ∈ rest) : r ∉ pagesOf S s level page := by have := ha.nodup; grind
  have hzero : t.page 0 = s.page 0 := hs 0 fun h0 => (ha.lt (by grind)).1 rfl
  refine ⟨⟨htree.congr same, (entriesOf_congr same).trans hentries, pagesOf_congr same ▸ ha', ⟨fun r hr => ?_, ?_, by omega, ?_⟩, by omega, ?_⟩, ?_, ?_⟩
  · rw [hk.page r (by grind), hs r (hrest r hr)]
  · rw [hk.limit, ht]
  · rw [hk.moves, ht]
  · rw [same page mem_pagesOf, hw]
  · rw [hf]; simp only [freePages, hzero, hsize]
  · exact same page mem_pagesOf

/-! ## Pages are joined -/

/-- The pages below two cells that are side by side are joined. The first of them stays. -/
theorem join_ok {p : Page} {as bs : List Cell} {c d : Cell} (hp : At s p page) (h : TreeOk S s (level + 1) page lo hi)
    (ha : Accounts S s (pagesOf S s (level + 1) page ++ rest)) (hcs : cellsOf (s.page page) = as ++ c :: d :: bs)
    (hr : taken (cellsOf (s.page c.child)) + taken (cellsOf (s.page d.child)) + (if level = 0 then 0 else S / 8 + 14) ≤ S - 16) :
    Post (join (m := Model S) p as.length level) s fun _ s' => SameTree S s s' (level + 1) (level + 1) page lo hi rest ∧
      freePages s' = freePages s + 1 ∧ cellsOf (s'.page page) = as ++ c :: bs := by
  have hS := PageSize.ge (S := S)
  have hS' := PageSize.le (S := S)
  have ⟨hv, _, _, hin, _⟩ := treeOk_cells.1 h
  have ⟨hvl, hne, l, el, hl⟩ := below_ok h ha (c := c) (by simp [hcs])
  have ⟨hvr, _, r, er, hr'⟩ := below_ok h ha (c := d) (by simp [hcs])
  have ⟨hkey, hvalue, _⟩ := hin d (by simp [hcs])
  have hcs₂ : cellsOf (s.page page) = (as ++ [c]) ++ d :: bs := by simp [hcs]
  unfold join
  rw [show as.length + 1 = (as ++ [c]).length by simp]
  refine .step (childAt_behind hp hv hcs (hin c (by simp [hcs])).2.1) ?_
  refine .step (childAt_behind hp hv hcs₂ hvalue) ?_
  refine .step el ?_
  refine .step er ?_
  refine .seq (load_ok hr' hS' hvr) fun cells _ ⟨e, hcells⟩ => ?_
  rw [e]
  extract_lets go
  -- The cells of the second page are read. If it is no leaf, the first of them needs its key now, which the page above knows.
  suffices h : ∀ cells, Holds cells (withFirst d.key level (cellsOf (s.page d.child))) → Post (go cells) s _ by
    split
    · refine .step rfl (h _ ?_)
      subst level
      exact hcells
    · refine .step (keyAt_behind hp hv hcs₂) (.step rfl (h _ ?_))
      obtain ⟨level, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ‹_›
      simpa using holds_withFirst hcells (key := d.key.array) (by rw [← length_list, list_array]; omega)
  intro cells hcells
  have hroom := taken_withFirst (level := level) (key := d.key) (cs := cellsOf (s.page d.child))
  -- The first page gets them as `u`, the page above loses the cell of the second one as `v`, and nothing else has changed.
  refine appendCells_ok hl (by omega) hS' hvl hcells (by split at hr <;> split at hroom <;> omega) fun u hu => ?_
  have hpage : (s.set c.child u).page page = s.page page := Mem.set_page_of_ne hne.symm
  refine .seq (removeCell_ok (as := as ++ [c]) (hp.set ..) hS' (hpage ▸ hv) (hpage ▸ hcs₂)) fun _ _ ⟨v, e, hv', hcs', hl', hw⟩ => ?_
  rw [e]
  rw [hpage] at hl' hw
  have hleft : ((s.set c.child u).set page v).page c.child = u := by rw [Mem.set_page_of_ne hne, Mem.set_page]
  have hs q (h : q ≠ page) (h' : q ≠ c.child) : ((s.set c.child u).set page v).page q = s.page q := by
    rw [Mem.set_page_of_ne h, Mem.set_page_of_ne h']
  refine (releaseOne_ok ha rfl (fun q hq => hs q ?_ ?_) (by simpa using hw)
    (h.joined (List.nodup_append.1 ha.nodup).1 hcs hs (by simpa [hcs'] using ⟨hv', hl'⟩) (by rw [hleft]; exact hu))).mono
      fun _ s' ⟨h, hf, e⟩ => ⟨h, hf, by simp [e, hcs']⟩
  · rintro rfl; exact hq mem_pagesOf
  · rintro rfl; exact hq (child_mem_pagesOf (by simp [hcs]))

/-- What `isJoinable` says is enough for `join`. -/
theorem isJoinable_ok {p : Page} {as bs : List Cell} {c d : Cell} (hp : At s p page) (h : TreeOk S s (level + 1) page lo hi)
    (ha : Accounts S s (pagesOf S s (level + 1) page ++ rest)) (hcs : cellsOf (s.page page) = as ++ c :: d :: bs) :
    ∃ answer, isJoinable (m := Model S) p as.length level s = some (answer, s) ∧
      (answer = true → taken (cellsOf (s.page c.child)) + taken (cellsOf (s.page d.child)) + (if level = 0 then 0 else S / 8 + 14) ≤ S - 16) := by
  suffices Post (isJoinable (m := Model S) p as.length level) s fun answer s' => s' = s ∧
      (answer = true → taken (cellsOf (s.page c.child)) + taken (cellsOf (s.page d.child)) + (if level = 0 then 0 else S / 8 + 14) ≤ S - 16) by
    obtain ⟨answer, _, e, rfl, h⟩ := this
    exact ⟨answer, e, h⟩
  have hS := PageSize.ge (S := S)
  have ⟨hv, _, _, hin, _⟩ := treeOk_cells.1 h
  have ⟨hvl, _, l, el, hl⟩ := below_ok h ha (c := c) (by simp [hcs])
  have ⟨hvr, _, r, er, hr⟩ := below_ok h ha (c := d) (by simp [hcs])
  have hcs₂ : cellsOf (s.page page) = (as ++ [c]) ++ d :: bs := by simp [hcs]
  unfold isJoinable
  rw [show as.length + 1 = (as ++ [c]).length by simp]
  refine .step (childAt_behind hp hv hcs (hin c (by simp [hcs])).2.1) ?_
  refine .step (childAt_behind hp hv hcs₂ (hin d (by simp [hcs])).2.1) ?_
  refine .step el ?_
  refine .step er ?_
  refine .step (fill_eq hl (by omega) hvl) ?_
  refine .step (fill_eq hr (by omega) hvr) ?_
  refine .pure ⟨rfl, fun h => ?_⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [capacity, maxChildFill, Memory.pageSize] at h
  omega

/-! ## All levels -/

omit [PageSize S] in
/-- What `SameTree` says of the tree below a cell it says of the whole tree, too. -/
private theorem sameTree_below {as bs : List Cell} {c : Cell} (h : TreeOk S s (level + 1) page lo hi)
    (ha : Accounts S s (pagesOf S s (level + 1) page ++ rest)) (hcs : cellsOf (s.page page) = as ++ c :: bs) :
    ∃ lo' hi' rest', TreeOk S s level c.child lo' hi' ∧ Accounts S s (pagesOf S s level c.child ++ rest') ∧
      ∀ s', SameTree S s s' level level c.child lo' hi' rest' → SameTree S s s' (level + 1) (level + 1) page lo hi rest := by
  have ⟨_, hc, others, hpages, hsame⟩ := h.child hcs
  refine ⟨_, _, page :: others ++ rest, hc, ?_, fun s' h' => ?_⟩
  · rw [← List.append_assoc]
    exact ha.perm (hpages.append_right rest)
  · have ⟨htree, he, _, hpages'⟩ := hsame s' (fun q hq => h'.keeps.page q (List.mem_append_left _ hq)) h'.tree
    have ⟨_, he', _, _⟩ := hsame s (fun _ _ => rfl) hc
    refine ⟨htree, by rw [he, he', h'.entries], ?_, h'.keeps.mono fun q hq => List.mem_append_right _ hq, h'.size, ?_⟩
    · have := h'.accounts
      rw [← List.append_assoc] at this
      exact this.perm (hpages'.symm.append_right rest)
    · rw [h'.keeps.page page (by simp)]

/-- Two pages side by side are joined if they can be, and then those below them that have come together by this. -/
private theorem joinAt_ok {p : Page} {i : Nat} (hp : At s p page) (h : TreeOk S s (level + 1) page lo hi)
    (ha : Accounts S s (pagesOf S s (level + 1) page ++ rest)) :
    Post (joinAt (m := Model S) p i level) s fun _ s' =>
      SameTree S s s' (level + 1) (level + 1) page lo hi rest ∧ freePages s ≤ freePages s' := by
  induction level using Nat.strongRecOn generalizing s page lo hi rest p i with | _ level ih
  have hS := PageSize.ge (S := S)
  have ⟨hv, _, _, hin, _⟩ := treeOk_cells.1 h
  unfold joinAt
  refine .step (short_eq hp (by omega)) ?_
  split
  · rename_i hi
    obtain ⟨as, c, d, bs, hcs, rfl⟩ : ∃ as c d bs, cellsOf (s.page page) = as ++ c :: d :: bs ∧ as.length = i := by
      rw [← length_cellsOf] at hi
      have hcs := (List.take_append_drop i (cellsOf (s.page page))).symm
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hi] at hcs
      exact ⟨_, _, _, _, hcs, by rw [List.length_take]; omega⟩
    have ⟨answer, e, hr⟩ := isJoinable_ok hp h ha hcs
    refine .step e ?_
    cases answer
    · exact .pure ⟨sameTree_refl h ha, Nat.le_refl _⟩
    refine .step (childAt_behind hp hv hcs (hin c (by simp [hcs])).2.1) ?_
    have ⟨_, _, l, el, hl⟩ := below_ok h ha (c := c) (by simp [hcs])
    refine .step el ?_
    refine .step (short_eq hl (by omega)) ?_
    refine .seq (join_ok hp h ha hcs (hr rfl)) fun _ t ⟨h₁, hf₁, hcs₁⟩ => ?_
    cases level with
    | zero => exact .pure ⟨h₁, by omega⟩
    | succ level =>
      have ⟨_, _, _, hc, ha₁, hsame⟩ := sameTree_below h₁.tree h₁.accounts hcs₁
      exact (ih level (Nat.lt_succ_self _) ⟨hl.toNat, h₁.size ▸ hl.lt⟩ hc ha₁).mono fun _ s' ⟨h', hf'⟩ => ⟨sameTree_trans h₁ (hsame s' h'), by omega⟩
  · exact .pure ⟨sameTree_refl h ha, Nat.le_refl _⟩

theorem tidyFrom_ok {isDivided : Bool} (h : TreeOk S s level page lo hi) (ha : Accounts S s (pagesOf S s level page ++ rest)) :
    Post (tidyFrom (m := Model S) key isDivided level page) s fun _ s' => SameTree S s s' level level page lo hi rest ∧ freePages s ≤ freePages s' := by
  induction level generalizing s page lo hi rest with
  | zero => exact .pure ⟨sameTree_refl h ha, Nat.le_refl _⟩
  | succ level ih =>
    have hS := PageSize.ge (S := S)
    have ⟨p, ep, hp, _⟩ := locate_ok (S := S) (ha.lt (List.mem_append_left _ mem_pagesOf)).2 ha.size_le
    have at_ {t : Mem} (h : SameTree S s t (level + 1) (level + 1) page lo hi rest) : At t p page := ⟨hp.toNat, h.size ▸ hp.lt⟩
    -- The key belongs below a cell `c`, also after pages have been joined.
    have search {t : Mem} (h : SameTree S s t (level + 1) (level + 1) page lo hi rest) : ∃ place as c bs,
        (searchFrom p key 1 (countOf (t.page page)) : Model S Place) t = some (place, t) ∧ place.index - 1 = as.length ∧
          cellsOf (t.page page) = as ++ c :: bs := by
      have ⟨hv, _, hne, _, hk⟩ := treeOk_cells.1 h.tree
      have ⟨place, as', bs, e, hplace⟩ := searchFrom_ok (key := key) (at_ h) hv (by rw [← length_cellsOf]; exact List.length_pos_iff.2 hne) hk.sorted.1
      obtain rfl | ⟨as, c, rfl⟩ := as'.eq_nil_or_concat
      · exact absurd hplace.first_le (by simp)
      · exact ⟨place, as, c, bs, e, by simp [hplace.index], by simpa using hplace.eq⟩
    have joined {t : Mem} (i : Nat) (h : SameTree S s t (level + 1) (level + 1) page lo hi rest ∧ freePages s ≤ freePages t) :
        Post (joinAt (m := Model S) p i level) t fun _ u =>
          SameTree S s u (level + 1) (level + 1) page lo hi rest ∧ freePages s ≤ freePages u :=
      (joinAt_ok (at_ h.1) h.1.tree h.1.accounts).mono fun _ _ h' => ⟨sameTree_trans h.1 h'.1, Nat.le_trans h.2 h'.2⟩
    have h₀ := sameTree_refl h ha
    unfold tidyFrom
    refine .step ep ?_
    refine .step (short_eq hp (by omega)) ?_
    have ⟨_, _, _, _, e, _⟩ := search h₀
    refine .step e ?_
    refine .optional (a := ()) (fun _ => joined _ ⟨h₀, Nat.le_refl _⟩) (fun _ => ⟨h₀, Nat.le_refl _⟩) fun _ _ h => ?_
    refine .seq (joined _ h) fun _ _ h => ?_
    refine .seq (joined _ h) fun _ _ h => ?_
    refine .optional (a := ()) (fun _ => joined _ h) (fun _ => h) fun _ t ⟨h, hf⟩ => ?_
    refine .step (short_eq (at_ h) (by omega)) ?_
    have ⟨_, as, c, bs, e, hindex, hcs⟩ := search h
    refine .step e ?_
    have ⟨hv, _, _, hin, _⟩ := treeOk_cells.1 h.tree
    rw [hindex]
    refine .step (childAt_behind (at_ h) hv hcs (hin c (by simp [hcs])).2.1) ?_
    have ⟨_, _, _, hc, ha, hsame⟩ := sameTree_below h.tree h.accounts hcs
    exact (ih hc ha).mono fun _ s' ⟨h', hf'⟩ => ⟨sameTree_trans h (hsame s' h'), Nat.le_trans hf hf'⟩

theorem lower_ok (h : TreeOk S s level page lo hi) (ha : Accounts S s (pagesOf S s level page ++ rest)) :
    Post (lower (m := Model S) page level) s fun _ s' =>
      ∃ level', level' ≤ level ∧ SameTree S s s' level level' page lo hi rest ∧ freePages s ≤ freePages s' := by
  induction level generalizing s with
  | zero => exact .pure ⟨0, Nat.le_refl _, sameTree_refl h ha, Nat.le_refl _⟩
  | succ level ih =>
    have hS := PageSize.ge (S := S)
    have ⟨p, ep, hp, _⟩ := locate_ok (S := S) (ha.lt (List.mem_append_left _ mem_pagesOf)).2 ha.size_le
    have ⟨hv, _, _, hin, _⟩ := treeOk_cells.1 h
    unfold lower
    refine .step ep ?_
    refine .step (short_eq hp (by omega)) ?_
    split
    · next hone =>
      obtain ⟨c, hcs⟩ : ∃ c, cellsOf (s.page page) = [c] := List.length_eq_one_iff.1 (by simpa using hone)
      have ⟨hvc, _, q, eq, hq⟩ := below_ok h ha (c := c) (by simp [hcs])
      refine .step (childAt_behind (as := []) hp hv hcs (hin c (by simp [hcs])).2.1) ?_
      refine .step eq ?_
      refine .seq (copyNode_ok hq hp (by omega) hvc) fun _ _ ⟨v, e, hv', hcs', hl, hw⟩ => ?_
      rw [e]
      have hs q (h : q ≠ page) : (s.set page v).page q = s.page q := Mem.set_page_of_ne h
      refine .seq (releaseOne_ok ha rfl (fun q hq => hs q ?_) (by simpa using hw)
        (h.lowered (List.nodup_append.1 ha.nodup).1 hcs hs (by simpa using ⟨hv', hcs', hl⟩))) fun _ t ⟨h₁, hf, _⟩ => ?_
      · rintro rfl; exact hq mem_pagesOf
      · exact (ih h₁.tree h₁.accounts).mono fun _ s' ⟨level', hle, h₂, hf'⟩ => ⟨level', by omega, sameTree_trans h₁ h₂, by omega⟩
    · exact .pure ⟨_, Nat.le_refl _, sameTree_refl h ha, Nat.le_refl _⟩

/-- `Keeps`, but for the places of loops. -/
structure Leaves (s s' : Mem) (rest : List Nat) : Prop where
  page : ∀ q ∈ rest, s'.page q = s.page q
  limit : s'.limit = s.limit
  size : s.size ≤ s'.size

/-- What holds after pages of the tree with this first page may have been joined. Loops over it are told so. -/
structure AfterJoin (S : Nat) (s s' : Mem) (page : Nat) (lo : Bytes) (hi : Option Bytes) (rest : List Nat) : Prop where
  tree : TreeOk S s' (levelOf (s'.page page)) page lo hi
  level : levelOf (s'.page page) ≤ levelOf (s.page page)
  entries : entries S s' page = entries S s page
  accounts : Accounts S s' (treePages S s' page ++ rest)
  leaves : Leaves s s' rest
  free : freePages s ≤ freePages s'
  size : (s'.page page).word 8 = (s.page page).word 8
  moves : ∀ r, s.moves r ≤ s'.moves r
  moved : s.moves page < s'.moves page

theorem joinAround_ok {isDivided : Bool} (h : TreeOk S s (levelOf (s.page page)) page lo hi) (ha : Accounts S s (treePages S s page ++ rest)) :
    Post (joinAround (m := Model S) page key isDivided) s fun _ s' => AfterJoin S s s' page lo hi rest := by
  have hS := PageSize.ge (S := S)
  have ⟨q, eq, hq, _⟩ := locate_ok (S := S) (ha.lt (List.mem_append_left _ mem_pagesOf)).2 ha.size_le
  unfold joinAround
  refine .step eq ?_
  refine .step (short_eq hq (by omega)) ?_
  refine .seq (tidyFrom_ok h ha) fun _ t ⟨h₁, hf₁⟩ => ?_
  refine .seq (lower_ok h₁.tree h₁.accounts) fun _ u ⟨level, hle, h₂, hf₂⟩ => ?_
  have ⟨htree, hentries, haccounts, hkeeps, _, hfirst⟩ := sameTree_trans h₁ h₂
  refine .of_eq rfl ?_
  generalize hs' : ({ u with moves := _ } : Mem) = s'
  have ⟨hpage, hsize, hlimit, hmoves⟩ : s'.page = u.page ∧ s'.size = u.size ∧ s'.limit = u.limit ∧
      ∀ r, s'.moves r = if r % 64 = page % 64 then s.moves r + 1 else s.moves r := by
    subst hs'; exact ⟨rfl, rfl, rfl, fun r => by simp only [hkeeps.moves]⟩
  have hsame : ∀ q ∈ pagesOf S u level page, s'.page q = u.page q := fun _ _ => by rw [hpage]
  have hlevel : levelOf (s'.page page) = level := hpage ▸ (treeOk_cells.1 htree).2.1
  refine ⟨by rw [hlevel]; exact htree.congr hsame, by rw [hlevel]; exact hle, ?_, ?_, ⟨hpage ▸ hkeeps.page, hlimit ▸ hkeeps.limit, hsize ▸ hkeeps.size⟩,
    ?_, by rw [hpage, hfirst], fun r => ?_, ?_⟩
  · simpa only [StableTree.entries, hlevel, entriesOf_congr hsame] using hentries
  · rw [treePages, hlevel, pagesOf_congr hsame]
    exact haccounts.change (fun _ _ => by rw [hpage]) (by omega) (hsize ▸ haccounts.size_le)
  · simp only [freePages, hpage, hsize] at *; omega
  · rw [hmoves]; split <;> omega
  · rw [hmoves, ite_eq_left rfl]; omega

/-- After a leaf has got smaller, pages may be joined, or nothing has happened. -/
theorem tidy_ok {p : Page} {n less : Nat} (hp : At s p n) (hn : NodeOk S (s.page n)) (h : TreeOk S s (levelOf (s.page page)) page lo hi)
    (ha : Accounts S s (treePages S s page ++ rest)) :
    Post (tidy (m := Model S) page key p less) s fun _ s' => s' = s ∨ AfterJoin S s s' page lo hi rest := by
  have hS := PageSize.ge (S := S)
  unfold tidy
  refine .step (fill_eq hp (by omega) hn) ?_
  split
  · exact (joinAround_ok h ha).mono fun _ _ => .inr
  · exact .pure (.inl rfl)

end IC.StableTree

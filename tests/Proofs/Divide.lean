/-
Pages are divided, the bound between two leaves is moved, and a tree gets one more level. None of this changes the entries.
-/
import Proofs.Store
import Proofs.Heap

namespace IC.StableTree

variable {S : Nat} [PageSize S] {s : Mem} {page level new : Nat} {lo : Bytes} {hi : Option Bytes} {rest : List Nat} {key : ByteArray}

/-- What a page of this level has to have free to get another cell: a leaf for the new entry, and other pages for the largest cell that they can get. -/
def roomFor (S new : Nat) : (level : Nat) → Nat
  | 0 => new
  | _ + 1 => S / 8 + 14

/-- What holds after pages below `page`, or this page, have been divided or joined: the tree is as good as before, it has the same entries, and
nothing else has changed. -/
structure SameTree (S : Nat) (s s' : Mem) (level level' page : Nat) (lo : Bytes) (hi : Option Bytes) (rest : List Nat) : Prop where
  tree : TreeOk S s' level' page lo hi
  entries : entriesOf S s' level' page = entriesOf S s level page
  accounts : Accounts S s' (pagesOf S s' level' page ++ rest)
  keeps : Keeps s s' rest
  size : s'.size = s.size
  first : (s'.page page).word 8 = (s.page page).word 8

variable {s' : Mem} {k : Bytes} {cs ls rs as bs : List Cell} {c d : Cell}

/-! ## A page of any level

Pages are divided in the same way on each level. So this says again what a tree is, but for the cells of its first page, whatever its level is. -/

section
omit [PageSize S]

/-- The entries that a cell stands for if it is in a page with this level. -/
private def Cell.entriesIn (S : Nat) (s : Mem) (level : Nat) (c : Cell) : List (Bytes × Bytes) := match level with
  | 0 => [(c.key, c.content S s)]
  | level + 1 => entriesOf S s level c.child

/-- The pages that are below it then. -/
private def Cell.pagesIn (S : Nat) (s : Mem) (level : Nat) (c : Cell) : List Nat := match level with
  | 0 => c.pages S s
  | level + 1 => pagesOf S s level c.child

/-- What holds of the cells if this page is the first one of a tree. -/
private def CellsOk (S : Nat) (s : Mem) (level : Nat) (lo : Bytes) (hi : Option Bytes) (cs : List Cell) : Prop := match level with
  | 0 => cs.Pairwise (fun a b => a.key < b.key) ∧ ∀ c ∈ cs, lo ≤ c.key ∧ Under hi c.key ∧ EntryOk S s c
  | level + 1 => cs ≠ [] ∧ (∀ c ∈ cs, c.key.length ≤ S / 8 ∧ c.value.length = 8 ∧ c.isOutside = false) ∧ KidsOk S s level lo hi cs

/-- The page has this level and these cells. -/
private structure Shows (S : Nat) (v : View) (level : Nat) (cs : List Cell) : Prop where
  node : NodeOk S v
  level : levelOf v = level
  cells : cellsOf v = cs

private theorem TreeOk.shows (h : TreeOk S s level page lo hi) : Shows S (s.page page) level (cellsOf (s.page page)) := by
  cases level
  · exact ⟨h.node, h.level, rfl⟩
  · exact ⟨h.1.node, h.1.level, rfl⟩

private theorem Shows.treeOk_iff (h : Shows S (s.page page) level cs) : TreeOk S s level page lo hi ↔ CellsOk S s level lo hi cs := by
  obtain ⟨hv, hl, rfl⟩ := h
  cases level with
  | zero => exact ⟨fun ⟨_, _, hs, hlo, hhi, he⟩ => ⟨hs, fun c hc => ⟨hlo c hc, hhi c hc, he c hc⟩⟩,
      fun ⟨hs, hc⟩ => ⟨hv, hl, hs, fun c h => (hc c h).1, fun c h => (hc c h).2.1, fun c h => (hc c h).2.2⟩⟩
  | succ level => exact ⟨fun ⟨h, hk⟩ => ⟨h.nonempty, fun c hc => ⟨h.key c hc, h.value c hc⟩, hk⟩,
      fun ⟨hne, hc, hk⟩ => ⟨⟨hv, hl, hne, fun c h => (hc c h).1, fun c h => (hc c h).2⟩, hk⟩⟩

private theorem Shows.entriesOf_eq (h : Shows S (s.page page) level cs) : entriesOf S s level page = cs.flatMap (Cell.entriesIn S s level) := by
  obtain ⟨_, _, rfl⟩ := h
  cases level
  · exact List.map_eq_flatMap
  · rfl

private theorem Shows.pagesOf_eq (h : Shows S (s.page page) level cs) : pagesOf S s level page = page :: cs.flatMap (Cell.pagesIn S s level) := by
  obtain ⟨_, _, rfl⟩ := h
  cases level <;> rfl

/-- The pages below these cells are the same in both memories. -/
private def Kept (S : Nat) (s s' : Mem) (level : Nat) (cs : List Cell) : Prop := ∀ q ∈ cs.flatMap (Cell.pagesIn S s level), s'.page q = s.page q

private theorem Kept.cell (keep : Kept S s s' level cs) (hc : c ∈ cs) : ∀ q ∈ c.pagesIn S s level, s'.page q = s.page q :=
  fun q hq => keep q (List.mem_flatMap.2 ⟨c, hc, hq⟩)

private theorem Kept.entries (keep : Kept S s s' level cs) : cs.flatMap (Cell.entriesIn S s' level) = cs.flatMap (Cell.entriesIn S s level) := by
  simp only [List.flatMap_def]
  refine congrArg _ (List.map_congr_left fun c hc => ?_)
  cases level
  · simp only [Cell.entriesIn, Cell.content_congr (keep.cell hc)]
  · exact entriesOf_congr (keep.cell hc)

private theorem Kept.pages (keep : Kept S s s' level cs) : cs.flatMap (Cell.pagesIn S s' level) = cs.flatMap (Cell.pagesIn S s level) := by
  simp only [List.flatMap_def]
  refine congrArg _ (List.map_congr_left fun c hc => ?_)
  cases level
  · exact Cell.pages_congr (keep.cell hc)
  · exact pagesOf_congr (keep.cell hc)

private theorem Kept.kids (keep : Kept S s s' (level + 1) cs) (h : KidsOk S s level lo hi cs) : KidsOk S s' level lo hi cs := by
  have mem (x) (hx : x ∈ spans lo hi cs) : x.2.1 ∈ cs := by clear keep h; fun_induction spans lo hi cs <;> grind
  exact fun x hx => ⟨(h x hx).1, (h x hx).2.congr (keep.cell (mem x hx))⟩

private theorem Kept.cells (keep : Kept S s s' level cs) (h : CellsOk S s level lo hi cs) : CellsOk S s' level lo hi cs := by
  cases level with
  | zero =>
    refine ⟨h.1, fun c hc => ?_⟩
    have ⟨hlo, hhi, he⟩ := h.2 c hc
    exact ⟨hlo, hhi, he.key, he.small, by rw [Cell.OutsideOk, Cell.pages_congr (keep.cell hc)]; exact he.outside, he.large⟩
  | succ level => exact ⟨h.1, h.2.1, keep.kids h.2.2⟩

/-- A page that has got cells of a tree is the first one of a tree with these cells. -/
private theorem Kept.tree (keep : Kept S s s' level cs) (hc : CellsOk S s level lo hi cs) (h : Shows S (s'.page page) level cs) :
    TreeOk S s' level page lo hi ∧ entriesOf S s' level page = cs.flatMap (Cell.entriesIn S s level) ∧
      pagesOf S s' level page = page :: cs.flatMap (Cell.pagesIn S s level) :=
  ⟨h.treeOk_iff.2 (keep.cells hc), h.entriesOf_eq.trans keep.entries, by rw [h.pagesOf_eq, keep.pages]⟩

/-! ## Cells are divided -/

/-- The key `k` can be the bound between two trees whose first pages have this level and these cells. -/
private def Between (level : Nat) (ls : List Cell) (k : Bytes) (rs : List Cell) : Prop := match level with
  | 0 => (∀ c ∈ ls, c.key < k) ∧ ∀ c ∈ rs, k ≤ c.key
  | _ + 1 => ls ≠ [] ∧ ∃ d ds, rs = d :: ds ∧ d.key = k

private theorem CellsOk.divide (h : CellsOk S s level lo hi (ls ++ rs)) (hk : Between level ls k rs) :
    CellsOk S s level lo (some k) ls ∧ CellsOk S s level k hi rs := by
  cases level with
  | zero =>
    have ⟨hs, hc⟩ := h
    have ⟨hs, hs', _⟩ := List.pairwise_append.1 hs
    exact ⟨⟨hs, fun c h => ⟨(hc c (by simp [h])).1, fun _ e => by cases e; exact hk.1 c h, (hc c (by simp [h])).2.2⟩⟩,
      ⟨hs', fun c h => ⟨hk.2 c h, (hc c (by simp [h])).2⟩⟩⟩
  | succ level =>
    obtain ⟨_, hc, h⟩ := h
    obtain ⟨hne, d, ds, rfl, rfl⟩ := hk
    have ⟨h, h'⟩ := (kidsOk_append hne).1 h
    exact ⟨⟨hne, fun c h => hc c (by simp [h]), h⟩, ⟨by simp, fun c h => hc c (by simp [List.mem_cons.1 h]), h'⟩⟩

/-- If the tree below `c` is divided into two, there is one cell more. -/
private theorem KidsOk.divide (h : KidsOk S s level lo hi (as ++ c :: bs)) (keepAs : Kept S s s' (level + 1) as) (keepBs : Kept S s s' (level + 1) bs)
    (hlo : loAt lo as c < d.key) (hhi : Under (hiAt hi bs) d.key) (hc : TreeOk S s' level c.child (loAt lo as c) (some d.key))
    (hd : TreeOk S s' level d.child d.key (hiAt hi bs)) : KidsOk S s' level lo hi (as ++ c :: d :: bs) := by
  have behind (lo) (h : KidsOk S s level lo hi (c :: bs)) (hlo : lo < d.key) (hc : TreeOk S s' level c.child lo (some d.key)) :
      KidsOk S s' level lo hi (c :: d :: bs) := by
    refine kidsOk_cons.2 ⟨⟨hlo, hc⟩, ?_⟩
    cases bs with
    | nil => exact kidsOk_one.2 ⟨hhi, hd⟩
    | cons b bs => exact kidsOk_cons.2 ⟨⟨hhi _ rfl, hd⟩, keepBs.kids (kidsOk_cons.1 h).2⟩
  by_cases hne : as = []
  · subst hne; exact behind _ h hlo hc
  · have ⟨h, h'⟩ := (kidsOk_append hne).1 h
    simp only [loAt, hne, ite_false] at hlo hc
    exact (kidsOk_append hne).2 ⟨keepAs.kids h, behind _ h' hlo hc⟩

/-- Which pages stay if only the pages `b` and `c` at the top of a tree change. -/
private theorem keep_others {P : Nat → Prop} {b c : Nat} {as ls rs bs : List Nat} (hn : (b :: (as ++ (c :: (ls ++ rs) ++ bs))).Nodup)
    (h : ∀ q ∈ b :: (as ++ (c :: (ls ++ rs) ++ bs)), q ≠ b → q ≠ c → P q) :
    (∀ q ∈ as, P q) ∧ (∀ q ∈ ls, P q) ∧ (∀ q ∈ rs, P q) ∧ ∀ q ∈ bs, P q := by
  grind

/-- The page below `c` has been divided: `right` is a new page, and `page` has got the cell `d` for it. This is a tree with the same entries. -/
private theorem divided_ok {right : Nat} (h : TreeOk S s (level + 1) page lo hi) (hcs : cellsOf (s.page page) = as ++ c :: bs)
    (hcs' : cellsOf (s.page c.child) = ls ++ rs) (hn : (pagesOf S s (level + 1) page).Nodup)
    (keep : ∀ q ∈ pagesOf S s (level + 1) page, q ≠ page → q ≠ c.child → s'.page q = s.page q)
    (hp : Shows S (s'.page page) (level + 1) (as ++ c :: d :: bs)) (hl : Shows S (s'.page c.child) level ls) (hr : Shows S (s'.page right) level rs)
    (hd : d.child = right) (hd' : d.key.length ≤ S / 8 ∧ d.value.length = 8 ∧ d.isOutside = false) (hk : Between level ls d.key rs)
    (hlo : loAt lo as c < d.key) (hhi : Under (hiAt hi bs) d.key) :
    TreeOk S s' (level + 1) page lo hi ∧ entriesOf S s' (level + 1) page = entriesOf S s (level + 1) page ∧
      (pagesOf S s' (level + 1) page).Perm (right :: pagesOf S s (level + 1) page) := by
  subst hd
  have hv := hcs ▸ h.shows
  have ⟨_, hcells, hkids⟩ := hv.treeOk_iff.1 h
  have hchild := hkids.bounds.2.2.2
  have hv' := hcs' ▸ hchild.shows
  have ⟨hc, hc'⟩ := (hv'.treeOk_iff.1 hchild).divide hk
  have hpages : pagesOf S s (level + 1) page = page :: (as.flatMap (Cell.pagesIn S s (level + 1)) ++
      (c.child :: (ls.flatMap (Cell.pagesIn S s level) ++ rs.flatMap (Cell.pagesIn S s level)) ++ bs.flatMap (Cell.pagesIn S s (level + 1)))) := by
    rw [hv.pagesOf_eq, List.flatMap_append, List.flatMap_cons, ← List.flatMap_append, ← hv'.pagesOf_eq]; rfl
  rw [hpages] at hn keep
  have ⟨keepAs, keepLs, keepRs, keepBs⟩ := keep_others hn keep
  have ⟨left, leftEntries, leftPages⟩ := Kept.tree keepLs hc hl
  have ⟨right, rightEntries, rightPages⟩ := Kept.tree keepRs hc' hr
  refine ⟨hp.treeOk_iff.2 ⟨by simp, by grind, hkids.divide keepAs keepBs hlo hhi left right⟩, ?_, ?_⟩
  · rw [hp.entriesOf_eq, hv.entriesOf_eq]
    simp only [List.flatMap_append, List.flatMap_cons, Kept.entries keepAs, Kept.entries keepBs]
    simp only [Cell.entriesIn, leftEntries, rightEntries, hv'.entriesOf_eq, List.flatMap_append, List.append_assoc]
  · rw [hpages, hp.pagesOf_eq]
    simp only [List.flatMap_append, List.flatMap_cons, Kept.pages keepAs, Kept.pages keepBs]
    simp only [Cell.pagesIn, leftPages, rightPages, List.perm_iff_count, List.count_append, List.count_cons]
    omega

end

/-! ## Pages in use are written -/

omit [PageSize S] in
private theorem Accounts.set_used {used : List Nat} {q : Nat} (h : Accounts S s used) (hq : q ∈ used) (v : View) :
    Accounts S (s.set q v) used ∧ freePages (s.set q v) = freePages s := by
  have hp (r) (hr : r ∉ used) : (s.set q v).page r = s.page r := Mem.set_page_of_ne fun e => hr (e ▸ hq)
  exact ⟨h.change hp (Nat.le_refl _) h.size_le, by simp only [freePages, hp 0 fun h₀ => (h.lt h₀).1 rfl, Mem.set_size]⟩

omit [PageSize S] in
private theorem Keeps.set_other {q : Nat} (h : Keeps s s' rest) (hq : q ∉ rest) (v : View) : Keeps s (s'.set q v) rest :=
  ⟨fun r hr => by rw [Mem.set_page_of_ne (by rintro rfl; exact hq hr)]; exact h.page r hr, h.limit, h.size, h.moves⟩

private theorem Mem.set_of_page_eq {n : Nat} {v : View} (h : s.page n = v) : s.set n v = s := by
  subst h; simp only [Mem.set]; congr; funext q; split <;> simp_all

section
omit [PageSize S]

private theorem taken_halves (cs : List Cell) (n : Nat) : taken (cs.take n) + taken (cs.drop n) = taken cs := by
  have h := congrArg sizes (List.take_append_drop n cs)
  rw [sizes_append] at h
  simp only [taken, List.length_take, List.length_drop]; omega

/-- The page below a cell is found by its number. -/
private theorem childAt_cell {p : Page} (hp : At s p page) (h : TreeOk S s (level + 1) page lo hi) (hcs : cellsOf (s.page page) = as ++ c :: bs) :
    childAt (m := Model S) p as.length s = some (c.child, s) :=
  childAt_behind hp h.1.node hcs (h.1.value c (by simp [hcs])).1

/-- When what was below `c` has been divided between `c` and `d`, the keys that belonged there belong below one of these. -/
private theorem cellFor_divided {key : Bytes} (h : KidsOk S s level lo hi (as ++ c :: d :: bs)) (hlo : loAt lo as c ≤ key) (hhi : Under (hiAt hi bs) key) :
    cellFor key (as ++ c :: d :: bs) = if key < d.key then c else d := by
  have hbs : ∀ e ∈ bs, key < e.key := by
    have hs := h.sorted.1.drop (i := as.length + 1)
    rw [List.drop_drop, show 1 + (as.length + 1) = as.length + 2 by omega, List.drop_length_add_append] at hs
    cases bs with
    | nil => simp
    | cons b bs => have := hhi _ rfl; have : ((b :: bs).Pairwise fun a b => a.key < b.key) := hs; grind [List.pairwise_cons]
  split
  · exact cellFor_eq h (fun hne => by simpa [loAt, hne] using hlo) (by grind)
  · rw [show as ++ c :: d :: bs = (as ++ [c]) ++ d :: bs by simp] at h ⊢
    exact cellFor_eq h (by grind) hbs

end

/-! ## A page is divided -/

/-- Cells of a page with this level are divided well at `cut`, with the key `k` between the halves. The one for `key` has room for another cell. -/
private structure Halves (S new level : Nat) (lo : Bytes) (hi : Option Bytes) (key : Bytes) (cs : List Cell) (cut : Nat) (k : ByteArray) : Prop where
  le : cut ≤ cs.length
  size : k.size ≤ S / 8
  between : Between level (cs.take cut) k.list (cs.drop cut)
  lo : lo < k.list
  hi : Under hi k.list
  room : taken (if key < k.list then cs.take cut else cs.drop cut) + roomFor S new level ≤ S - 16

/-- The end of `divide`: the cells from the one with the number `cut` on go to the page `right`, which has just been taken, and `page` gets a cell for it. -/
private theorem writeHalves_ok {p l r : Page} {cells : Array ByteArray} {k : ByteArray} {cut right answer : Nat} {s₁ : Mem}
    (h : TreeOk S s (level + 1) page lo hi) (hcs : cellsOf (s.page page) = as ++ c :: bs) (hr : taken (as ++ c :: bs) + (S / 8 + 14) ≤ S - 16)
    (hlo : loAt lo as c ≤ key.list) (hhi : Under (hiAt hi bs) key.list) (hcells : Holds cells (cellsOf (s.page c.child)))
    (h₁ : Accounts S s₁ (right :: (pagesOf S s (level + 1) page ++ rest)) ∧ Keeps s s₁ (pagesOf S s (level + 1) page ++ rest) ∧
      freePages s₁ + 1 = freePages s ∧ s₁.size = s.size)
    (hp : At s₁ p page) (hpl : At s₁ l c.child) (hpr : At s₁ r right)
    (hd : Halves S new level (loAt lo as c) (hiAt hi bs) key.list (cellsOf (s.page c.child)) cut k)
    (hanswer : answer = if key.list < k.list then c.child else right) :
    Post (do
      store (m := Model S) r level cells cut cells.size
      if cut < cells.size then store l level cells 0 cut
      addCell p (as.length + 1) (childCell k right)
      return answer) s₁ fun q s' => SameTree S s s' (level + 1) (level + 1) page lo hi rest ∧
      freePages s' + 1 = freePages s ∧ q = (cellFor key.list (cellsOf (s'.page page))).child ∧ taken (cellsOf (s'.page q)) + roomFor S new level ≤ S - 16 := by
  have hS := PageSize.ge (S := S)
  have hS' := PageSize.le (S := S)
  obtain ⟨ha₁, hs₁, hf₁, hsize₁⟩ := h₁
  have hv := hcs ▸ h.shows
  have hv' := (h.child hcs).2.1.shows
  generalize hcs' : cellsOf (s.page c.child) = cs at *
  have hlevel : level + 1 < 65536 := hv.level ▸ View.short_lt
  have hsizes := taken_halves cs cut
  have hfits := hcs' ▸ hv'.node.taken_le
  have hall : cs.take cells.size = cs := by rw [hcells.size, List.take_length]
  -- The three pages that change are different, and no others are in use elsewhere.
  have hchild : c.child ∈ (as ++ c :: bs).flatMap (Cell.pagesIn S s (level + 1)) := List.mem_flatMap.2 ⟨c, by simp, mem_pagesOf⟩
  have hn := ha₁.nodup
  rw [hv.pagesOf_eq] at hn
  have ⟨hne, hne', hne''⟩ : page ≠ c.child ∧ page ≠ right ∧ c.child ≠ right := by grind
  have hrest : page ∉ rest ∧ c.child ∉ rest ∧ right ∉ rest := by grind
  refine .seq (store_ok hpr hS' (by omega) hcells (hcells.size ▸ hd.le) (Nat.le_refl _) (by omega) (by rw [hall]; omega))
    fun _ s₂ ⟨vr, e, hvr, hvr₁, hvr₂, _⟩ => ?_
  rw [e]
  have hvr : Shows S vr level (cs.drop cut) := ⟨hvr, hvr₂, hall ▸ hvr₁⟩
  -- The page on the left is not written if it keeps all cells.
  obtain ⟨vl, hvl, hstore⟩ : ∃ vl, Shows S vl level (cs.take cut) ∧ ∀ (x : Model S Nat) Q, Post x ((s₁.set right vr).set c.child vl) Q →
      Post (if cut < cells.size then do store l level cells 0 cut; x else x) (s₁.set right vr) Q := by
    by_cases hlt : cut < cells.size
    · have ⟨_, _, e, vl, e', hvl, hvl₁, hvl₂, _⟩ :=
        store_ok (level := level) (hpl.set right vr) hS' (by omega) hcells (Nat.zero_le _) (Nat.le_of_lt hlt) (by omega) (by rw [List.drop_zero]; omega)
      exact ⟨vl, ⟨hvl, hvl₂, hvl₁⟩, fun x Q h => by rw [ite_eq_left hlt]; exact .step e (e' ▸ h)⟩
    · have hcut : cut = cells.size := by have := hd.le; have := hcells.size; omega
      refine ⟨s.page c.child, by rw [hcut, hall]; exact hv', fun x Q h => ?_⟩
      rw [Mem.set_of_page_eq (by rw [Mem.set_page_of_ne hne'']; exact hs₁.page _ (by rw [hv.pagesOf_eq]; exact .tail _ (List.mem_append_left _ hchild)))] at h
      rwa [ite_eq_right hlt]
  refine hstore _ _ ?_
  have hvp : ((s₁.set right vr).set c.child vl).page page = s.page page := by
    rw [Mem.set_page_of_ne hne, Mem.set_page_of_ne hne']; exact hs₁.page _ (List.mem_append_left _ mem_pagesOf)
  have happend : as ++ [c] ++ bs = as ++ c :: bs := by simp
  have hk := hd.size
  rw [show as.length + 1 = (as ++ [c]).length by simp]
  refine .seq (addCell_ok (bs := bs) ((hp.set ..).set ..) hS' (by omega) (hvp ▸ hv.node) (by rw [hvp, hv.cells, happend]) childCell_list
    ⟨by simp only [length_list]; omega, by simp⟩ (by simp only [happend, Cell.size, length_list, length_wordBytes]; omega))
    fun _ s' ⟨vp, e, hvp₀, hvp₁, hvp₂, hvp₃⟩ => ?_
  -- What the memory is now.
  have hp' : s'.page page = vp := by rw [e, Mem.set_page]
  have hl' : s'.page c.child = vl := by rw [e, Mem.set_page_of_ne hne.symm, Mem.set_page]
  have hr' : s'.page right = vr := by rw [e, Mem.set_page_of_ne hne'.symm, Mem.set_page_of_ne hne''.symm, Mem.set_page]
  have hpage : page ∈ right :: (pagesOf S s (level + 1) page ++ rest) := .tail _ (List.mem_append_left _ mem_pagesOf)
  have hchild : c.child ∈ right :: (pagesOf S s (level + 1) page ++ rest) := by rw [hv.pagesOf_eq]; exact .tail _ (.tail _ (List.mem_append_left _ hchild))
  have ⟨ha₂, hf₂⟩ := ha₁.set_used (.head _) vr
  have ⟨ha₃, hf₃⟩ := ha₂.set_used hchild vl
  have ⟨ha₄, hf₄⟩ := ha₃.set_used hpage vp
  have hs₄ := (((hs₁.mono fun q hq => List.mem_append_right _ hq).set_other hrest.2.2 vr).set_other hrest.2.1 vl).set_other hrest.1 vp
  rw [← e] at ha₄ hf₄ hs₄
  have hd' : (⟨k.list, wordBytes right, false⟩ : Cell).child = right := child_wordBytes (by have := hpr.lt; have := ha₁.size_le; omega)
  have keep (q) (hq : q ∈ pagesOf S s (level + 1) page) (h₁ : q ≠ page) (h₂ : q ≠ c.child) : s'.page q = s.page q := by
    have h₃ : q ≠ right := by rintro rfl; exact (List.nodup_cons.1 ha₁.nodup).1 (List.mem_append_left _ hq)
    rw [e, Mem.set_page_of_ne h₁, Mem.set_page_of_ne h₂, Mem.set_page_of_ne h₃]
    exact hs₁.page q (List.mem_append_left _ hq)
  have ⟨tree, entries, pages⟩ := divided_ok h hcs (hcs'.trans (List.take_append_drop cut _).symm) (List.nodup_append.1 (List.nodup_cons.1 ha₁.nodup).2).1 keep
    (hp' ▸ ⟨hvp₀, hvp₂.trans (hvp ▸ hv.level), by rw [hvp₁]; simp⟩) (hl' ▸ hvl) (hr' ▸ hvr) hd' ⟨by simpa using hk, rfl, rfl⟩ hd.between hd.lo hd.hi
  refine .pure ⟨⟨tree, entries, ha₄.perm (pages.symm.append_right rest), hs₄, by rw [e]; exact hsize₁, by rw [hp', hvp₃, hvp]⟩, by omega, ?_⟩
  have hkids : KidsOk S s' level lo hi (cellsOf (s'.page page)) := tree.2
  rw [hp', hvp₁, List.append_assoc] at hkids ⊢
  rw [show as ++ ([c] ++ _ :: bs) = as ++ c :: _ :: bs from rfl, cellFor_divided hkids hlo hhi, hanswer]
  have hroom := hd.room
  split at hroom <;> rename_i hside <;> simp only [hside, ite_true, ite_false, hd', hl', hr', hvl.cells, hvr.cells, true_and] <;> exact hroom

omit [PageSize S] in
/-- What `Division.isGood` says of the cells: one of the halves has room for the new cell, and this belongs there. -/
private theorem Division.isGood_cells {cells : Array ByteArray} {d : Division} {i : Nat} (h : Holds cells cs) (hd : d.isGood cells i new (S - 16) = true) :
    (if d.toRight then 0 < d.cut ∧ d.cut ≤ i else d.cut < cs.length ∧ i ≤ d.cut) ∧
      taken (if d.toRight then cs.drop d.cut else cs.take d.cut) + new ≤ S - 16 := by
  have hsize := h.size
  unfold Division.isGood at hd
  split at hd <;> rename_i hr <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at hd <;> simp only [hr, ite_true]
  · rw [fillOf_eq h (by omega), hsize, List.take_length] at hd; exact hd
  · rw [fillOf_eq h (by omega), List.drop_zero, hsize] at hd; exact hd

/-- Cells with the keys `K` are divided at `cut`, and `key` joins one of the halves. Then `a` is the last key on the left, and `b` the first on the right. -/
private theorem neighbours {K : Nat → ByteArray} {key a b : ByteArray} {n i cut : Nat} {toRight : Bool} {P : ByteArray → Prop}
    (hK : ∀ i j, i < j → j < n → (K i).list < (K j).list) (hlt : ∀ j, j < i → (K j).list < key.list) (hgt : ∀ j, i ≤ j → j < n → key.list < (K j).list)
    (hi : i ≤ n) (hcut : if toRight then 0 < cut ∧ cut ≤ i else cut < n ∧ i ≤ cut) (hP : P key ∧ ∀ j, j < n → P (K j))
    (ha : a = if cut = i && !toRight then key else K (cut - 1)) (hb : b = if cut = i && toRight then key else K cut) :
    a.list < b.list ∧ (∀ j, j < cut → (K j).list ≤ a.list) ∧ (∀ j, cut ≤ j → j < n → b.list ≤ (K j).list) ∧
      (if toRight then b.list ≤ key.list else key.list ≤ a.list) ∧ P a ∧ P b := by
  have hmono (i j) (h : i ≤ j) (h' : j < n) : (K i).list ≤ (K j).list :=
    (Nat.lt_or_eq_of_le h).elim (fun h => List.le_of_lt (hK _ _ h h')) (fun e => e ▸ List.le_refl _)
  have hls (j) (h : j < cut) (h' : cut ≤ n) := hmono j (cut - 1) (by omega) (by omega)
  have hrs := hmono cut
  clear hmono
  cases toRight <;> grind

omit [PageSize S] in
/-- A leaf in which `key` is not is divided well. The bound is above `key` only if this belongs to the half on the left. -/
private theorem leafHalves_ok {cells : Array ByteArray} {place : Place} {cut : Nat} {toRight : Bool} {k : ByteArray} (h : LeafOk S s page lo hi)
    (hcells : Holds cells (cellsOf (s.page page))) (hsplit : Splits (cellsOf (s.page page)) 0 key.list place as bs)
    (hkey : ∀ e ∈ entriesOf S s 0 page, e.1 ≠ key.list) (hlo : lo ≤ key.list) (hhi : Under hi key.list) (hk : key.size ≤ S / 8)
    (hcut : if toRight then 0 < cut ∧ cut ≤ place.index else cut < (cellsOf (s.page page)).length ∧ place.index ≤ cut)
    (hroom : taken (if toRight then (cellsOf (s.page page)).drop cut else (cellsOf (s.page page)).take cut) + new ≤ S - 16)
    (e : k = separator (if cut = place.index && !toRight then key else keyOf cells[cut - 1]!)
      (if cut = place.index && toRight then key else keyOf cells[cut]!)) :
    Halves S new 0 lo hi key.list (cellsOf (s.page page)) cut k ∧ (key.list < k.list ↔ toRight = false) := by
  have ⟨_, _, hs, hlo', hhi', he⟩ := h
  have ⟨hcs, hindex, _, hle, hlt, _, _⟩ := hsplit
  have hle (c) (hc : c ∈ as) : c.key < key.list := by
    have := hle c hc
    have := hkey (c.key, c.content S s) (List.mem_map.2 ⟨c, by simp [hcs, hc], rfl⟩)
    grind
  rw [hindex] at hcut e
  rw [hcs] at hs hlo' hhi' he hcells hcut hroom ⊢
  have hkeyOf (j) (h : j < (as ++ bs).length) : (keyOf cells[j]!).list = (as ++ bs)[j].key :=
    keyOf_list (hcells.getElem h) (hcells.fits _ (List.getElem_mem h))
  have ⟨hab, hls, hrs, hside, ⟨hloa, _⟩, _, hhib, hsize⟩ :=
    neighbours (K := fun j => keyOf cells[j]!) (n := (as ++ bs).length) (P := fun k => lo ≤ k.list ∧ Under hi k.list ∧ k.size ≤ S / 8)
      (fun i j h h' => by rw [hkeyOf i (by omega), hkeyOf j h']; exact List.pairwise_iff_getElem.1 hs i j _ h' h)
      (fun j h => by rw [hkeyOf j (by simp; omega), List.getElem_append_left h]; exact hle _ (List.getElem_mem h))
      (fun j h h' => by rw [hkeyOf j h', List.getElem_append_right h]; exact hlt _ (List.getElem_mem _)) (by simp) hcut
      ⟨⟨hlo, hhi, hk⟩, fun j h => by have := List.getElem_mem h; rw [← length_list, hkeyOf j h]; exact ⟨hlo' _ this, hhi' _ this, (he _ this).key⟩⟩ rfl rfl
  have ⟨h₁, h₂, h₃⟩ := separator_ok hab
  rw [← e] at h₁ h₂ h₃
  have hside : key.list < k.list ↔ toRight = false := by
    cases toRight
    · simpa using List.lt_of_le_of_lt hside h₁
    · simpa using List.le_trans h₂ hside
  have hcut : cut ≤ (as ++ bs).length := by split at hcut <;> simp at hcut ⊢ <;> omega
  refine ⟨⟨hcut, Nat.le_trans h₃ hsize, ⟨fun c hc => ?_, fun c hc => ?_⟩, List.lt_of_le_of_lt hloa h₁, fun x hx => List.lt_of_le_of_lt h₂ (hhib x hx), ?_⟩,
    hside⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 hc
    rw [← hkeyOf j (by omega)]
    exact List.lt_of_le_of_lt (hls j (by omega)) h₁
  · obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.1 hc
    rw [← hkeyOf]
    exact List.le_trans h₂ (hrs _ (by omega) (by omega))
  · simp only [hside]; cases toRight <;> exact hroom

/-- A page above the leaves that is full is divided well before the cell that `middleOf` says, whose key is the bound. -/
private theorem innerHalves_ok {cells : Array ByteArray} {key : Bytes} (h : TreeOk S s (level + 1) page lo hi) (hcells : Holds cells (cellsOf (s.page page)))
    (hfull : S - 16 < taken (cellsOf (s.page page)) + roomFor S new (level + 1)) :
    let cut := middleOf cells (fillOf cells 0 cells.size)
    cut < cells.size ∧ Halves S new (level + 1) lo hi key (cellsOf (s.page page)) cut (keyOf cells[cut]!) := by
  have hS := PageSize.ge (S := S)
  have ⟨⟨hnode, _, hne, hkey, hvalue⟩, hkids⟩ := h
  have hroom := hnode.taken_le
  replace hkids := KidsOk.sorted hkids
  obtain ⟨cut, hcut, hlt, hleft, hright⟩ := middleOf_ok (m := S / 8 + 14) hcells hne fun c hc => by
    have := hkey c hc; have := hvalue c hc; simp only [Cell.size]; omega
  rw [fillOf_eq hcells (Nat.le_of_eq hcells.size), hcells.size, List.take_length, List.drop_zero, hcut]
  generalize cellsOf (s.page page) = cs at *
  simp only [roomFor] at hfull
  -- The page is so full that there are cells before the cut.
  have hpos : cut ≠ 0 := by rintro rfl; rw [List.drop_zero] at hright; omega
  have hk : (keyOf cells[cut]!).list = cs[cut].key := keyOf_list (hcells.getElem hlt) (hcells.fits _ (List.getElem_mem hlt))
  have ⟨hlo, hhi⟩ := hkids.2 cs[cut] (List.mem_drop_iff_getElem.2 ⟨cut - 1, by omega, by simp [show 1 + (cut - 1) = cut by omega]⟩)
  refine ⟨hlt, Nat.le_of_lt hlt, by rw [← length_list, hk]; exact hkey _ (List.getElem_mem hlt), ⟨?_, cs[cut], _, List.drop_eq_getElem_cons hlt, hk.symm⟩,
    hk ▸ hlo, hk ▸ hhi, ?_⟩
  · exact List.length_pos_iff.1 (by rw [List.length_take]; omega)
  · simp only [roomFor]; split <;> omega

section
omit [PageSize S]

private theorem risesBefore_ok {p : Page} {n k i start : Nat} (hp : At s p n) (hv : NodeOk S (s.page n)) (hi : i ≤ (cellsOf (s.page n)).length) :
    Post (risesBefore (m := Model S) p k i start) s fun _ s' => s' = s := by
  fun_induction risesBefore p k i start (m := Model S) with
  | case1 | case2 => exact .pure rfl
  | case3 k i start ih =>
    refine .step (slot_eq hp hv hi) ?_
    split
    · exact ih _ (by omega)
    · exact .pure rfl

private theorem risesFrom_ok {p : Page} {n k left i start : Nat} (hp : At s p n) (hv : NodeOk S (s.page n)) (hi : i + left ≤ (cellsOf (s.page n)).length) :
    Post (risesFrom (m := Model S) p i start k left) s fun _ s' => s' = s := by
  fun_induction risesFrom p i start k left (m := Model S) with
  | case1 | case2 => exact .pure rfl
  | case3 i start k left ih =>
    refine .step (slot_eq hp hv (by omega)) ?_
    split
    · exact ih _ (by omega)
    · exact .pure rfl

/-- `orderAt` only reads. Each answer leads to a good division, so it does not matter which one this is. -/
private theorem orderAt_ok {p : Page} {n i before behind : Nat} (hp : At s p n) (hv : NodeOk S (s.page n)) (hi : i ≤ (cellsOf (s.page n)).length) :
    Post (orderAt (m := Model S) p i (cellsOf (s.page n)).length before behind) s fun _ s' => s' = s := by
  unfold orderAt
  split
  · exact .pure rfl
  split
  · exact .pure rfl
  refine .step (slot_eq hp hv (by omega)) ?_
  refine .step (slot_eq hp hv (by omega)) ?_
  repeat' first
    | exact .pure rfl
    | split
    | refine .seq (risesBefore_ok hp hv (by omega)) fun _ _ e => ?_; subst e
    | refine .seq (risesFrom_ok hp hv (by omega)) fun _ _ e => ?_; subst e

end

/-! ## The bound between two leaves is moved -/

/-- `hasRoom` only reads. If there is room, there is a page. -/
private theorem hasRoom_ok {p : Page} {i more : Nat} {used : List Nat} (hp : At s p page) (h : TreeOk S s (level + 1) page lo hi) (ha : Accounts S s used)
    (hused : ∀ q ∈ pagesOf S s (level + 1) page, q ∈ used) :
    Post (hasRoom (m := Model S) p i more) s fun answer s' => s' = s ∧
      (answer = true → ∃ c, (cellsOf (s.page page))[i]? = some c ∧ taken (cellsOf (s.page c.child)) + more ≤ S - 16) := by
  have hS := PageSize.ge (S := S)
  unfold hasRoom
  refine .step (short_eq hp (by omega)) ?_
  split
  · rename_i hi
    replace hi : i < (cellsOf (s.page page)).length := by rwa [length_cellsOf]
    have hc := List.getElem_mem hi
    obtain ⟨as, bs, hcs⟩ := List.append_of_mem hc
    refine .step (childAt_eq hp h.1.node hi (h.1.value _ hc).1) ?_
    obtain ⟨q, hq, hpq, _⟩ := locate_ok (S := S) (ha.lt (hused _ (.tail _ (List.mem_flatMap.2 ⟨_, hc, mem_pagesOf⟩)))).2 ha.size_le
    refine .step hq ?_
    refine .step (fill_eq hpq (by omega) (h.child hcs).2.1.shows.node) ?_
    exact .pure ⟨rfl, fun hr => ⟨_, List.getElem?_eq_getElem hi, of_decide_eq_true hr⟩⟩
  · exact .pure ⟨rfl, nofun⟩

/-- `isInVain` only reads, too. -/
private theorem isInVain_ok {p : Page} {i before behind : Nat} {order : Order} {used : List Nat} (hp : At s p page) (h : TreeOk S s (level + 1) page lo hi)
    (ha : Accounts S s used) (hused : ∀ q ∈ pagesOf S s (level + 1) page, q ∈ used) :
    Post (isInVain (m := Model S) p i new before behind order) s fun _ s' => s' = s := by
  unfold isInVain
  repeat' first
    | exact .pure rfl
    | exact (hasRoom_ok hp h ha hused).mono fun _ _ h => h.1
    | split

omit [PageSize S] in
/-- Any key can be the bound between two leaves if it is above the keys of the first one, and not above those of the second one. -/
private theorem KidsOk.moveBound {b : Cell} (h : KidsOk S s 0 lo hi (as ++ c :: b :: bs)) (hd : d.child = b.child) (hlo : loAt lo as c < d.key)
    (hhi : Under (hiAt hi bs) d.key) (hc : ∀ e ∈ cellsOf (s.page c.child), e.key < d.key) (hb : ∀ e ∈ cellsOf (s.page b.child), d.key ≤ e.key) :
    KidsOk S s 0 lo hi (as ++ c :: d :: bs) := by
  have ⟨before, ⟨_, left⟩, behind⟩ := kidsOk_middle.1 h
  have ⟨_, ⟨_, right⟩, behind⟩ := (kidsOk_middle (as := [])).1 (behind b rfl)
  have left : TreeOk S s 0 c.child (loAt lo as c) (some d.key) := { left with hi := by rintro e he _ ⟨⟩; exact hc e he }
  have right : TreeOk S s 0 d.child d.key (hiAt hi bs) := hd ▸ { right with lo := hb }
  refine kidsOk_middle.2 ⟨before, ⟨by rintro _ ⟨⟩; exact hlo, left⟩, ?_⟩
  rintro _ ⟨⟩
  exact (kidsOk_middle (as := [])).2 ⟨kidsOk_nil, ⟨hhi, right⟩, behind⟩

omit [PageSize S] in
/-- No page is below itself. -/
private theorem child_ne {cs : List Cell} (h : Shows S (s.page page) (level + 1) cs) (hn : (pagesOf S s (level + 1) page).Nodup) (hc : c ∈ cs) :
    c.child ≠ page := by
  rw [h.pagesOf_eq] at hn
  exact fun e => (List.nodup_cons.1 hn).1 (List.mem_flatMap.2 ⟨c, hc, e ▸ mem_pagesOf⟩)

/-- `b` is the cell of the second one of two leaves, and gets the key `k`. -/
private theorem moveBound_ok {p : Page} {k : ByteArray} {b : Cell} (hp : At s p page) (h : TreeOk S s 1 page lo hi)
    (ha : Accounts S s (pagesOf S s 1 page ++ rest)) (hcs : cellsOf (s.page page) = as ++ c :: b :: bs)
    (hr : taken (as ++ c :: b :: bs) + (S / 8 + 14) ≤ S - 16) (hk : k.size ≤ S / 8) (hlo : loAt lo as c < k.list) (hhi : Under (hiAt hi bs) k.list)
    (hc : ∀ e ∈ cellsOf (s.page c.child), e.key < k.list) (hb : ∀ e ∈ cellsOf (s.page b.child), k.list ≤ e.key) :
    Post (moveBound (m := Model S) p (as.length + 1) k) s fun _ s' => SameTree S s s' 1 1 page lo hi rest ∧ freePages s' = freePages s ∧
      (∃ d, d.key = k.list ∧ d.child = b.child ∧ cellsOf (s'.page page) = as ++ c :: d :: bs) ∧ ∀ q, q ≠ page → s'.page q = s.page q := by
  have hS := PageSize.ge (S := S)
  have hS' := PageSize.le (S := S)
  have hv := hcs ▸ h.shows
  have ⟨_, hcells, hkids⟩ := hv.treeOk_iff.1 h
  have hn := (List.nodup_append.1 ha.nodup).1
  have hchild : b.child ∈ pagesOf S s 1 page := by rw [hv.pagesOf_eq]; exact .tail _ (List.mem_flatMap.2 ⟨b, by simp, mem_pagesOf⟩)
  have hcs' : cellsOf (s.page page) = (as ++ [c]) ++ b :: bs := by simp [hcs]
  unfold moveBound
  rw [show as.length + 1 = (as ++ [c]).length by simp]
  refine .step (childAt_cell hp h hcs') ?_
  refine .seq (removeCell_ok hp hS' hv.node hcs') fun _ s₁ ⟨v₁, e, hv₁, hcs₁, hl₁, hw₁⟩ => ?_
  rw [e]
  refine (addCell_ok (bs := bs) (hp.set ..) hS' (by omega) (by rwa [Mem.set_page]) (by rwa [Mem.set_page]) childCell_list
    ⟨by simp only [length_list]; omega, by simp⟩ ?_).mono fun _ s' ⟨v, e, hv₂, hcs₂, hl₂, hw₂⟩ => ?_
  · simp only [taken, sizes_append, sizes_cons, sizes_nil, List.length_append, List.length_cons, List.length_nil, Cell.size, length_list,
      length_wordBytes] at hr ⊢
    omega
  rw [Mem.set_page] at hl₂ hw₂
  rw [Mem.set_set] at e
  have hpage : s'.page page = v := by rw [e, Mem.set_page]
  have same (q) (hq : q ≠ page) : s'.page q = s.page q := by rw [e, Mem.set_page_of_ne hq]
  have hd : (⟨k.list, wordBytes b.child, false⟩ : Cell).child = b.child :=
    child_wordBytes (by have := (ha.lt (List.mem_append_left _ hchild)).2; have := ha.size_le; omega)
  generalize hd' : (⟨k.list, wordBytes b.child, false⟩ : Cell) = d at hcs₂ hd
  have hkey : d.key = k.list := by rw [← hd']
  have hshows : Shows S (s'.page page) 1 (as ++ c :: d :: bs) := by
    rw [hpage]; exact ⟨hv₂, by rw [hl₂, hl₁, hv.level], by rw [hcs₂]; simp⟩
  -- All other pages are as before, so what is below each cell is.
  have below (e) (he : e ∈ as ++ c :: b :: bs) : s'.page e.child = s.page e.child := same _ (child_ne hv hn he)
  rw [hv.pagesOf_eq] at hn
  have keep : Kept S s s' 1 (as ++ c :: b :: bs) := fun q hq => same q (by rintro rfl; exact (List.nodup_cons.1 hn).1 hq)
  have flat {α : Type} (f : Nat → List α) : (as ++ c :: d :: bs).flatMap (fun c => f c.child) = (as ++ c :: b :: bs).flatMap fun c => f c.child := by simp [hd]
  have entries : entriesOf S s' 1 page = entriesOf S s 1 page := by
    rw [hshows.entriesOf_eq, hv.entriesOf_eq, ← keep.entries]; exact flat (entriesOf S s' 0)
  have pages : pagesOf S s' 1 page = pagesOf S s 1 page := by
    rw [hshows.pagesOf_eq, hv.pagesOf_eq, ← keep.pages]; exact congrArg _ (flat (pagesOf S s' 0))
  have hused : page ∈ pagesOf S s 1 page ++ rest := List.mem_append_left _ mem_pagesOf
  have hrest : page ∉ rest := fun h => (List.nodup_append.1 ha.nodup).2.2 _ mem_pagesOf _ h rfl
  have ⟨ha', hf'⟩ := ha.set_used hused v
  have hs' := (Keeps.refl s rest).set_other hrest v
  rw [← e] at ha' hf' hs'
  refine ⟨⟨hshows.treeOk_iff.2 ⟨by simp, ?_, ?_⟩, entries, pages ▸ ha', hs', by rw [e]; rfl, by rw [hpage, hw₂, hw₁]⟩, hf', ⟨d, hkey, hd, hshows.cells⟩, same⟩
  · have := hcells b (by simp)
    intro e he
    simp only [List.mem_append, List.mem_cons] at he
    rcases he with he | rfl | rfl | he
    · exact hcells e (by simp [he])
    · exact hcells _ (by simp)
    · subst hd'; exact ⟨by simpa using hk, by simp, rfl⟩
    · exact hcells e (by simp [he])
  · exact (keep.kids hkids).moveBound hd (hkey ▸ hlo) (hkey ▸ hhi) (hkey ▸ below c (by simp) ▸ hc) (hkey ▸ below b (by simp) ▸ hb)

/-- If a key is at the end of a full leaf, the leaf beside this one gets it if there is room. Else nothing is changed. -/
private theorem giveAway_ok {p : Page} (hp : At s p page) (h : TreeOk S s 1 page lo hi) (ha : Accounts S s (pagesOf S s 1 page ++ rest))
    (hcs : cellsOf (s.page page) = as ++ c :: bs) (hr : taken (as ++ c :: bs) + (S / 8 + 14) ≤ S - 16) (hk : key.size ≤ S / 8)
    (hlo : loAt lo as c ≤ key.list) (hhi : Under (hiAt hi bs) key.list) (hkey : ∀ e ∈ entriesOf S s 0 c.child, e.1 ≠ key.list)
    (hne : cellsOf (s.page c.child) ≠ []) :
    Post (giveAway (m := Model S) p as.length key new) s fun answer s' => (answer = none ∧ s' = s) ∨ ∃ q, answer = some q ∧
      SameTree S s s' 1 1 page lo hi rest ∧ freePages s' = freePages s ∧ q = (cellFor key.list (cellsOf (s'.page page))).child ∧
        taken (cellsOf (s'.page q)) + new ≤ S - 16 := by
  generalize hQ : (fun answer s' => _ ∨ _) = Q
  have hS := PageSize.ge (S := S)
  have hused (q) (hq : q ∈ pagesOf S s 1 page) : q ∈ pagesOf S s 1 page ++ rest := List.mem_append_left _ hq
  have ⟨hbounds, hchild, _⟩ := h.child hcs
  replace hchild : LeafOk S s c.child (loAt lo as c) (hiAt hi bs) := hchild
  rw [← hcs] at hr
  -- After the bound between two leaves has moved, the key belongs to the one that has room.
  have moved {as bs : List Cell} {a b : Cell} {k : ByteArray} {i : Nat} (hcs : cellsOf (s.page page) = as ++ a :: b :: bs) (hk : k.size ≤ S / 8)
      (hlo : loAt lo as a < k.list) (hhi : Under (hiAt hi bs) k.list) (ha' : ∀ e ∈ cellsOf (s.page a.child), e.key < k.list)
      (hb : ∀ e ∈ cellsOf (s.page b.child), k.list ≤ e.key) (hlo' : loAt lo as a ≤ key.list) (hhi' : Under (hiAt hi bs) key.list)
      (hi : i = if key.list < k.list then as.length else as.length + 1)
      (hroom : taken (cellsOf (s.page (if key.list < k.list then a else b).child)) + new ≤ S - 16) :
      Post (do moveBound (m := Model S) p (as.length + 1) k; let q ← childAt p i; return some q) s Q := by
    refine .seq (moveBound_ok hp h ha hcs (hcs ▸ hr) hk hlo hhi ha' hb) fun _ s' ⟨h', hf, ⟨d, hd, hd', hcs'⟩, same⟩ => ?_
    have hp' : At s' p page := ⟨hp.toNat, h'.size ▸ hp.lt⟩
    have hcell : cellFor key.list (cellsOf (s'.page page)) = if key.list < k.list then a else d := by
      rw [hcs', cellFor_divided (hcs' ▸ h'.tree.2) hlo' hhi', hd]
    have hne (e) (he : e ∈ as ++ a :: b :: bs) : e.child ≠ page := child_ne (hcs ▸ h.shows) (List.nodup_append.1 ha.nodup).1 he
    rw [hi, ← hQ]
    split <;> rename_i hside <;> simp only [hside, ite_true, ite_false] at hcell hroom ⊢
    · refine .step (childAt_cell hp' h'.tree hcs') (.pure (.inr ⟨_, rfl, h', hf, by rw [hcell], ?_⟩))
      rwa [same _ (hne a (by simp))]
    · rw [show as.length + 1 = (as ++ [a]).length by simp]
      refine .step (childAt_cell (as := as ++ [a]) hp' h'.tree (by simpa using hcs')) (.pure (.inr ⟨_, rfl, h', hf, by rw [hcell], ?_⟩))
      rwa [hd', same _ (hne b (by simp))]
  unfold giveAway
  refine .step (childAt_cell hp h hcs) ?_
  obtain ⟨l, hl, hpl, _⟩ := locate_ok (S := S) (ha.lt (hused _ (.tail _ (List.mem_flatMap.2 ⟨c, by simp [hcs], mem_pagesOf⟩)))).2 ha.size_le
  refine .step hl ?_
  refine .step (short_eq hpl (by omega)) ?_
  obtain ⟨place, ps, qs, hsearch, hsplit⟩ := searchFrom_ok (key := key) (first := 0) hpl hchild.node (Nat.zero_le _) hchild.sorted
  refine .step hsearch ?_
  dsimp only
  have hcount := length_cellsOf (s.page c.child)
  have hsorted := hchild.sorted
  split
  · -- The key is behind all others, of which `z` has the last one.
    obtain rfl : qs = [] := by
      have := hsplit.index
      rw [hsplit.eq, List.length_append] at hcount
      exact List.eq_nil_of_length_eq_zero (by omega)
    refine .seq (hasRoom_ok hp h ha hused) fun answer _ ⟨e, hanswer⟩ => ?_
    rw [e]
    split
    · obtain ⟨b, hb, hroom⟩ := hanswer ‹_›
      obtain ⟨bs, rfl⟩ : ∃ bs', bs = b :: bs' := by cases bs <;> simp_all
      obtain ⟨cs, z, hz⟩ : ∃ cs z, cellsOf (s.page c.child) = cs ++ [z] := ⟨_, _, (List.dropLast_concat_getLast hne).symm⟩
      have hzk : z.key < key.list := by
        have := hsplit.le z (by have := hsplit.eq; simp_all)
        have := hkey (z.key, z.content S s) (List.mem_map.2 ⟨z, by simp [hz], rfl⟩)
        grind
      have ⟨h₁, h₂, h₃⟩ := separator_ok (a := z.key.array) (b := key) (by simpa using hzk)
      rw [list_array] at h₁
      have ⟨hbounds, hb', _⟩ := h.child (as := as ++ [c]) (c := b) (bs := bs) (by simp [hcs])
      have hkb : key.list < b.key := hhi _ rfl
      have hside := List.not_lt.2 h₂
      rw [show countOf (s.page c.child) - 1 = cs.length by rw [← hcount, hz]; simp]
      refine .step (keyAt_behind hpl hchild.node hz) (moved hcs (Nat.le_trans h₃ hk) (List.lt_of_le_of_lt (hchild.lo z (by simp [hz])) h₁)
        (fun x hx => ?_) (fun e he => ?_) (fun e he => ?_) hlo (fun x hx => ?_) (by simp [hside]) (by simpa [hside] using hroom))
      · exact List.lt_of_le_of_lt h₂ (Std.lt_trans hkb (by simpa [loAt] using hbounds x hx))
      · rw [hz] at hsorted he
        rcases List.mem_append.1 he with he | he
        · exact Std.lt_trans ((List.pairwise_append.1 hsorted).2.2 e he z (by simp)) h₁
        · rwa [List.mem_singleton.1 he]
      · exact List.le_trans h₂ (List.le_trans (List.le_of_lt hkb) (by simpa [loAt] using LeafOk.lo hb' e he))
      · exact Std.lt_trans hkb (by simpa [loAt] using hbounds x hx)
    · exact .pure (hQ ▸ .inl ⟨rfl, rfl⟩)
  split
  · -- The key is before all others, of which `z` has the first one.
    rename_i hfirst
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfirst
    obtain rfl : ps = [] := List.eq_nil_of_length_eq_zero (by have := hsplit.index; omega)
    refine .seq (hasRoom_ok hp h ha hused) fun answer _ ⟨e, hanswer⟩ => ?_
    rw [e]
    split
    · obtain ⟨a, ha', hroom⟩ := hanswer ‹_›
      obtain ⟨as, rfl⟩ : ∃ as', as = as' ++ [a] := by
        obtain rfl | ⟨as, a', rfl⟩ := as.eq_nil_or_concat
        · simp at hfirst
        · simp [hcs] at ha'; exact ⟨as, by simp [ha']⟩
      obtain ⟨z, cs, hz⟩ := List.exists_cons_of_ne_nil hne
      have hkz : key.list < z.key := hsplit.lt z (by have := hsplit.eq; simp_all)
      have ⟨h₁, h₂, h₃⟩ := separator_ok (a := key) (b := z.key.array) (by simpa using hkz)
      rw [list_array] at h₂
      have ⟨hbounds, ha', _⟩ := h.child (as := as) (c := a) (bs := c :: bs) (by simp [hcs])
      have hac : loAt lo as a < c.key := hbounds _ rfl
      have hck : c.key ≤ key.list := by simpa [loAt] using hlo
      have hck' := List.lt_of_le_of_lt hck h₁
      rw [show (as ++ [a]).length = as.length + 1 by simp]
      refine .step (keyAt_behind (as := []) hpl hchild.node hz) (moved (by simpa using hcs) (Nat.le_trans h₃ ?_) (Std.lt_trans hac hck') (fun x hx => ?_)
        (fun e he => ?_) (fun e he => ?_) (Std.le_of_lt (Std.lt_of_lt_of_le hac hck)) hhi (by simp [h₁]) (by simpa [h₁] using hroom))
      · simpa [← length_list] using (hchild.entry z (by simp [hz])).key
      · exact List.lt_of_le_of_lt h₂ (hchild.hi z (by simp [hz]) x hx)
      · exact Std.lt_trans (LeafOk.hi ha' e he _ rfl) hck'
      · rw [hz] at hsorted he
        rcases List.mem_cons.1 he with rfl | he
        · exact h₂
        · exact List.le_trans h₂ (List.le_of_lt ((List.pairwise_cons.1 hsorted).1 e he))
    · exact .pure (hQ ▸ .inl ⟨rfl, rfl⟩)
  · exact .pure (hQ ▸ .inl ⟨rfl, rfl⟩)

/-- A page below `page` is divided, or it gives the key away. `c` is its cell, and there is room for another one beside it. The answer is the page in which the
key belongs then, and there is room in it. -/
theorem divide_ok {p : Page} {as bs : List Cell} {c : Cell} (hp : At s p page) (h : TreeOk S s (level + 1) page lo hi)
    (ha : Accounts S s (pagesOf S s (level + 1) page ++ rest)) (hf : 1 ≤ freePages s) (hcs : cellsOf (s.page page) = as ++ c :: bs)
    (hr : taken (as ++ c :: bs) + (S / 8 + 14) ≤ S - 16) (hk : key.size ≤ S / 8) (hlo : loAt lo as c ≤ key.list) (hhi : Under (hiAt hi bs) key.list)
    (hnew : level = 0 → 2 * new ≤ S - 16 ∧ ∀ e ∈ entriesOf S s 0 c.child, e.1 ≠ key.list)
    (hfull : S - 16 < taken (cellsOf (s.page c.child)) + roomFor S new level) :
    Post (divide (m := Model S) p as.length level key new) s fun q s' => SameTree S s s' (level + 1) (level + 1) page lo hi rest ∧
      freePages s ≤ freePages s' + 1 ∧ q = (cellFor key.list (cellsOf (s'.page page))).child ∧ taken (cellsOf (s'.page q)) + roomFor S new level ≤ S - 16 := by
  have hS := PageSize.ge (S := S)
  have hchild := (h.child hcs).2.1
  have hnode := hchild.shows.node
  have hused : c.child ∈ pagesOf S s (level + 1) page ++ rest := by
    rw [h.shows.pagesOf_eq, hcs]; exact .tail _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨c, by simp, mem_pagesOf⟩))
  have hne (h₀ : level = 0) : cellsOf (s.page c.child) ≠ [] := fun e => by
    have := hnew h₀; subst h₀; simp only [e, taken, sizes_nil, List.length_nil, roomFor] at hfull; omega
  unfold divide
  extract_lets go
  suffices divided : Post (go ()) s fun q s' => SameTree S s s' (level + 1) (level + 1) page lo hi rest ∧
      freePages s' + 1 = freePages s ∧ q = (cellFor key.list (cellsOf (s'.page page))).child ∧ taken (cellsOf (s'.page q)) + roomFor S new level ≤ S - 16 by
    replace divided := divided.mono fun q s' ⟨h, hf, h'⟩ => (⟨h, Nat.le_of_eq hf.symm, h'⟩ : _ ∧ freePages s ≤ freePages s' + 1 ∧ _)
    split
    · rename_i h₀
      subst h₀
      refine .seq (giveAway_ok hp h ha hcs hr hk hlo hhi (hnew rfl).2 (hne rfl)) fun answer s' q => ?_
      rcases q with ⟨rfl, rfl⟩ | ⟨q, rfl, h', hf', q⟩
      · exact divided
      · exact .pure ⟨h', by omega, q⟩
    · exact divided
  refine .step (childAt_cell hp h hcs) ?_
  obtain ⟨l, hl, hpl, _⟩ := locate_ok (S := S) (ha.lt hused).2 ha.size_le
  refine .step hl ?_
  refine .seq (load_ok hpl PageSize.le hnode) fun cells _ ⟨e, hcells⟩ => ?_
  rw [e]
  refine .seq (allocate_ok ha hf) fun right s₁ h₁ => ?_
  have ⟨ha₁, hs₁, _, hsize₁⟩ := h₁
  obtain ⟨r, hr₁, hpr, _⟩ := locate_ok (S := S) (ha₁.lt (.head _)).2 ha₁.size_le
  refine .step hr₁ ?_
  have hp₁ : At s₁ p page := ⟨hp.toNat, hsize₁ ▸ hp.lt⟩
  have hl₁ : At s₁ l c.child := ⟨hpl.toNat, hsize₁ ▸ hpl.lt⟩
  split
  · rename_i h₀
    subst h₀
    obtain ⟨hnew, hkey⟩ := hnew rfl
    have hv₁ := hs₁.page _ hused
    obtain ⟨place, ps, qs, hsearch, hsplit⟩ := searchFrom_ok (key := key) (first := 0) hl₁ (hv₁ ▸ hnode) (Nat.zero_le _)
      (by rw [hv₁]; exact LeafOk.sorted hchild)
    rw [hv₁, ← length_cellsOf, ← hcells.size] at hsearch
    rw [hv₁] at hsplit
    refine .step hsearch ?_
    have hindex : place.index ≤ (cellsOf (s.page c.child)).length := by rw [hsplit.eq, hsplit.index]; simp
    refine .seq (hcells.size ▸ hv₁ ▸ orderAt_ok hl₁ (hv₁ ▸ hnode) (hv₁ ▸ hindex)) fun order _ e => ?_
    rw [e]
    have same (q) (hq : q ∈ pagesOf S s 1 page) := hs₁.page q (List.mem_append_left _ hq)
    refine .seq (isInVain_ok hp₁ (h.congr same) ha₁ (pagesOf_congr same ▸ fun q hq => .tail _ (List.mem_append_left _ hq))) fun isInVain _ e => ?_
    rw [e]
    have hgood := Division.isGood_of (order := if isInVain then .none else order) hcells hindex (hne rfl) hnode.taken_le hnew
    rw [show S - 16 = capacity (Model S) from rfl] at hgood
    generalize Division.of cells place.index new (capacity (Model S)) (fillOf cells 0 place.index) (fillOf cells place.index cells.size) _ = d at hgood ⊢
    have ⟨hcut, hroom⟩ := Division.isGood_cells hcells hgood
    have ⟨hhalves, hside⟩ := leafHalves_ok hchild hcells hsplit hkey hlo hhi hk hcut hroom rfl
    exact writeHalves_ok h hcs hr hlo hhi hcells h₁ hp₁ hl₁ hpr hhalves (by simp only [hside]; cases d.toRight <;> rfl)
  · rename_i h₀
    obtain ⟨level, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₀
    have ⟨hlt, hhalves⟩ := innerHalves_ok (new := new) (key := key.list) hchild hcells hfull
    have := writeHalves_ok h hcs hr hlo hhi hcells h₁ hp₁ hl₁ hpr hhalves (answer := _) (by simp only [← compare_bytes_lt, ← compare_list]; rfl)
    simpa only [hlt, ite_true] using this

/-! ## A tree gets one more level -/

omit [PageSize S] in
/-- `makeNode_ok`, and that nothing in the page is taken any more. -/
private theorem makeNode_free {p : Page} {n : Nat} (hp : At s p n) (hS : 16 ≤ S) (hl : level < 65536) :
    Post (makeNode (m := Model S) p level) s fun _ s' => ∃ v, s' = s.set n v ∧ Shows S v level [] ∧ usedOf v = 0 ∧ v.word 8 = (s.page n).word 8 := by
  unfold makeNode
  refine .step (setShort_eq hp (by omega) hl) ?_
  refine .step (setShort_eq (hp.set ..) (by omega) (by omega)) ?_
  refine .step (setShort_eq (hp.set .. |>.set ..) (by omega) (by omega)) ?_
  refine .of_eq (setShort_eq (hp.set .. |>.set .. |>.set ..) (by omega) (by omega)) ?_
  simp only [Mem.set_set, Mem.set_page]
  refine ⟨_, rfl, ?_⟩
  generalize s.page n = v at *
  generalize hv' : View.patch _ 6 _ = v'
  have hcount : countOf v' = 0 := by subst hv'; read_patches
  have hused : usedOf v' = 0 := by subst hv'; read_patches
  have hgarbage : garbageOf v' = 0 := by subst hv'; read_patches
  have hlevel : levelOf v' = level := by subst hv'; read_patches
  have hword : v'.word 8 = v.word 8 := by subst hv'; read_patches
  have hcells : cellsOf v' = [] := by rw [cellsOf, hcount]; rfl
  exact ⟨⟨⟨by rw [hcells, hused]; exact ⟨by simpa using hS, nofun, nofun, nofun⟩, by rw [hcells, hused, hgarbage]; rfl⟩, hlevel, hcells⟩, hused, hword⟩

/-- What the first page has moves to a page below it. So there is much room in the first page. -/
theorem raise_ok (h : TreeOk S s level page lo hi) (hl : level < 65535) (hb : Under hi lo) (ha : Accounts S s (pagesOf S s level page ++ rest))
    (hf : 1 ≤ freePages s) :
    Post (raise (m := Model S) page) s fun _ s' => SameTree S s s' level (level + 1) page lo hi rest ∧ freePages s' + 1 = freePages s ∧
      taken (cellsOf (s'.page page)) + (S / 8 + 14) ≤ S - 16 := by
  have hS := PageSize.ge (S := S)
  have hv := h.shows
  have hpage : page ∈ pagesOf S s level page ++ rest := List.mem_append_left _ mem_pagesOf
  unfold raise
  obtain ⟨p, hp, hpp, _⟩ := locate_ok (S := S) (ha.lt hpage).2 ha.size_le
  refine .step hp ?_
  refine .step (short_eq hpp (by omega)) ?_
  rw [show (s.page page).short 0 = level from hv.level]
  refine .seq (allocate_ok ha hf) fun below s₁ ⟨ha₁, hs₁, hf₁, hsize₁⟩ => ?_
  obtain ⟨q, hq, hpq, _⟩ := locate_ok (S := S) (ha₁.lt (.head _)).2 ha₁.size_le
  refine .step hq ?_
  have hpp₁ : At s₁ p page := ⟨hpp.toNat, hsize₁ ▸ hpp.lt⟩
  have hv₁ := hs₁.page _ hpage
  refine .seq (copyNode_ok hpp₁ hpq (by omega) (hv₁ ▸ hv.node)) fun _ s₂ ⟨vq, e, hvq, hvq₁, hvq₂, _⟩ => ?_
  rw [hv₁] at hvq₁ hvq₂
  rw [e]
  refine .seq (makeNode_free (hpp₁.set ..) (by omega) (by omega)) fun _ s₃ ⟨v, e, hv', hused, hword⟩ => ?_
  rw [e]
  refine (insertCell_ok (as := []) (bs := []) ((hpp₁.set ..).set ..) PageSize.le (by rw [Mem.set_page]; exact hv'.node) (by rw [Mem.set_page]; exact hv'.cells)
    childCell_list ⟨by simp, by simp⟩ ?_).mono fun _ s' ⟨vp, e, hvp, hvp₁, hvp₂, _, hvp₃⟩ => ?_
  · rw [Mem.set_page, ← length_cellsOf, hv'.cells, hused]; simp [Cell.size]; omega
  have ⟨hbelow, hn⟩ := List.nodup_cons.1 ha₁.nodup
  have hne : page ≠ below := fun e => hbelow (e ▸ hpage)
  rw [Mem.set_page] at hvp₂ hvp₃
  rw [Mem.set_page_of_ne hne, hv₁] at hword
  rw [Mem.set_set] at e
  -- What the memory is now.
  have hp' : s'.page page = vp := by rw [e, Mem.set_page]
  have hq' : s'.page below = vq := by rw [e, Mem.set_page_of_ne hne.symm, Mem.set_page]
  have ⟨ha₂, hf₂⟩ := ha₁.set_used (.head _) vq
  have ⟨ha₃, hf₃⟩ := ha₂.set_used (.tail _ hpage) vp
  have hrest : page ∉ rest ∧ below ∉ rest := by rw [hv.pagesOf_eq] at hn hbelow; grind
  have hs₃ := ((hs₁.mono fun q hq => List.mem_append_right _ hq).set_other hrest.2 vq).set_other hrest.1 vp
  rw [← e] at ha₃ hf₃ hs₃
  have keep : Kept S s s' level (cellsOf (s.page page)) := fun q hq => by
    rw [hv.pagesOf_eq] at hn hbelow
    rw [e, Mem.set_page_of_ne (by grind), Mem.set_page_of_ne (by grind)]
    exact hs₁.page q (by rw [hv.pagesOf_eq]; exact .tail _ (List.mem_append_left _ hq))
  have ⟨tree, entries, pages⟩ := keep.tree (page := below) (hv.treeOk_iff.1 h) (hq' ▸ ⟨hvq, hvq₂.trans hv.level, hvq₁⟩)
  have hd : (⟨[], wordBytes below, false⟩ : Cell).child = below := child_wordBytes (by have := hpq.lt; have := ha₁.size_le; omega)
  have hv' : Shows S (s'.page page) (level + 1) [⟨[], wordBytes below, false⟩] := hp' ▸ ⟨hvp, hvp₂.trans hv'.level, hvp₁⟩
  refine ⟨⟨hv'.treeOk_iff.2 ⟨by simp, by simp, kidsOk_one.2 ⟨hb, by rw [hd]; exact tree⟩⟩, ?_, ha₃.perm ?_, hs₃,
    by rw [e]; exact hsize₁, by rw [hp', hvp₃, hword]⟩, by omega, ?_⟩
  · rw [hv'.entriesOf_eq, List.flatMap_singleton, Cell.entriesIn, hd, entries, ← hv.entriesOf_eq]
  · rw [hv'.pagesOf_eq, List.flatMap_singleton, Cell.pagesIn, hd, pages, hv.pagesOf_eq]
    exact .swap ..
  · rw [hv'.cells]; simp [taken, Cell.size]; omega

/-! ## Room is made for an entry -/

section
omit [PageSize S]

theorem SameTree.refl (h : TreeOk S s level page lo hi) (ha : Accounts S s (pagesOf S s level page ++ rest)) : SameTree S s s level level page lo hi rest :=
  ⟨h, rfl, ha, .refl .., rfl, rfl⟩

theorem SameTree.trans {s'' : Mem} {level' level'' : Nat} (h : SameTree S s s' level level' page lo hi rest)
    (h' : SameTree S s' s'' level' level'' page lo hi rest) : SameTree S s s'' level level'' page lo hi rest :=
  ⟨h'.tree, h'.entries.trans h.entries, h'.accounts, h.keeps.trans h'.keeps, h'.size.trans h.size, h'.first.trans h.first⟩

end

omit [PageSize S] in
/-- What is done to the tree below a cell is done to the whole tree. The other pages of this stay as they are. -/
theorem SameTree.child {as bs : List Cell} {c : Cell} (h : TreeOk S s (level + 1) page lo hi) (ha : Accounts S s (pagesOf S s (level + 1) page ++ rest))
    (hcs : cellsOf (s.page page) = as ++ c :: bs) :
    ∃ others, page ∈ others ∧ Accounts S s (pagesOf S s level c.child ++ others) ∧
      ∀ s', SameTree S s s' level level c.child (loAt lo as c) (hiAt hi bs) others → SameTree S s s' (level + 1) (level + 1) page lo hi rest := by
  obtain ⟨_, hc, others, hpages, hback⟩ := h.child hcs
  refine ⟨page :: others ++ rest, .head _, ha.perm ?_, fun s' hs' => ?_⟩
  · rw [← List.append_assoc]; exact hpages.append_right rest
  · have keep (q) (hq : q ∈ page :: others) := hs'.keeps.page q (List.mem_append_left _ hq)
    have ⟨tree, entries, _, pages⟩ := hback s' keep hs'.tree
    refine ⟨tree, ?_, hs'.accounts.perm ?_, hs'.keeps.mono fun q hq => List.mem_append_right _ hq, hs'.size, by rw [keep page (.head _)]⟩
    · rw [entries, hs'.entries, ← (hback s (fun _ _ => rfl) hc).2.1]
    · rw [← List.append_assoc]; exact (pages.append_right rest).symm

omit [PageSize S] in
/-- `makeRoom` asks for this much room in a page. -/
private theorem roomFor_eq : (if level = 0 then new else maxChildFill (Model S)) = roomFor S new level := by cases level <;> rfl

/-- Pages are divided on the way down to the leaf for a key, so that this has room for a new entry. -/
theorem makeRoomFrom_ok (h : TreeOk S s level page lo hi) (ha : Accounts S s (pagesOf S s level page ++ rest)) (hf : level ≤ freePages s)
    (hr : taken (cellsOf (s.page page)) + roomFor S new level ≤ S - 16) (hk : key.size ≤ S / 8) (hlo : lo ≤ key.list) (hhi : Under hi key.list)
    (hnew : 2 * new ≤ S - 16) (hkey : ∀ e ∈ entriesOf S s level page, e.1 ≠ key.list) :
    Post (makeRoomFrom (m := Model S) key new level page) s fun _ s' => SameTree S s s' level level page lo hi rest ∧ freePages s ≤ freePages s' + level ∧
      taken (cellsOf (s'.page (leafOf s' key.list level page))) + new ≤ S - 16 := by
  induction level generalizing s page lo hi rest with
  | zero => exact .pure ⟨.refl h ha, Nat.le_refl _, hr⟩
  | succ level ih =>
    have hS := PageSize.ge (S := S)
    -- How it goes on when there is room in the page below for the key.
    have go (s₁) (h₁ : SameTree S s s₁ (level + 1) (level + 1) page lo hi rest) (hf₁ : freePages s ≤ freePages s₁ + 1)
        (hr₁ : taken (cellsOf (s₁.page (cellFor key.list (cellsOf (s₁.page page))).child)) + roomFor S new level ≤ S - 16) :
        Post (makeRoomFrom (m := Model S) key new level (cellFor key.list (cellsOf (s₁.page page))).child) s₁ fun _ s' =>
          SameTree S s s' (level + 1) (level + 1) page lo hi rest ∧ freePages s ≤ freePages s' + (level + 1) ∧
          taken (cellsOf (s'.page (leafOf s' key.list (level + 1) page))) + new ≤ S - 16 := by
      obtain ⟨as, c, bs, hcs, hc, hlo₁, hhi₁⟩ := KidsOk.split_cellFor h₁.tree.2 h₁.tree.1.nonempty hlo hhi
      obtain ⟨others, hpage, ha₁, hback⟩ := SameTree.child h₁.tree h₁.accounts hcs
      have hkey₁ : ∀ e ∈ entriesOf S s₁ level c.child, e.1 ≠ key.list := fun e he =>
        hkey e (h₁.entries ▸ List.mem_flatMap.2 ⟨c, by simp [hcs], he⟩)
      rw [hc] at hr₁ ⊢
      refine (ih (h₁.tree.child hcs).2.1 ha₁ (by omega) hr₁ hlo₁ hhi₁ hkey₁).mono fun _ s₂ ⟨h₂, hf₂, hr₂⟩ => ⟨h₁.trans (hback s₂ h₂), by omega, ?_⟩
      rwa [leafOf, h₂.keeps.page page hpage, hc]
    have hcount : 1 ≤ countOf (s.page page) := by rw [← length_cellsOf]; exact List.length_pos_iff.2 h.1.nonempty
    unfold makeRoomFrom
    obtain ⟨p, hp, hpp, _⟩ := locate_ok (S := S) (ha.lt (List.mem_append_left _ mem_pagesOf)).2 ha.size_le
    refine .step hp ?_
    refine .step (short_eq hpp (by omega)) ?_
    obtain ⟨place, as, bs, hsearch, hsplit⟩ := searchFrom_ok (key := key) hpp h.1.node hcount (KidsOk.sorted h.2).1
    refine .step hsearch ?_
    -- The last of the cells up to the key is the one below which this belongs.
    obtain ⟨as, c, rfl⟩ : ∃ as' c, as = as' ++ [c] :=
      have hne : as ≠ [] := List.length_pos_iff.1 hsplit.first_le
      ⟨as.dropLast, as.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
    have hcs : cellsOf (s.page page) = as ++ c :: bs := by rw [hsplit.eq, List.append_assoc]; rfl
    rw [show place.index - 1 = as.length by rw [hsplit.index]; simp]
    refine .step (childAt_cell hpp h hcs) ?_
    have hused : c.child ∈ pagesOf S s (level + 1) page := .tail _ (List.mem_flatMap.2 ⟨c, by simp [hcs], mem_pagesOf⟩)
    obtain ⟨q, hq, hpq, _⟩ := locate_ok (S := S) (ha.lt (List.mem_append_left _ hused)).2 ha.size_le
    refine .step hq ?_
    refine .step (fill_eq hpq (by omega) (h.child hcs).2.1.shows.node) ?_
    have hlo₁ : loAt lo as c ≤ key.list := by
      unfold loAt; split
      · exact hlo
      · exact hsplit.le c (by cases as <;> simp_all)
    rw [roomFor_eq, show capacity (Model S) = S - 16 from rfl]
    split
    · have hhi₁ : Under (hiAt hi bs) key.list := by
        cases bs with
        | nil => exact hhi
        | cons b bs => rintro _ ⟨⟩; exact hsplit.lt b (.head _)
      refine .seq (divide_ok hpp h ha (by omega) hcs (hcs ▸ hr) hk hlo₁ hhi₁ ?_ (by omega)) fun q s₁ ⟨h₁, hf₁, hq, hr₁⟩ => ?_
      · rintro rfl; exact ⟨hnew, fun e he => hkey e (List.mem_flatMap.2 ⟨c, by simp [hcs], he⟩)⟩
      · subst hq; exact (go s₁ h₁ (by omega) hr₁).seq fun _ _ h => .pure h
    · have hcell : cellFor key.list (cellsOf (s.page page)) = c := by
        rw [hcs]; exact cellFor_eq (hcs ▸ h.2) (fun hne => by simpa only [loAt, hne, ite_false] using hlo₁) hsplit.lt
      have := go s (.refl h ha) (by omega) (by rw [hcell]; omega)
      rwa [hcell] at this

theorem makeRoom_ok (h : TreeOk S s level page lo hi) (hl : level < 65535) (hb : Under hi lo) (ha : Accounts S s (pagesOf S s level page ++ rest))
    (hf : level + 2 ≤ freePages s)
    (hk : key.size ≤ S / 8) (hlo : lo ≤ key.list) (hhi : Under hi key.list) (hnew : 2 * new ≤ S - 16) (hkey : ∀ e ∈ entriesOf S s level page, e.1 ≠ key.list) :
    Post (makeRoom (m := Model S) page key new) s fun _ s' => ∃ level', level' ≤ level + 1 ∧ SameTree S s s' level level' page lo hi rest ∧
      freePages s ≤ freePages s' + (level + 2) ∧ taken (cellsOf (s'.page (leafOf s' key.list level' page))) + new ≤ S - 16 := by
  have hS := PageSize.ge (S := S)
  have hv := h.shows
  unfold makeRoom
  obtain ⟨p, hp, hpp, _⟩ := locate_ok (S := S) (ha.lt (List.mem_append_left _ mem_pagesOf)).2 ha.size_le
  refine .step hp ?_
  refine .step (short_eq hpp (by omega)) ?_
  refine .step (fill_eq hpp (by omega) hv.node) ?_
  rw [show (s.page page).short 0 = level from hv.level, roomFor_eq, show capacity (Model S) = S - 16 from rfl]
  split
  · refine .seq (raise_ok h hl hb ha (by omega)) fun _ s₁ ⟨h₁, hf₁, hr₁⟩ => ?_
    refine (makeRoomFrom_ok h₁.tree h₁.accounts (by omega) hr₁ hk hlo hhi hnew (h₁.entries ▸ hkey)).mono fun _ s₂ ⟨h₂, hf₂, hr₂⟩ => ?_
    exact ⟨level + 1, Nat.le_refl _, h₁.trans h₂, by omega, hr₂⟩
  · refine (makeRoomFrom_ok h ha (by omega) (by omega) hk hlo hhi hnew hkey).mono fun _ s₂ ⟨h₂, hf₂, hr₂⟩ => ?_
    exact ⟨level, by omega, h₂, by omega, hr₂⟩

end IC.StableTree

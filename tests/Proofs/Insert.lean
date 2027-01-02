/-
A key gets a value (IC/StableTree/Basic.lean).

An insertion changes the leaf for its key. `TreeOk.atKey` says what this means for the whole tree, and `StoreOk.changes` what a change of one tree means
for the store. `Step` is what holds between the parts of an insertion.
-/
import Proofs.Join
import Proofs.Find

namespace IC.StableTree

section
variable {S n level root : Nat} {s s' : Mem} {roots others : List Nat} {k v : Bytes} {es low mid high : List (Bytes × Bytes)} {as as₀ ds bs : List Cell}
  {c : Cell} {p : Page} {place : Place} {key value cell : ByteArray}

/-! ## Lists of entries

`low` are the entries before a key, `mid` those with this key, and `high` the ones behind it. -/

private theorem put_around (hl : ∀ e ∈ low, e.1 < k) (hm : ∀ e ∈ mid, e.1 = k) (hh : ∀ e ∈ high, k < e.1) :
    put k v (low ++ (mid ++ high)) = low ++ (k, v) :: high := by
  simp only [put, List.filter_append, List.filter_eq_self.2 (show ∀ e ∈ low, decide (e.1 < k) = true by grind),
    List.filter_eq_self.2 (show ∀ e ∈ high, decide (k < e.1) = true by grind), List.filter_eq_nil_iff.2 (show ∀ e ∈ low, ¬decide (k < e.1) = true by grind),
    List.filter_eq_nil_iff.2 (show ∀ e ∈ mid, ¬decide (e.1 < k) = true by grind), List.filter_eq_nil_iff.2 (show ∀ e ∈ mid, ¬decide (k < e.1) = true by grind),
    List.filter_eq_nil_iff.2 (show ∀ e ∈ high, ¬decide (e.1 < k) = true by grind), List.append_nil, List.nil_append]

private theorem without_around (hl : ∀ e ∈ low, e.1 < k) (hm : ∀ e ∈ mid, e.1 = k) (hh : ∀ e ∈ high, k < e.1) :
    without k (low ++ (mid ++ high)) = low ++ high := by
  simp only [without, List.filter_append, List.filter_eq_self.2 (show ∀ e ∈ low, decide (e.1 ≠ k) = true by grind),
    List.filter_eq_self.2 (show ∀ e ∈ high, decide (e.1 ≠ k) = true by grind), List.filter_eq_nil_iff.2 (show ∀ e ∈ mid, ¬decide (e.1 ≠ k) = true by grind),
    List.nil_append]

private theorem look_around (hl : ∀ e ∈ low, e.1 < k) (hm : ∀ e ∈ mid, e.1 = k) (hh : ∀ e ∈ high, k < e.1) :
    look k (low ++ (mid ++ high)) = mid.head?.map (·.2) := by
  rw [look, List.find?_append, List.find?_append, List.find?_eq_none.2 (show ∀ e ∈ low, ¬decide (e.1 = k) = true by grind),
    List.find?_eq_none.2 (show ∀ e ∈ high, ¬decide (e.1 = k) = true by grind)]
  cases mid <;> simp_all

private theorem put_without : put k v (without k es) = put k v es := by
  have h₁ (e : Bytes × Bytes) : (decide (e.1 < k) && decide (e.1 ≠ k)) = decide (e.1 < k) := by grind
  have h₂ (e : Bytes × Bytes) : (decide (k < e.1) && decide (e.1 ≠ k)) = decide (k < e.1) := by grind
  simp only [put, without, List.filter_filter, h₁, h₂]

private theorem look_eq_none : look k es = none ↔ ∀ e ∈ es, e.1 ≠ k := by simp [look, List.find?_eq_none]

private theorem ne_of_mem_without : ∀ e ∈ without k es, e.1 ≠ k := by simp [without]

private theorem without_of_look (h : look k es = none) : without k es = es := List.filter_eq_self.2 (by simpa using look_eq_none.1 h)

/-! ## The leaf for a key -/

private theorem flatMap_same {α : Type} {f g : α → List Nat} {l : List α} (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  rw [List.flatMap_def, List.map_congr_left h, List.flatMap_def]

private theorem EntryOk.same (h : EntryOk S s c) (hp : ∀ q ∈ c.pages S s, s'.page q = s.page q) : EntryOk S s' c :=
  ⟨h.key, h.small, fun ho => Cell.pages_congr hp ▸ h.outside ho, h.large⟩

private theorem leafNode_ok (h : TreeOk S s level root [] none) (hn : leafOf s k level root = n) :
    n ∈ pagesOf S s level root ∧ ∃ lo hi, LeafOk S s n lo hi := by
  subst hn
  obtain ⟨lo, hi, _, _, _, _, _, _, _, _, leaf, _, _, _, _, hp, _⟩ := h.leaf (key := k) (List.nil_le k) nofun
  exact ⟨hp.mem_iff.2 (List.mem_append_left _ mem_pagesOf), lo, hi, leaf⟩

/-- A tree as the leaf for a key divides it. The leaf has the cells `as ++ (ds ++ bs)`, and those in the middle have the key. If it gets other ones there,
the tree gets their entries, and all else stays. -/
private theorem TreeOk.atKey (h : TreeOk S s level root [] none) (hn : leafOf s k level root = n) (hcs : cellsOf (s.page n) = as ++ (ds ++ bs))
    (has : ∀ c ∈ as, c.key < k) (hbs : ∀ c ∈ bs, k < c.key) :
    ∃ low high rest, (∀ e ∈ low, e.1 < k) ∧ (∀ e ∈ high, k < e.1) ∧
      entriesOf S s level root = low ++ (ds.map (fun c => (c.key, c.content S s)) ++ high) ∧
      (root = n ∨ root ∈ rest) ∧ (pagesOf S s level root).Perm (n :: (ds.flatMap (Cell.pages S s) ++ rest)) ∧
      ∀ (s' : Mem) (es : List Cell), (∀ q ∈ rest, s'.page q = s.page q) → NodeOk S (s'.page n) → levelOf (s'.page n) = 0 →
        cellsOf (s'.page n) = as ++ (es ++ bs) → es.length ≤ 1 → (∀ c ∈ es, c.key = k ∧ EntryOk S s' c) →
        TreeOk S s' level root [] none ∧ entriesOf S s' level root = low ++ (es.map (fun c => (c.key, c.content S s')) ++ high) ∧
        (pagesOf S s' level root).Perm (n :: (es.flatMap (Cell.pages S s') ++ rest)) ∧
        (es.map Cell.key = ds.map Cell.key → leavesOf s' level root = leavesOf s level root) := by
  obtain ⟨lo, hi, before, behind, before', behind', rest, hlo, hhi, hroot, leaf, he, hbefore, hbehind, hl, hp, back⟩ :=
    h.leaf (key := k) (List.nil_le k) nofun
  have hroot : root = n ∨ root ∈ rest := by
    cases level with
    | zero => exact .inl hn
    | succ => exact .inr (hroot (Nat.succ_pos _))
  subst hn
  generalize leafOf s k level root = n at *
  refine ⟨before ++ as.map (fun c => (c.key, c.content S s)), bs.map (fun c => (c.key, c.content S s)) ++ behind,
    as.flatMap (Cell.pages S s) ++ (bs.flatMap (Cell.pages S s) ++ rest), ?_, ?_, ?_, hroot.imp_right (by simp +contextual), ?_, ?_⟩
  · intro e he
    simp only [List.mem_append, List.mem_map] at he
    grind
  · intro e he
    simp only [List.mem_append, List.mem_map] at he
    grind [Under]
  · simp only [he, entriesOf, hcs, List.map_append, List.append_assoc]
  · refine hp.trans (List.perm_iff_count.2 fun q => ?_)
    simp only [pagesOf, hcs, List.flatMap_append, List.count_append, List.count_cons]
    omega
  · intro s' es same node hlevel hcs' hlen hes
    -- The cells before the key and behind it are the same ones, with the same values.
    have pages (c) (hc : c ∈ as ∨ c ∈ bs) : ∀ q ∈ c.pages S s, s'.page q = s.page q := fun q hq => same q <| by
      simp only [List.mem_append, List.mem_flatMap]
      exact hc.elim (fun hc => .inl ⟨c, hc, hq⟩) fun hc => .inr (.inl ⟨c, hc, hq⟩)
    have old (c) (hc : c ∈ as ∨ c ∈ bs) : c ∈ cellsOf (s.page n) := by
      simp only [hcs, List.mem_append]
      exact hc.imp_right .inr
    have all {P : Cell → Prop} (h : ∀ c, c ∈ as ∨ c ∈ bs → P c) (h' : ∀ c ∈ es, P c) : ∀ c ∈ cellsOf (s'.page n), P c := by
      simp only [hcs', List.mem_append]
      grind
    have leaf' : LeafOk S s' n lo hi := by
      refine ⟨node, hlevel, ?_, all (fun c hc => leaf.lo c (old c hc)) fun c hc => (hes c hc).1 ▸ hlo,
        all (fun c hc => leaf.hi c (old c hc)) fun c hc => (hes c hc).1 ▸ hhi,
        all (fun c hc => (leaf.entry c (old c hc)).same (pages c hc)) fun c hc => (hes c hc).2⟩
      have sorted := leaf.sorted
      have : es.Pairwise fun a b => a.key < b.key := by
        match es, hlen with
        | [], _ => exact .nil
        | [c], _ => exact List.pairwise_singleton _ c
      simp only [hcs, hcs', List.pairwise_append] at sorted ⊢
      grind
    obtain ⟨tree, _, he', hl', hp'⟩ := back s' (fun q hq => same q (List.mem_append_right _ (List.mem_append_right _ hq))) leaf'
    refine ⟨tree, ?_, ?_, fun hk => ?_⟩
    · rw [he', entriesOf, hcs', List.map_append, List.map_append,
        List.map_congr_left (l := as) fun c hc => by rw [Cell.content_congr (pages c (.inl hc))],
        List.map_congr_left (l := bs) fun c hc => by rw [Cell.content_congr (pages c (.inr hc))]]
      simp only [List.append_assoc]
    · have h₁ : as.flatMap (Cell.pages S s') = as.flatMap (Cell.pages S s) := flatMap_same fun c hc => Cell.pages_congr (pages c (.inl hc))
      have h₂ : bs.flatMap (Cell.pages S s') = bs.flatMap (Cell.pages S s) := flatMap_same fun c hc => Cell.pages_congr (pages c (.inr hc))
      refine hp'.trans (List.perm_iff_count.2 fun q => ?_)
      simp only [pagesOf, hcs', List.flatMap_append, List.count_append, List.count_cons, h₁, h₂]
      omega
    · simp only [hl', hl, leavesOf, hcs, hcs', List.map_append, hk]

/-- What `find` says: the leaf for a key has this number and this handle, and this is the place in it. The cells up to there are `as`, the others `bs`. -/
private structure Found (s : Mem) (level root : Nat) (k : Bytes) (n : Nat) (p : Page) (place : Place) (as bs : List Cell) : Prop where
  leaf : leafOf s k level root = n
  handle : At s p n
  splits : Splits (cellsOf (s.page n)) 0 k place as bs

private theorem Found.same (f : Found s level root k n p place as bs) (h : TreeOk S s level root [] none)
    (hp : ∀ q ∈ pagesOf S s level root, s'.page q = s.page q) (hs : s.size ≤ s'.size) : Found s' level root k n p place as bs :=
  ⟨(leafOf_congr hp h).trans f.leaf, ⟨f.handle.toNat, Nat.lt_of_lt_of_le f.handle.lt hs⟩, hp n (leafNode_ok h f.leaf).1 ▸ f.splits⟩

/-- A key that is found has the cell `c`, behind the cells `as`. -/
private structure Old (S : Nat) (s : Mem) (level root : Nat) (k : Bytes) (n : Nat) (place : Place) (as : List Cell) (c : Cell) (bs : List Cell) : Prop where
  index : place.index - 1 = as.length
  cells : cellsOf (s.page n) = as ++ c :: bs
  before : ∀ c ∈ as, c.key < k
  key : c.key = k
  entry : EntryOk S s c
  look : look k (entriesOf S s level root) = some (c.content S s)
  length_put : ∀ v, (put k v (entriesOf S s level root)).length = (entriesOf S s level root).length

private theorem Found.old (f : Found s level root k n p place as₀ bs) (h : TreeOk S s level root [] none) (hf : place.isFound = true) :
    ∃ as c, Old S s level root k n place as c bs := by
  obtain ⟨_, _, _, leaf⟩ := leafNode_ok h f.leaf
  obtain ⟨as, c, rfl, _, hc⟩ := f.splits.found hf
  have hcs : cellsOf (s.page n) = as ++ c :: bs := f.splits.eq.trans (List.append_assoc ..)
  have has : ∀ c ∈ as, c.key < k := by
    have := leaf.sorted
    simp only [hcs, List.pairwise_append] at this
    grind
  obtain ⟨low, high, _, hlow, hhigh, hes, _⟩ := h.atKey (ds := [c]) f.leaf hcs has f.splits.lt
  refine ⟨as, c, by simp [f.splits.index], hcs, has, hc, leaf.entry c (by simp [hcs]), ?_, fun v => ?_⟩
  · rw [hes, look_around hlow (by simpa using hc) hhigh]; rfl
  · rw [hes, put_around hlow (by simpa using hc) hhigh]; simp

/-- A key that is not found is not in the tree. -/
private theorem Found.new (f : Found s level root k n p place as bs) (h : TreeOk S s level root [] none) (hf : place.isFound = false) :
    look k (entriesOf S s level root) = none ∧ ∀ v, (put k v (entriesOf S s level root)).length = (entriesOf S s level root).length + 1 := by
  obtain ⟨low, high, _, hlow, hhigh, hes, _⟩ := h.atKey (ds := []) f.leaf f.splits.eq (f.splits.notFound hf) f.splits.lt
  refine ⟨?_, fun v => ?_⟩
  · rw [hes, look_around hlow (by simp) hhigh]; rfl
  · rw [hes, put_around hlow (by simp) hhigh]; simp [Nat.add_assoc]

/-! ## The cell of a new entry -/

/-- These bytes are a cell that a leaf can have, with this key and this value. -/
private structure IsEntry (S : Nat) (s : Mem) (key value cell : ByteArray) (c : Cell) : Prop where
  bytes : cell.list = c.bytes
  fits : c.Fits
  key : c.key = key.list
  content : c.content S s = value.list
  entry : EntryOk S s c

private theorem IsEntry.same (h : IsEntry S s key value cell c) (hp : ∀ q ∈ c.pages S s, s'.page q = s.page q) : IsEntry S s' key value cell c :=
  ⟨h.bytes, h.fits, h.key, (Cell.content_congr hp).trans h.content, h.entry.same hp⟩

private theorem IsEntry.size (h : IsEntry S s key value cell c) : cell.size = c.size := by rw [← length_list, h.bytes, c.length_bytes]

private theorem isTooLarge_iff {k v : Nat} : isTooLarge (Model S) k v ↔ S - 16 < 2 * (6 + k + v) := by simp [isTooLarge, capacity, Memory.pageSize]

private theorem wantedRoom_ok (h : 2 * n ≤ S - 16) : n ≤ wantedRoom (Model S) n ∧ 2 * wantedRoom (Model S) n ≤ S - 16 := by
  simp only [wantedRoom, capacity, Memory.pageSize]; omega

variable [PageSize S]

private theorem smallCell_ok (hk : key.size ≤ S / 8) (hs : ¬isTooLarge (Model S) key.size value.size) :
    IsEntry S s key value (entryCell key value false) ⟨key.list, value.list, false⟩ := by
  have := PageSize.le (S := S)
  rw [isTooLarge_iff] at hs
  refine ⟨entryCell_list, ⟨?_, ?_⟩, rfl, rfl, ?_, ?_, nofun, nofun⟩ <;> simp only [Cell.size, length_list, Bool.false_eq_true, ite_false] <;> omega

/-- The cell is made, after a large value has got pages of its own. `f` is what follows. -/
private theorem newCell_ok {β : Type} {f : ByteArray → Model S β} {Q : β → Mem → Prop} {used : List Nat} (h : Accounts S s used) (hk : key.size ≤ S / 8)
    (hf : n + (if isTooLarge (Model S) key.size value.size then piecesOf (Model S) value.size else 0) < freePages s)
    (next : ∀ cell c s', IsEntry S s' key value cell c → Accounts S s' (c.pages S s' ++ used) → Keeps s s' used → n < freePages s' → Post (f cell) s' Q) :
    Post (if isTooLarge (Model S) key.size value.size then do
        let outside ← writeOutside value
        let cell ← pure (entryCell key outside true)
        f cell
      else do
        let cell ← pure (entryCell key value false)
        f cell) s Q := by
  have := PageSize.le (S := S)
  have := PageSize.ge (S := S)
  split
  · rename_i hs
    rw [ite_eq_left hs] at hf
    rw [isTooLarge_iff] at hs
    refine .seq (writeOutside_ok key.list h (by omega) (by omega)) fun outside s' ⟨hsize, keeps, _, free, hsize', _, ok, content, accounts⟩ => ?_
    refine .step rfl (next _ ⟨key.list, outside.list, true⟩ s' ?_ accounts keeps (by omega))
    refine ⟨entryCell_list, ⟨?_, ?_⟩, rfl, content, ?_, ?_, ok, fun _ => ?_⟩ <;> simp only [Cell.size, length_list, hsize, hsize', ite_true] <;> omega
  · rename_i hs
    rw [ite_eq_right hs] at hf
    exact .step rfl (next _ _ s (smallCell_ok hk hs) h (.refl ..) hf)

/-! ## One tree of a store -/

/-- The pages of all trees of a store but one. -/
private def otherPages (S : Nat) (s : Mem) (roots : List Nat) (root : Nat) : List Nat := (roots.erase root).flatMap (treePages S s)

omit [PageSize S] in
private theorem StoreOk.accounts_tree (h : StoreOk S s roots) (hr : root ∈ roots) : Accounts S s (treePages S s root ++ otherPages S s roots root) :=
  h.accounts.perm ((List.perm_cons_erase hr).flatMap_right _)

omit [PageSize S] in
/-- If the pages of the other trees stay as they are, and this tree is a good one again, so is the store. -/
private theorem StoreOk.changes (h : StoreOk S s roots) (hr : root ∈ roots) (tree : RootOk S s' root)
    (accounts : Accounts S s' (treePages S s' root ++ otherPages S s roots root)) (leaves : Leaves s s' (otherPages S s roots root)) (room : 1 ≤ freePages s')
    (moves : ∀ r, s.moves r ≤ s'.moves r) (stays : Stays s s' root) : Changes S s s' roots root := by
  have pages {r : Nat} (hr : r ∈ roots.erase root) : ∀ q ∈ treePages S s r, s'.page q = s.page q := fun q hq =>
    leaves.page q (List.mem_flatMap.2 ⟨r, hr, hq⟩)
  have same {r : Nat} (hr : r ∈ roots.erase root) := (h.root r (List.mem_of_mem_erase hr)).congr (pages hr)
  have other {r : Nat} (hr : r ∈ roots) (hne : r ≠ root) : r ∈ roots.erase root := (List.mem_erase_of_ne hne).2 hr
  refine ⟨⟨?_, fun r hr => ?_, room⟩, fun r hr hne => entries_of_pages (pages (other hr hne)) rfl, fun r hr => ?_, leaves.limit⟩
  · have : (roots.erase root).flatMap (treePages S s') = otherPages S s roots root := flatMap_same fun r hr => (same hr).2
    exact accounts.perm (this ▸ ((List.perm_cons_erase hr).flatMap_right (treePages S s')).symm)
  · by_cases hne : r = root
    · exact hne ▸ tree
    · exact (same (other hr hne)).1
  · by_cases hne : r = root
    · exact hne ▸ stays
    · exact .of_pages (pages (other hr hne)) rfl (moves r)

omit [PageSize S] in
/-- If all pages in use stay as they are, so do the trees. -/
private theorem StoreOk.kept (h : StoreOk S s roots) (hr : root ∈ roots) (accounts : Accounts S s' (treePages S s root ++ otherPages S s roots root))
    (keeps : Keeps s s' (treePages S s root ++ otherPages S s roots root)) (room : 1 ≤ freePages s') :
    Changes S s s' roots root ∧ entries S s' root = entries S s root := by
  have same : ∀ q ∈ treePages S s root, s'.page q = s.page q := fun q hq => keeps.page q (List.mem_append_left _ hq)
  have moves (r : Nat) : s.moves r ≤ s'.moves r := Nat.le_of_eq (by rw [keeps.moves])
  obtain ⟨tree, pages⟩ := (h.root root hr).congr same
  exact ⟨h.changes hr tree (pages ▸ accounts) ⟨fun q hq => keeps.page q (List.mem_append_right _ hq), keeps.limit, keeps.size⟩ room moves
    (.of_pages same rfl (moves root)), entries_of_pages same rfl⟩

omit [PageSize S] in
private theorem StoreOk.unchanged (h : StoreOk S s roots) : Changes S s s roots root :=
  ⟨h, fun _ _ _ => rfl, fun _ _ => ⟨Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩, rfl⟩

omit [PageSize S] in
private theorem Changes.append {s'' : Mem} (h : Changes S s s' roots root) (h' : Changes S s' s'' roots root) : Changes S s s'' roots root := by
  refine ⟨h'.store, fun r hr hne => (h'.others r hr hne).trans (h.others r hr hne), fun r hr => ?_, h'.limit.trans h.limit⟩
  have ⟨m, p⟩ := h.stays r hr
  have ⟨m', p'⟩ := h'.stays r hr
  exact ⟨Nat.le_trans m m', fun e => ⟨(p' (by omega)).1.trans (p (by omega)).1, (p' (by omega)).2.trans (p (by omega)).2⟩⟩

/-! ## The parts of an insertion -/

/-- What holds after each part: the tree is a good one with these entries, and all else that is in use is as it was. -/
private structure Step (S : Nat) (s s' : Mem) (others : List Nat) (level root : Nat) (es : List (Bytes × Bytes)) : Prop where
  tree : TreeOk S s' level root [] none
  entries : entriesOf S s' level root = es
  accounts : Accounts S s' (pagesOf S s' level root ++ others)
  keeps : Keeps s s' others

omit [PageSize S] in
private theorem TreeOk.level_first (h : TreeOk S s level root [] none) : levelOf (s.page root) = level := by
  cases level with
  | zero => exact h.level
  | succ level => exact h.1.level

omit [PageSize S] in
/-- If the number in the first page is right, too, the tree is as it should be. -/
private theorem Step.whole (step : Step S s s' others level root es) (hl : level ≤ maxLevel) (hw : (s'.page root).word 8 = es.length) :
    RootOk S s' root ∧ Accounts S s' (treePages S s' root ++ others) ∧ StableTree.entries S s' root = es := by
  have e := step.tree.level_first
  have hes : StableTree.entries S s' root = es := by rw [StableTree.entries, e, step.entries]
  exact ⟨⟨e ▸ step.tree, e ▸ hl, by rw [hw, hes]⟩, by rw [treePages, e]; exact step.accounts, hes⟩

omit [PageSize S] in
/-- The leaf for a key gets a cell with it. If its value has pages, they are in use already. If there was a cell with the key, its value had none. -/
private theorem TreeOk.setLeaf {page : View} (h : TreeOk S s level root [] none) (ha : Accounts S s (pagesOf S s level root ++ (c.pages S s ++ others)))
    (hn : leafOf s k level root = n) (hcs : cellsOf (s.page n) = as ++ (ds ++ bs)) (has : ∀ c ∈ as, c.key < k) (hbs : ∀ c ∈ bs, k < c.key)
    (hds : ∀ d ∈ ds, d.key = k ∧ d.isOutside = false) (hc : c.key = k) (he : EntryOk S s c) (hv : NodeOk S page) (hl : levelOf page = levelOf (s.page n))
    (hcs' : cellsOf page = as ++ c :: bs) (hw : page.word 8 = (s.page n).word 8) :
    Step S s (s.set n page) others level root (put k (c.content S s) (entriesOf S s level root)) ∧ freePages (s.set n page) = freePages s ∧
      ((s.set n page).page root).word 8 = (s.page root).word 8 ∧ (ds.length = 1 → leavesOf (s.set n page) level root = leavesOf s level root) := by
  obtain ⟨_, _, _, leaf⟩ := leafNode_ok h hn
  obtain ⟨low, high, rest, hlow, hhigh, hes, _, hp, back⟩ := h.atKey hn hcs has hbs
  rw [List.flatMap_eq_nil_iff.2 fun d hd => by simp [Cell.pages, (hds d hd).2], List.nil_append] at hp
  have used := ha.perm (hp.append_right _)
  have nodup := used.nodup
  simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or] at nodup
  have other {q : Nat} (hq : q ≠ n) : (s.set n page).page q = s.page q := Mem.set_page_of_ne hq
  have own : ∀ q ∈ c.pages S s, (s.set n page).page q = s.page q := fun q hq => other fun e => nodup.1.2.1 (e ▸ hq)
  obtain ⟨tree, entries, pages, leaves⟩ := back (s.set n page) [c] (fun q hq => other fun e => nodup.1.1 (e ▸ hq)) (by rwa [Mem.set_page])
    (by rw [Mem.set_page, hl, leaf.level]) (by rw [Mem.set_page, hcs']; rfl) (Nat.le_refl _) (by simpa using ⟨hc, he.same own⟩)
  refine ⟨⟨tree, ?_, ?_, ⟨fun q hq => other fun e => nodup.1.2.2 (e ▸ hq), rfl, Nat.le_refl _, rfl⟩⟩, ?_, ?_, ?_⟩
  · rw [entries, hes, put_around hlow (by simpa using fun d hd => (hds d hd).1) hhigh]
    simp [hc, Cell.content_congr own]
  · refine (used.change (s' := s.set n page) (fun q hq => other fun e => hq (e ▸ List.mem_cons_self)) (Nat.le_refl _) used.size_le).perm ?_
    refine .trans (List.perm_iff_count.2 fun q => ?_) (pages.append_right _).symm
    simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.count_append, List.count_cons, List.count_nil, Cell.pages_congr own]
    omega
  · simp only [freePages, other (used.lt (q := n) List.mem_cons_self).1.symm, Mem.set_size]
  · by_cases hr : root = n
    · rw [hr, Mem.set_page, hw]
    · rw [other hr]
  · intro hd
    refine leaves ?_
    match ds, hd with
    | [d], _ => simp [hc, (hds d (by simp)).1]

/-- A new entry is added to its leaf. -/
private theorem addEntry_ok (h : TreeOk S s level root [] none) (ha : Accounts S s (pagesOf S s level root ++ (c.pages S s ++ others)))
    (f : Found s level root key.list n p place as bs) (hf : place.isFound = false) (new : IsEntry S s key value cell c)
    (room : taken (cellsOf (s.page n)) + (c.size + 2) ≤ S - 16) :
    Post (addCell (m := Model S) p place.index cell) s fun _ s' => Step S s s' others level root (put key.list value.list (entriesOf S s level root)) ∧
      freePages s' = freePages s ∧ (s'.page root).word 8 = (s.page root).word 8 := by
  obtain ⟨_, _, _, leaf⟩ := leafNode_ok h f.leaf
  have hcs := f.splits.eq
  rw [hcs] at room
  rw [f.splits.index]
  refine (addCell_ok f.handle PageSize.le (Nat.le_trans (by omega) PageSize.ge) leaf.node hcs new.bytes new.fits (by omega)).mono
    fun _ s' ⟨page, e, hv, hcs', hl, hw⟩ => ?_
  subst e
  obtain ⟨step, free, first, _⟩ := h.setLeaf (ds := []) ha f.leaf hcs (f.splits.notFound hf) f.splits.lt nofun new.key new.entry hv hl hcs' hw
  exact ⟨new.content ▸ step, free, first⟩

/-- The entry of a key is removed, and the pages of its value are given back. -/
private theorem removeOld_ok (h : TreeOk S s level root [] none) (ha : Accounts S s (pagesOf S s level root ++ others))
    (f : Found s level root k n p place as₀ bs) (hf : place.isFound = true) :
    Post (removeEntry (m := Model S) p (place.index - 1)) s fun _ s' => Step S s s' others level root (without k (entriesOf S s level root)) ∧
      freePages s ≤ freePages s' ∧ (s'.page root).word 8 = (s.page root).word 8 := by
  obtain ⟨_, _, _, leaf⟩ := leafNode_ok h f.leaf
  obtain ⟨as, c, old⟩ := f.old h hf
  obtain ⟨low, high, rest, hlow, hhigh, hes, hroot, pages, back⟩ := h.atKey (ds := [c]) f.leaf old.cells old.before f.splits.lt
  have accounts : Accounts S s (c.pages S s ++ n :: (rest ++ others)) := ha.perm <| (pages.append_right _).trans <| List.perm_iff_count.2 fun q => by
    simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.count_append, List.count_cons, List.count_nil]
    omega
  rw [old.index]
  refine (removeEntry_ok f.handle leaf.node old.cells old.entry.outside accounts).mono
    fun _ s' ⟨accounts', keeps, _, free, node, hcs', hl, hw⟩ => ?_
  obtain ⟨tree, entries, pages', _⟩ := back s' [] (fun q hq => keeps.page q (List.mem_append_left _ hq)) node (hl.trans leaf.level) hcs' (Nat.zero_le _) nofun
  refine ⟨⟨tree, ?_, accounts'.perm (pages'.append_right _).symm, keeps.mono fun q hq => List.mem_append_right _ hq⟩, free, ?_⟩
  · rw [entries, hes, without_around hlow (by simpa using old.key) hhigh]; rfl
  · rcases hroot with rfl | hr
    · exact hw
    · rw [keeps.page root (List.mem_append_left _ hr)]

omit [PageSize S] in
/-- An insertion may have moved entries to other places, so loops over the tree are told so. `x` is what follows. -/
private theorem moved_ok {α : Type} {x : Model S α} {Q : α → Mem → Prop} (step : Step S s s' (otherPages S s roots root) level root es)
    (h : StoreOk S s roots) (hr : root ∈ roots) (hl : level ≤ maxLevel) (hw : (s'.page root).word 8 = es.length) (room : 1 ≤ freePages s')
    (next : ∀ s'', Changes S s s'' roots root ∧ entries S s'' root = es → Post x s'' Q) : Post (do Memory.moved root; x) s' Q := by
  refine .step rfl (next _ ?_)
  obtain ⟨tree, accounts, hes⟩ := step.whole hl hw
  generalize hm : (fun r => if r % 64 = root % 64 then s'.moves r + 1 else s'.moves r) = moves
  obtain ⟨tree', pages⟩ := tree.congr (s' := { s' with moves := moves }) fun _ _ => rfl
  have hes' : entries S { s' with moves := moves } root = entries S s' root := entries_of_pages (fun _ _ => rfl) rfl
  have hmoves (r : Nat) : s.moves r ≤ moves r := by rw [← step.keeps.moves, ← hm]; dsimp only; split <;> omega
  refine ⟨h.changes hr tree' (pages ▸ accounts.change (fun _ _ => rfl) (Nat.le_refl _) accounts.size_le)
    ⟨step.keeps.page, step.keeps.limit, step.keeps.size⟩ room hmoves ⟨hmoves root, fun e => ?_⟩, hes'.trans hes⟩
  have : moves root = s.moves root + 1 := by rw [← step.keeps.moves, ← hm]; exact ite_eq_left rfl
  have : moves root = s.moves root := e
  omega

/-- The same for one that has added an entry, which is counted before. -/
private theorem counted_ok {α : Type} {x : Model S α} {Q : α → Mem → Prop} (step : Step S s s' (otherPages S s roots root) level root es)
    (h : StoreOk S s roots) (hr : root ∈ roots) (hl : level ≤ maxLevel) (hw : (s'.page root).word 8 + 1 = es.length) (room : 1 ≤ freePages s')
    (next : ∀ s'', Changes S s s'' roots root ∧ entries S s'' root = es → Post x s'' Q) : Post (do count root 1 0; Memory.moved root; x) s' Q := by
  have hS := PageSize.ge (S := S)
  have accounts := step.accounts
  have nodup := List.nodup_append.1 accounts.nodup
  have mem : root ∈ pagesOf S s' level root ++ otherPages S s roots root := List.mem_append_left _ mem_pagesOf
  have small : (s'.page root).word 8 + 1 < 2 ^ 64 := by
    have := step.tree.length_le
    have := accounts.length_le
    have := accounts.size_le
    simp only [List.length_append, step.entries] at *
    omega
  obtain ⟨p, e, hp, _⟩ := locate_ok (S := S) (accounts.lt mem).2 accounts.size_le
  unfold count
  refine .bind (.step e <| .step (word_eq hp (by omega)) <| .of_eq (setWord_eq hp (by omega) (by omega)) ?_)
  have other {q : Nat} (hq : q ≠ root) (v : View) : (s'.set root v).page q = s'.page q := Mem.set_page_of_ne hq
  obtain ⟨entries, pages, _, tree, _⟩ := setFirst_ok (S := S) (level := level) (lo := []) (hi := none) (s := s') (page := root)
    (v := (s'.page root).patch 8 (wordBytes ((s'.page root).word 8 + 1 - 0))) (fun i hi => hi.elim View.patch_of_lt fun h => View.patch_of_ge h) nodup.1
    step.tree.dropped
  refine moved_ok ⟨tree step.tree, entries.trans step.entries, ?_, step.keeps.trans ⟨fun q hq => other ?_ _, rfl, Nat.le_refl _, rfl⟩⟩ h hr hl ?_ ?_ next
  · rw [pages]
    exact accounts.change (fun q hq => other (by rintro rfl; exact hq mem) _) (Nat.le_refl _) accounts.size_le
  · exact fun e => nodup.2.2 _ mem_pagesOf _ hq e.symm
  · rw [Mem.set_page, Nat.sub_zero, View.word_patch_wordBytes small, hw]
  · simpa only [freePages, other (accounts.lt mem).1.symm, Mem.set_size] using room

/-! ## Insertion -/

/-- What an insertion has done, by its answer. -/
private def Done (S : Nat) (s s' : Mem) (root : Nat) (key value : ByteArray) : Inserted → Prop
  | .keyTooLarge => S / 8 < key.size ∧ s' = s
  | .noMemory => entries S s' root = entries S s root ∧
      (maxLevel ≤ levelOf (s.page root) ∨
        s'.limit < s'.size + (levelOf (s.page root) + 3 + piecesOf (Model S) value.size - freePages s') ∧ (s'.page 0).word 32 = 0)
  | .new => look key.list (entries S s root) = none ∧ entries S s' root = put key.list value.list (entries S s root)
  | .replaced => look key.list (entries S s root) ≠ none ∧ entries S s' root = put key.list value.list (entries S s root)

omit [PageSize S] in
/-- Pages may be joined, which leaves the entries as they are. -/
private theorem changes_of_join (j : AfterJoin S s s' root [] none (otherPages S s roots root)) (h : StoreOk S s roots) (hr : root ∈ roots) :
    Changes S s s' roots root ∧ entries S s' root = entries S s root :=
  have tree := h.root root hr
  ⟨h.changes hr ⟨j.tree, Nat.le_trans j.level tree.level, by rw [j.size, tree.size, j.entries]⟩ j.accounts j.leaves (Nat.le_trans h.room j.free) j.moves
    ⟨j.moves root, fun e => absurd e (Nat.ne_of_gt j.moved)⟩, j.entries⟩

/-- An insertion that first makes certain that there are enough pages. If there are not, only pages that no tree uses may have changed. -/
private theorem insertWithPages_ok (h : StoreOk S s roots) (hr : root ∈ roots) (hk : key.size ≤ S / 8)
    (f : Found s (levelOf (s.page root)) root key.list n p place as bs) :
    Post (insertWithPages (m := Model S) root key value p place) s fun answer s' => Changes S s s' roots root ∧ Done S s s' root key value answer := by
  have hS := PageSize.ge (S := S)
  have hmax : maxLevel = 1000 := rfl
  have tree := h.root root hr
  have accounts := h.accounts_tree hr
  obtain ⟨first, e, hfirst, _⟩ := locate_ok (S := S) (accounts.lt (List.mem_append_left _ mem_pagesOf)).2 accounts.size_le
  unfold insertWithPages
  refine .step e ?_
  refine .step (short_eq hfirst (by omega)) ?_
  dsimp only
  split
  · exact .pure ⟨h.unchanged, rfl, .inl ‹_›⟩
  refine .seq (reserve_ok accounts) fun isEnough s₁ ⟨accounts₁, keeps₁, free₁, enough⟩ => ?_
  split
  case isFalse hn =>
    rw [ite_eq_right hn] at enough
    obtain ⟨changes, hes⟩ := h.kept hr accounts₁ keeps₁ (Nat.le_trans h.room free₁)
    refine .pure ⟨changes, hes, .inr ⟨?_, enough.2⟩⟩
    have := enough.1
    split at this <;> omega
  rename_i hlevel hy
  rw [ite_eq_left hy] at enough
  -- The new cell is made. The tree is as it was, and the pages of the new value are in use, too.
  refine newCell_ok accounts₁ hk enough fun cell c s₂ new accounts₂ keeps₂ free₂ => ?_
  replace keeps₂ := keeps₁.trans keeps₂
  have same : ∀ q ∈ treePages S s root, s₂.page q = s.page q := fun q hq => keeps₂.page q (List.mem_append_left _ hq)
  replace accounts₂ := accounts₂.perm (List.perm_append_comm_assoc ..)
  rw [treePages, ← pagesOf_congr same] at accounts₂
  have hes₂ : entriesOf S s₂ (levelOf (s.page root)) root = entries S s root := entriesOf_congr same
  have hw₂ : (s₂.page root).word 8 = (entriesOf S s₂ (levelOf (s.page root)) root).length := by rw [same root mem_pagesOf, tree.size, hes₂]
  have tree₂ := tree.tree.congr same
  replace f := f.same tree.tree same keeps₂.size
  generalize levelOf (s.page root) = level at *
  -- The entry that the key had is removed.
  refine .optional (R := fun s₃ => Step S s₂ s₃ (c.pages S s₂ ++ otherPages S s roots root) level root (without key.list (entriesOf S s₂ level root)) ∧
      freePages s₂ ≤ freePages s₃ ∧ (s₃.page root).word 8 = (s₂.page root).word 8) (removeOld_ok tree₂ accounts₂ f)
    (fun hf => ⟨⟨tree₂, (without_of_look (f.new tree₂ (Bool.eq_false_iff.2 hf)).1).symm, accounts₂, .refl ..⟩, Nat.le_refl _, rfl⟩)
    fun old s₃ ⟨step₃, free₃, hw₃⟩ => ?_
  -- The leaf for the key gets room for the cell.
  obtain ⟨hwanted, hwanted'⟩ := wantedRoom_ok (S := S) (n := cell.size + 2) (new.size ▸ new.entry.small)
  refine .seq (makeRoom_ok step₃.tree (by omega) nofun step₃.accounts (by omega) hk (List.nil_le _) nofun hwanted' (step₃.entries ▸ ne_of_mem_without))
    fun isDivided s₄ ⟨level', hlevel', step₄, free₄, room⟩ => ?_
  have hl := step₄.tree.level_first
  obtain ⟨p', place', as', bs', e, hp', _, hf'⟩ :=
    find_ok (key := key) (hl ▸ step₄.tree) (fun q hq => (step₄.accounts.lt (List.mem_append_left _ (hl ▸ hq))).2) step₄.accounts.size_le
  rw [hl] at hp' hf'
  refine .step e ?_
  -- The cell is added.
  have hes₄ := step₄.entries.trans step₃.entries
  have keeps₄ := step₃.keeps.trans step₄.keeps
  have own : ∀ q ∈ c.pages S s₂, s₄.page q = s₂.page q := fun q hq => keeps₄.page q (List.mem_append_left _ hq)
  have f' : Found s₄ level' root key.list _ p' place' as' bs' := ⟨rfl, hp', hf'⟩
  have hf' : place'.isFound = false := Bool.eq_false_iff.2 fun hf => by
    obtain ⟨_, _, old⟩ := f'.old step₄.tree hf
    have := old.look
    rw [hes₄, look_eq_none.2 ne_of_mem_without] at this
    nomatch this
  refine .seq (addEntry_ok step₄.tree (Cell.pages_congr own ▸ step₄.accounts) f' hf' (new.same own) (by rw [← new.size]; omega))
    fun _ s₅ ⟨step₅, free₅, hw₅⟩ => ?_
  have step : Step S s s₅ (otherPages S s roots root) level' root (put key.list value.list (entriesOf S s₂ level root)) :=
    ⟨step₅.tree, by rw [step₅.entries, hes₄, put_without], step₅.accounts, (keeps₂.mono fun q hq => List.mem_append_right _ hq).trans
      ((keeps₄.mono fun q hq => List.mem_append_right _ hq).trans step₅.keeps)⟩
  -- At the end pages may be joined.
  have last {answer : Inserted} (done : ∀ s', entries S s' root = put key.list value.list (entries S s root) → Done S s s' root key value answer) (s₆ : Mem)
      (h₆ : Changes S s s₆ roots root ∧ entries S s₆ root = put key.list value.list (entriesOf S s₂ level root)) :
      Post (do
        if isDivided || cell.size < old then joinAround root key isDivided
        pure answer : Model S Inserted) s₆ fun answer s' => Changes S s s' roots root ∧ Done S s s' root key value answer := by
    refine .optional (a := ()) (R := fun s' => Changes S s s' roots root ∧ entries S s' root = _) (fun _ => ?_) (fun _ => h₆)
      fun _ s' ⟨changes, hes⟩ => .pure ⟨changes, done s' (hes₂ ▸ hes)⟩
    have h := h₆.1.store
    exact (joinAround_ok (h.root root hr).tree (h.accounts_tree hr)).mono fun _ _ j =>
      have ⟨changes, hes⟩ := changes_of_join j h hr
      ⟨h₆.1.append changes, hes.trans h₆.2⟩
  split
  · rename_i hf
    obtain ⟨_, _, old⟩ := f.old tree₂ hf
    exact moved_ok step h hr (by omega) (by rw [hw₅, step₄.first, hw₃, hw₂, old.length_put]) (by omega)
      (last fun _ hes => ⟨by rw [← hes₂, old.look]; nofun, hes⟩)
  · rename_i hf
    obtain ⟨hlook, hlength⟩ := f.new tree₂ (Bool.eq_false_iff.2 hf)
    exact counted_ok step h hr (by omega) (by rw [hw₅, step₄.first, hw₃, hw₂, hlength]) (by omega) (last fun _ hes => ⟨hes₂ ▸ hlook, hes⟩)

/-- A value outside of the tree has the size that its cell says. -/
private theorem length_outside (h : c.isOutside = true) : (c.content S s).length = c.outsideSize := by
  have hS := PageSize.ge (S := S)
  have hchain (n page : Nat) : (chain s n page).length = n := by
    induction n generalizing page with
    | zero => rfl
    | succ n ih => rw [chain, List.length_cons, ih]
  have hsum (l : List Nat) : (l.flatMap fun q => (s.page q).extract 8 (S - 8)).length = (S - 8) * l.length := by
    induction l with
    | nil => rfl
    | cons q l ih =>
      rw [List.flatMap_cons, List.length_append, View.length_extract, ih, List.length_cons, Nat.mul_succ]
      omega
  have hpieces : c.outsideSize ≤ (S - 8) * piecesOf (Model S) c.outsideSize := by
    have := Nat.div_add_mod (c.outsideSize + (S - 8) - 1) (S - 8)
    have := Nat.mod_lt (c.outsideSize + (S - 8) - 1) (y := S - 8) (by omega)
    simp only [piecesOf, pieceSize, Memory.pageSize]
    omega
  simp only [Cell.content, Cell.pages, h, ite_true, List.length_take, hsum, hchain]
  omega

/-- A value is replaced in its place, if neither the old one nor the new one is outside of the tree. All keys stay where they are, so loops need not know
of it. -/
private theorem replaceEntry_ok {c' : Cell} (h : StoreOk S s roots) (hr : root ∈ roots) (f : Found s (levelOf (s.page root)) root key.list n p place as₀ bs)
    (old : Old S s (levelOf (s.page root)) root key.list n place as c bs) (hc : c.isOutside = false) (new : IsEntry S s key value cell c')
    (hc' : c'.isOutside = false) :
    Post (replaceCell (m := Model S) p as.length cell) s fun isDone s' =>
      if isDone then At s' p n ∧ NodeOk S (s'.page n) ∧ Changes S s s' roots root ∧ entries S s' root = put key.list value.list (entries S s root)
      else s' = s ∧ c.size < c'.size := by
  have tree := h.root root hr
  obtain ⟨_, _, _, leaf⟩ := leafNode_ok tree.tree f.leaf
  refine (replaceCell_ok f.handle PageSize.le leaf.node old.cells new.bytes new.fits).mono fun isDone s' h' => ?_
  split
  case isFalse hn => rwa [ite_eq_right hn] at h'
  rename_i hy
  rw [ite_eq_left hy] at h'
  obtain ⟨page, rfl, node, hcs, hl, hw⟩ := h'
  obtain ⟨step, free, first, leaves⟩ := tree.tree.setLeaf (ds := [c]) (by simpa [Cell.pages, hc'] using h.accounts_tree hr) f.leaf old.cells old.before
    f.splits.lt (by simp [old.key, hc]) new.key new.entry node hl hcs hw
  rw [new.content] at step
  obtain ⟨tree', accounts, hes⟩ := step.whole tree.level (by rw [first, tree.size, old.length_put]; rfl)
  have hl := step.tree.level_first
  exact ⟨f.handle.set .., by rwa [Mem.set_page], h.changes hr tree' accounts ⟨step.keeps.page, rfl, Nat.le_refl _⟩ (free ▸ h.room) (fun _ => Nat.le_refl _)
    ⟨Nat.le_refl _, fun _ => ⟨hl, hl ▸ leaves rfl⟩⟩, hes⟩

/-- Both theorems below at once, as they take the same way through the program. -/
private theorem insert_both (h : StoreOk S s roots) (hr : root ∈ roots) :
    Post (insert (m := Model S) root key value) s fun answer s' => (Changes S s s' roots root ∧ Done S s s' root key value answer) ∧
      ∀ old, look key.list (entries S s root) = some old → 2 * (6 + key.size + old.length) ≤ S - 16 → value.size ≤ old.length → answer = .replaced := by
  have hS := PageSize.ge (S := S)
  have tree := h.root root hr
  have accounts := h.accounts_tree hr
  obtain ⟨p, place, as₀, bs, e, hp, _, hf⟩ :=
    find_ok (key := key) tree.tree (fun q hq => (accounts.lt (List.mem_append_left _ hq)).2) accounts.size_le
  obtain ⟨_, _, _, leaf⟩ := leafNode_ok (k := key.list) tree.tree rfl
  have f : Found s (levelOf (s.page root)) root key.list _ p place as₀ bs := ⟨rfl, hp, hf⟩
  generalize leafOf s key.list (levelOf (s.page root)) root = n at *
  have hnew (hf : place.isFound = false) (old : Bytes) : look key.list (entries S s root) ≠ some old := fun ho =>
    nomatch ho.symm.trans (f.new tree.tree hf).1
  unfold insert
  split
  · rename_i hk
    refine .pure ⟨⟨h.unchanged, hk, rfl⟩, fun old ho _ _ => ?_⟩
    cases hf : place.isFound with
    | false => exact absurd ho (hnew hf old)
    | true =>
      -- No key in a tree is that large.
      obtain ⟨_, _, old⟩ := f.old tree.tree hf
      have := old.entry.key
      rw [old.key, length_list] at this
      exact absurd this (Nat.not_le.2 hk)
  rename_i hk
  refine .step e ?_
  have pages := insertWithPages_ok (value := value) h hr (Nat.not_lt.1 hk) f
  dsimp only
  split
  · rename_i hs
    rw [isTooLarge_iff] at hs
    exact pages.mono fun _ _ q => ⟨q, fun old _ _ _ => by omega⟩
  rename_i hs
  have new := smallCell_ok (s := s) (value := value) (Nat.not_lt.1 hk) hs
  split
  -- The key is there. Its cell is replaced, if the old value is not outside of the tree, and if there is room.
  · rename_i hf
    obtain ⟨as, c, old⟩ := f.old tree.tree hf
    have hvalue (v : Bytes) (hv : look key.list (entries S s root) = some v) : c.content S s = v := Option.some.inj (old.look.symm.trans hv)
    have hi : as.length < (cellsOf (s.page n)).length := by simp [old.cells]
    have hat := leaf.node.layout.isAt as.length hi
    have hin := (leaf.node.layout.inside as.length hi).2
    simp only [old.cells, List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero] at hat hin
    rw [old.index]
    refine .step (slot_eq hp leaf.node hi) ?_
    refine .step (short_eq hp (by simp only [Cell.size] at hin; omega)) ?_
    have hc : c.isOutside = decide ((s.page n).short (slotOf (s.page n) as.length + 2) = 65535) := by rw [← hat]; rfl
    split
    · rename_i hsize
      rw [decide_eq_true hsize] at hc
      refine pages.mono fun _ _ q => ⟨q, fun v hv hs _ => ?_⟩
      have := old.entry.large hc
      rw [← length_outside (S := S) (s := s) hc, hvalue v hv, old.key, length_list] at this
      omega
    rename_i hsize
    rw [decide_eq_false hsize] at hc
    refine .seq (replaceEntry_ok h hr f old hc new rfl) fun isDone s₁ h₁ => ?_
    split
    · rename_i hy
      rw [ite_eq_left hy] at h₁
      obtain ⟨hp, node, changes, hes⟩ := h₁
      refine .optional (a := ()) (R := fun s₂ => Changes S s s₂ roots root ∧ entries S s₂ root = put key.list value.list (entries S s root)) (fun _ => ?_)
        (fun _ => ⟨changes, hes⟩) fun _ s₂ ⟨changes, hes⟩ => .pure ⟨⟨changes, by rw [entries, old.look]; nofun, hes⟩, fun _ _ _ _ => rfl⟩
      have h₁ := changes.store
      refine (tidy_ok hp node (h₁.root root hr).tree (h₁.accounts_tree hr)).mono fun _ _ j => ?_
      rcases j with rfl | j
      · exact ⟨changes, hes⟩
      · have ⟨changes', hes'⟩ := changes_of_join j h₁ hr
        exact ⟨changes.append changes', hes'.trans hes⟩
    · rename_i hn
      rw [ite_eq_right hn] at h₁
      obtain ⟨rfl, hless⟩ := h₁
      refine pages.mono fun _ _ q => ⟨q, fun v hv _ hle => ?_⟩
      have := hvalue v hv
      simp only [Cell.content, hc, Bool.false_eq_true, ite_false] at this
      simp only [Cell.size, old.key, this, length_list] at hless
      omega
  -- The key is new. Its cell is added, if there is room.
  · rename_i hf
    replace hf := Bool.eq_false_iff.2 hf
    refine .step (short_eq hp (by omega)) ?_
    refine .step (short_eq hp (by omega)) ?_
    refine .step (short_eq hp (by omega)) ?_
    split
    · rename_i hroom
      have := (wantedRoom_ok (S := S) (new.size ▸ new.entry.small)).1
      have := new.size
      have := leaf.node.used
      have := h.room
      rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff] at hroom
      simp only [capacity, Memory.pageSize] at hroom
      refine .seq (addEntry_ok (c := ⟨key.list, value.list, false⟩) tree.tree accounts f hf new (by simp only [taken, length_cellsOf]; omega))
        fun _ s₁ ⟨step, free, hw⟩ => ?_
      exact counted_ok step h hr tree.level (by rw [hw, tree.size, (f.new tree.tree hf).2]; rfl) (by omega)
        fun _ ⟨changes, hes⟩ => .pure ⟨⟨changes, (f.new tree.tree hf).1, hes⟩, fun old ho => absurd ho (hnew hf old)⟩
    · exact pages.mono fun _ _ q => ⟨q, fun old ho => absurd ho (hnew hf old)⟩

end

variable {S : Nat} [PageSize S] {s : Mem} {roots : List Nat} {root : Nat} {key value : ByteArray}

/-- An insertion gives the key this value, or says why it does not. If memory is the reason, it cannot get as many pages as are missing, and nothing is left of
trees that were dropped. -/
theorem insert_ok (h : StoreOk S s roots) (hr : root ∈ roots) :
    Post (insert (m := Model S) root key value) s fun answer s' => Changes S s s' roots root ∧
      match answer with
      | .keyTooLarge => S / 8 < key.size ∧ s' = s
      | .noMemory => entries S s' root = entries S s root ∧
          (maxLevel ≤ levelOf (s.page root) ∨
            s'.limit < s'.size + (levelOf (s.page root) + 3 + piecesOf (Model S) value.size - freePages s') ∧ (s'.page 0).word 32 = 0)
      | .new => look key.list (entries S s root) = none ∧ entries S s' root = put key.list value.list (entries S s root)
      | .replaced => look key.list (entries S s root) ≠ none ∧ entries S s' root = put key.list value.list (entries S s root) :=
  (insert_both h hr).mono fun answer _ ⟨⟨changes, done⟩, _⟩ => ⟨changes, by cases answer <;> exact done⟩

/-- An entry always gets a new value if this is not larger than the old one, and both are small. -/
theorem insert_small_ok {old : Bytes} (h : StoreOk S s roots) (hr : root ∈ roots) (ho : look key.list (entries S s root) = some old)
    (hs : 2 * (6 + key.size + old.length) ≤ S - 16) (hv : value.size ≤ old.length) :
    Post (insert (m := Model S) root key value) s fun answer _ => answer = .replaced :=
  (insert_both h hr).mono fun _ _ q => q.2 old ho hs hv

end IC.StableTree

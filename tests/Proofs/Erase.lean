/-
Entries are erased, trees come and go, and a store is made (IC/StableTree/Basic.lean).
-/
import Proofs.Join
import Proofs.Find

namespace IC.StableTree

variable {S : Nat} [PageSize S] {s s' s'' : Mem} {roots : List Nat} {root : Nat} {key : ByteArray}

/-! ## Pages with the cells of other pages -/

section
variable {level page q : Nat} {lo : Bytes} {hi : Option Bytes}

omit [PageSize S]

private theorem TreeOk.firstNode (h : TreeOk S s level page lo hi) : NodeOk S (s.page page) := by
  cases level with
  | zero => exact LeafOk.node h
  | succ level => exact h.1.node

private theorem pagesOf_first : pagesOf S s level page = page :: (pagesOf S s level page).tail := by cases level <;> rfl

/-- A page with some of the cells of a leaf is a leaf, too, if the pages of their values are as before. -/
private theorem LeafOk.sublist {cs : List Cell} (h : LeafOk S s page lo hi) (hs : cs.Sublist (cellsOf (s.page page))) (hv : NodeOk S (s'.page q))
    (hc : cellsOf (s'.page q) = cs) (hl : levelOf (s'.page q) = levelOf (s.page page)) (hp : ∀ r ∈ cs.flatMap (Cell.pages S s), s'.page r = s.page r) :
    LeafOk S s' q lo hi ∧ entriesOf S s' 0 q = cs.map (fun c => (c.key, c.content S s)) ∧ pagesOf S s' 0 q = q :: cs.flatMap (Cell.pages S s) := by
  have hp (c) (hc : c ∈ cs) (r) (hr : r ∈ c.pages S s) : s'.page r = s.page r := hp r (List.mem_flatMap_of_mem hc hr)
  subst hc
  refine ⟨⟨hv, hl.trans h.level, h.sorted.sublist hs, fun c hc => h.lo c (hs.mem hc), fun c hc => h.hi c (hs.mem hc), fun c hc => ?_⟩, ?_, ?_⟩
  · have he := h.entry c (hs.mem hc)
    exact ⟨he.key, he.small, by rw [Cell.OutsideOk, Cell.pages_congr (hp c hc)]; exact he.outside, he.large⟩
  · exact List.map_congr_left fun c hc => by rw [Cell.content_congr (hp c hc)]
  · rw [pagesOf, List.flatMap_def, List.flatMap_def, List.map_congr_left fun c hc => Cell.pages_congr (hp c hc)]

private theorem mem_cells_of_spans {cs : List Cell} {x : Bytes × Cell × Option Bytes} (h : x ∈ spans lo hi cs) : x.2.1 ∈ cs := by
  fun_induction spans lo hi cs with
  | case1 => simp at h
  | case2 => simp_all
  | case3 lo c d cs ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact .head _
    · exact .tail _ (ih h)

/-- A page with the cells of the first page of a tree is the first page of a tree with the same entries, if the pages below are as before. -/
private theorem TreeOk.copy (h : TreeOk S s level page lo hi) (hv : NodeOk S (s'.page q)) (hc : cellsOf (s'.page q) = cellsOf (s.page page))
    (hl : levelOf (s'.page q) = levelOf (s.page page)) (hp : ∀ r ∈ (pagesOf S s level page).tail, s'.page r = s.page r) :
    TreeOk S s' level q lo hi ∧ entriesOf S s' level q = entriesOf S s level page ∧ pagesOf S s' level q = q :: (pagesOf S s level page).tail := by
  cases level with
  | zero => exact LeafOk.sublist h (.refl _) hv hc hl hp
  | succ level =>
    have ⟨h, h'⟩ := h
    have hp (c) (hc : c ∈ cellsOf (s.page page)) (r) (hr : r ∈ pagesOf S s level c.child) : s'.page r = s.page r := hp r (List.mem_flatMap_of_mem hc hr)
    refine ⟨⟨⟨hv, hl.trans h.level, hc ▸ h.nonempty, hc ▸ h.key, hc ▸ h.value⟩, ?_⟩, ?_, ?_⟩
    · rw [hc]; exact fun x hx => ⟨(h' x hx).1, (h' x hx).2.congr (hp _ (mem_cells_of_spans hx))⟩
    · rw [entriesOf, hc, List.flatMap_def, List.map_congr_left fun c hc => entriesOf_congr (hp c hc)]; rfl
    · rw [pagesOf, hc, List.flatMap_def, List.map_congr_left fun c hc => pagesOf_congr (hp c hc)]; rfl

end

/-! ## One tree of a store is changed -/

omit [PageSize S] in
/-- Trees stay as they are if their pages do. -/
private theorem trees_congr (h : ∀ r ∈ roots, RootOk S s r) (hp : ∀ q ∈ roots.flatMap (treePages S s), s'.page q = s.page q)
    (hm : ∀ r, s.moves r ≤ s'.moves r) :
    roots.flatMap (treePages S s') = roots.flatMap (treePages S s) ∧ ∀ r ∈ roots, RootOk S s' r ∧ entries S s' r = entries S s r ∧ Stays s s' r := by
  have hp (r) (hr : r ∈ roots) (q) (hq : q ∈ treePages S s r) : s'.page q = s.page q := hp q (List.mem_flatMap_of_mem hr hq)
  refine ⟨?_, fun r hr => ⟨((h r hr).congr (hp r hr)).1, entries_of_pages (hp r hr) rfl, .of_pages (hp r hr) rfl (hm r)⟩⟩
  rw [List.flatMap_def, List.flatMap_def, List.map_congr_left fun r hr => ((h r hr).congr (hp r hr)).2]

/-- The pages of all trees but this one. -/
private abbrev otherPages (S : Nat) (s : Mem) (roots : List Nat) (root : Nat) : List Nat := (roots.erase root).flatMap (treePages S s)

omit [PageSize S] in
/-- The accounts, with the pages of this tree first. -/
private theorem StoreOk.split (h : StoreOk S s roots) (hr : root ∈ roots) : Accounts S s (treePages S s root ++ otherPages S s roots root) :=
  h.accounts.perm ((List.perm_cons_erase hr).flatMap_right _)

/-- What holds between the steps of an operation that began with the store `s`: the tree `root` has the entries `es` now, and its first page
says that these are `n`. All other trees are as before. -/
private structure Changing (S : Nat) (s s' : Mem) (roots : List Nat) (root : Nat) (es : List (Bytes × Bytes)) (n : Nat) : Prop where
  tree : TreeOk S s' (levelOf (s'.page root)) root [] none
  level : levelOf (s'.page root) ≤ maxLevel
  entries : entries S s' root = es
  number : (s'.page root).word 8 = n
  accounts : Accounts S s' (treePages S s' root ++ otherPages S s roots root)
  others : Leaves s s' (otherPages S s roots root)
  moves : ∀ r, s.moves r ≤ s'.moves r

namespace Changing

variable {es : List (Bytes × Bytes)} {n : Nat}

omit [PageSize S] in
/-- An operation is done when the number is right and loops know that they may have lost their places. -/
private theorem changes (h' : Changing S s s' roots root es es.length) (h : StoreOk S s roots) (hr : root ∈ roots) (hm : s.moves root < s'.moves root)
    (hf : 1 ≤ freePages s') : Changes S s s' roots root := by
  have ⟨hq, ho⟩ := trees_congr (fun r hr => h.root r (List.mem_of_mem_erase hr)) h'.others.page h'.moves
  have ho (r) (hr : r ∈ roots) (hne : r ≠ root) := ho r ((List.mem_erase_of_ne hne).2 hr)
  refine ⟨⟨h'.accounts.perm ?_, fun r hr => ?_, hf⟩, fun r hr hne => (ho r hr hne).2.1, fun r hr => ?_, h'.others.limit⟩
  · rw [otherPages, ← hq]; exact ((List.perm_cons_erase hr).flatMap_right _).symm
  · by_cases hne : r = root
    · rw [hne]; exact ⟨h'.tree, h'.level, by rw [h'.number, h'.entries]⟩
    · exact (ho r hr hne).1
  · by_cases hne : r = root
    · rw [hne]; exact ⟨h'.moves root, fun _ => by omega⟩
    · exact (ho r hr hne).2.2

omit [PageSize S] in
/-- A step that leaves the pages in use alone changes nothing. -/
private theorem congr (h : Changing S s s' roots root es n) (ha : Accounts S s'' (treePages S s' root ++ otherPages S s roots root))
    (hk : Leaves s' s'' (treePages S s' root ++ otherPages S s roots root)) (hm : ∀ r, s'.moves r ≤ s''.moves r) : Changing S s s'' roots root es n := by
  have hp (q) (hq : q ∈ treePages S s' root) := hk.page q (List.mem_append_left _ hq)
  have hroot := hp root mem_pagesOf
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨fun q hq => ?_, hk.limit.trans h.others.limit, Nat.le_trans h.others.size hk.size⟩, fun r => Nat.le_trans (h.moves r) (hm r)⟩
  · rw [hroot]; exact h.tree.congr hp
  · rw [hroot]; exact h.level
  · rw [entries_of_pages hp rfl]; exact h.entries
  · rw [hroot]; exact h.number
  · rw [treePages, hroot, pagesOf_congr hp]; exact ha
  · rw [hk.page q (List.mem_append_right _ hq), h.others.page q hq]

end Changing

/-! ## Steps that many operations have -/

omit [PageSize S] in
/-- A page in use can be written to. -/
private theorem Accounts.write {used : List Nat} {q : Nat} {v : View} (h : Accounts S s used) (hq : q ∈ used) :
    Accounts S (s.set q v) used ∧ freePages (s.set q v) = freePages s := by
  refine ⟨h.change (fun r hr => Mem.set_page_of_ne fun e => hr (e ▸ hq)) (Nat.le_refl _) h.size_le, ?_⟩
  simp only [freePages, Mem.set_page_of_ne (h.lt hq).1.symm, Mem.set_size]

private theorem Keeps.write {rest : List Nat} {q : Nat} {v : View} (h : q ∉ rest) : Keeps s (s.set q v) rest :=
  ⟨fun _ hr => Mem.set_page_of_ne fun e => h (e ▸ hr), rfl, Nat.le_refl _, rfl⟩

private theorem Keeps.moves_le {rest : List Nat} (h : Keeps s s' rest) (r : Nat) : s.moves r ≤ s'.moves r := Nat.le_of_eq (congrFun h.moves r).symm

omit [PageSize S] in
/-- Loops over a tree are told that their places in it may be other ones now. -/
private theorem moved_leaves {used : List Nat} (h : Accounts S s used) :
    Post (Memory.moved root : Model S Unit) s fun _ s' => Accounts S s' used ∧ Leaves s s' used ∧ s'.page = s.page ∧ freePages s' = freePages s ∧
      (∀ r, s.moves r ≤ s'.moves r) ∧ s.moves root < s'.moves root :=
  ⟨(), _, rfl, h.change (fun _ _ => rfl) (Nat.le_refl _) h.size_le, ⟨fun _ _ => rfl, rfl, Nat.le_refl _⟩, rfl, rfl,
    fun r => by simp only; split <;> omega, by simp⟩

omit [PageSize S] in
/-- A program has only one result, so all that is known of it holds at once. -/
private theorem Post.both {α : Type} {x : Model S α} {Q Q' : α → Mem → Prop} (h : Post x s Q) (h' : Post x s Q') :
    Post x s fun a s' => Q a s' ∧ Q' a s' := by
  obtain ⟨a, s₁, e, q⟩ := h
  obtain ⟨b, s₂, e', q'⟩ := h'
  cases e.symm.trans e'
  exact ⟨a, s₁, e, q, q'⟩

/-! ## Entries are erased -/

private theorem without_of_look {key : Bytes} {es : List (Bytes × Bytes)} (h : look key es = none) : without key es = es := by
  simp only [look, Option.map_eq_none_iff, List.find?_eq_none] at h
  exact List.filter_eq_self.2 (by simpa using h)

private theorem without_of_sorted {key value : Bytes} {as bs : List (Bytes × Bytes)} (h : Sorted (as ++ (key, value) :: bs)) :
    without key (as ++ (key, value) :: bs) = as ++ bs := by
  have ⟨_, hb, ha⟩ := List.pairwise_append.1 h
  have hb := (List.pairwise_cons.1 hb).1
  have ha (e) (he : e ∈ as) := ha e he _ (List.mem_cons_self ..)
  rw [without, List.filter_append, List.filter_cons_of_neg (by simp), List.filter_eq_self.2 (by grind), List.filter_eq_self.2 (by grind)]

/-- The entry with a key is removed from its leaf. The first page still counts it. -/
private theorem removeFound_ok {p : Page} {as bs : List Cell} {c : Cell} (h : StoreOk S s roots) (hr : root ∈ roots)
    (hp : At s p (leafOf s key.list (levelOf (s.page root)) root)) (hc : c.key = key.list)
    (hcs : cellsOf (s.page (leafOf s key.list (levelOf (s.page root)) root)) = as ++ c :: bs) :
    Post (removeEntry (m := Model S) p as.length) s fun _ s' =>
      Changing S s s' roots root (without key.list (entries S s root)) ((without key.list (entries S s root)).length + 1) ∧
      freePages s ≤ freePages s' ∧ NodeOk S (s'.page (leafOf s key.list (levelOf (s.page root)) root)) := by
  have ⟨ht, hlevel, hsize⟩ := h.root root hr
  have ha := h.split hr
  have hsorted := ht.sorted
  have ⟨lo, hi, before, behind, _, _, inner, _, _, hin, hleaf, hes, _, _, _, hpages, hput⟩ := ht.leaf (key := key.list) (List.nil_le _) (by simp [Under])
  have hroot : leafOf s key.list (levelOf (s.page root)) root = root ∨ root ∈ inner := by
    cases hl : levelOf (s.page root) with
    | zero => exact .inl rfl
    | succ level => exact .inr (hin (by omega))
  generalize leafOf s key.list (levelOf (s.page root)) root = leaf at *
  generalize hrest : otherPages S s roots root = rest at *
  refine .mono (removeEntry_ok (used := (as ++ bs).flatMap (Cell.pages S s) ++ (inner ++ rest)) hp hleaf.node hcs
    (hleaf.entry c (by simp [hcs])).outside (ha.perm ?_)) fun _ s' ⟨ha', hk, _, hf, hv, hcs', hl, hw⟩ => ?_
  · refine (hpages.append_right rest).trans (List.perm_iff_count.2 fun q => ?_)
    simp only [pagesOf, hcs, List.flatMap_append, List.flatMap_cons, List.count_append, List.count_cons]
    omega
  -- What is left is a leaf again, and takes its place in the tree.
  have ⟨hleaf', he', hq'⟩ := hleaf.sublist (by rw [hcs]; exact (List.sublist_cons_self ..).append_left _) hv hcs' hl
    fun q hq => hk.page q (List.mem_append_left _ hq)
  have ⟨ht', _, hes', _, hpages'⟩ := hput s' (fun q hq => hk.page q (by simp [hq])) hleaf'
  have ⟨hl', hw'⟩ : levelOf (s'.page root) = levelOf (s.page root) ∧ (s'.page root).word 8 = (s.page root).word 8 := by
    rcases hroot with e | hroot
    · exact e ▸ ⟨hl, hw⟩
    · rw [hk.page root (by simp [hroot])]; exact ⟨rfl, rfl⟩
  have he : entries S s root = before ++ as.map (fun d => (d.key, d.content S s)) ++ (key.list, c.content S s) ::
      (bs.map (fun d => (d.key, d.content S s)) ++ behind) := by simp [entries, hes, entriesOf, hcs, hc]
  rw [he] at hsize
  rw [← entries, he] at hsorted
  rw [he, without_of_sorted hsorted]
  refine ⟨⟨by rw [hl']; exact ht', by rw [hl']; exact hlevel, ?_, ?_, ?_, ?_, hk.moves_le⟩, hf, hv⟩
  · rw [entries, hl', hes', he']; simp
  · rw [hw', hsize]; simp only [List.length_append, List.length_cons]; omega
  · refine hrest ▸ ha'.perm (.trans (.of_eq ?_) (hl' ▸ hpages'.append_right rest).symm)
    rw [hq']; simp only [List.cons_append, List.append_assoc]
  · exact hrest ▸ ⟨fun q hq => hk.page q (by simp [hq]), hk.limit, hk.size⟩

/-- The first page counts one entry less. -/
private theorem Changing.count_ok {es : List (Bytes × Bytes)} {n : Nat} (h : Changing S s s' roots root es (n + 1)) :
    Post (count (m := Model S) root 0 1) s' fun _ s'' => Changing S s s'' roots root es n ∧ freePages s'' = freePages s' ∧
      ∀ q, NodeOk S (s'.page q) → NodeOk S (s''.page q) := by
  have := PageSize.ge (S := S)
  have hin : root ∈ treePages S s' root ++ otherPages S s roots root := List.mem_append_left _ mem_pagesOf
  have ⟨hd, _, hne⟩ := List.nodup_append.1 h.accounts.nodup
  have ⟨p, hl, hp, _⟩ := locate_ok (S := S) (h.accounts.lt hin).2 h.accounts.size_le
  have hn : n < 2 ^ 64 := by have := h.number ▸ (s'.page root).word_lt (o := 8); omega
  unfold count
  refine .step hl (.step (word_eq hp (by omega)) ?_)
  rw [h.number, show n + 1 + 0 - 1 = n from rfl]
  refine .of_eq (setWord_eq hp (by omega) hn) ?_
  have ⟨hv, hc, hl⟩ := h.tree.firstNode.setWord (k := n)
  have hw := View.word_patch_wordBytes (v := s'.page root) (o := 8) hn
  generalize (s'.page root).patch 8 (wordBytes n) = v at *
  have ⟨ha, hf⟩ := h.accounts.write (v := v) hin
  rw [treePages, pagesOf_first, List.nodup_cons] at hd
  have ⟨ht, he, hq⟩ := h.tree.copy (s' := s'.set root v) (q := root) (by simpa using hv) (by simpa using hc) (by simpa using hl)
    fun r hr => Mem.set_page_of_ne fun e => hd.1 (e ▸ hr)
  have hl' : levelOf ((s'.set root v).page root) = levelOf (s'.page root) := by simpa using hl
  refine ⟨⟨by rw [hl']; exact ht, by rw [hl']; exact h.level, ?_, by simpa using hw, ?_, ⟨fun q hq => ?_, h.others.limit, h.others.size⟩, h.moves⟩,
    hf, fun q hq => ?_⟩
  · rw [StableTree.entries, hl', he]; exact h.entries
  · rw [treePages, hl', hq, ← pagesOf_first]; exact ha
  · rw [Mem.set_page_of_ne (hne root mem_pagesOf q hq).symm, h.others.page q hq]
  · by_cases e : q = root
    · rw [e, Mem.set_page]; exact hv
    · rwa [Mem.set_page_of_ne e]

/-- Pages may be joined, which changes no entries. -/
private theorem Changing.tidy_ok {es : List (Bytes × Bytes)} {n q less : Nat} {p : Page} (h : Changing S s s' roots root es n) (hp : At s' p q)
    (hv : NodeOk S (s'.page q)) :
    Post (tidy (m := Model S) root key p less) s' fun _ s'' => Changing S s s'' roots root es n ∧ freePages s' ≤ freePages s'' ∧
      s'.moves root ≤ s''.moves root := by
  refine .mono (StableTree.tidy_ok hp hv h.tree h.accounts) fun _ s'' h' => ?_
  rcases h' with e | ⟨ht, hl, he, ha, hk, hf, hw, hm, _⟩
  · rw [e]; exact ⟨h, Nat.le_refl _, Nat.le_refl _⟩
  · refine ⟨⟨ht, Nat.le_trans hl h.level, he.trans h.entries, hw.trans h.number, ha, ⟨fun q hq => ?_, hk.limit.trans h.others.limit,
      Nat.le_trans h.others.size hk.size⟩, fun r => Nat.le_trans (h.moves r) (hm r)⟩, hf, hm root⟩
    rw [hk.page q hq, h.others.page q hq]

theorem erase_ok (h : StoreOk S s roots) (hr : root ∈ roots) :
    Post (erase (m := Model S) root key) s fun answer s' => Changes S s s' roots root ∧ freePages s ≤ freePages s' ∧
      answer = (look key.list (entries S s root)).isSome ∧ entries S s' root = without key.list (entries S s root) := by
  have ht := (h.root root hr).tree
  have ha := h.split hr
  have hroom := h.room
  have ⟨p, place, as, bs, hfind, hp, _, hs⟩ := find_ok (key := key) ht (fun q hq => (ha.lt (List.mem_append_left _ hq)).2) ha.size_le
  have hfound : place.isFound = (look key.list (entries S s root)).isSome := by
    have ⟨_, _, _, e, e'⟩ : Post (contains (m := Model S) root key) s fun a _ => a = place.isFound ∧ a = (look key.list (entries S s root)).isSome :=
      .both (.step hfind (.pure rfl)) (.of_eq (contains_ok h hr) rfl)
    exact e.symm.trans e'
  unfold erase
  refine .step hfind ?_
  dsimp only
  split
  · next e =>
    have ⟨as, c, has, _, hc⟩ := hs.found e
    have hcs := hs.eq
    rw [has, List.append_assoc, List.singleton_append] at hcs
    rw [show place.index - 1 = as.length by simp [hs.index, has]]
    refine .seq (removeFound_ok h hr hp hc hcs) fun _ s₁ ⟨h₁, hf₁, hv₁⟩ => ?_
    refine .seq h₁.count_ok fun _ s₂ ⟨h₂, hf₂, hv₂⟩ => ?_
    refine .seq (moved_leaves h₂.accounts) fun _ s₃ ⟨ha₃, hk₃, hp₃, hf₃, hm₃, hm₃'⟩ => ?_
    have h₃ := h₂.congr ha₃ hk₃ hm₃
    refine .seq (h₃.tidy_ok ⟨hp.toNat, Nat.lt_of_lt_of_le hp.lt h₃.others.size⟩ (hp₃ ▸ hv₂ _ hv₁)) fun _ s₄ ⟨h₄, hf₄, hm₄⟩ => .pure ?_
    have := h₂.moves root
    exact ⟨h₄.changes h hr (by omega) (by omega), by omega, by rw [← hfound, e], h₄.entries⟩
  · next e =>
    refine .pure ⟨⟨h, fun _ _ _ => rfl, fun _ _ => ⟨Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩, rfl⟩, Nat.le_refl _, by simpa [e] using hfound, ?_⟩
    exact (without_of_look (by simpa [e] using hfound)).symm

/-! ## Trees come and go -/

/-- A page becomes a tree without entries. -/
private theorem Post.makeEmpty {α : Type} {p : Page} {x : Model S α} {Q : α → Mem → Prop} (hp : At s p root)
    (h : ∀ v, RootOk S (s.set root v) root → treePages S (s.set root v) root = [root] → entries S (s.set root v) root = [] → Post x (s.set root v) Q) :
    Post (do makeNode p 0; Memory.setWord p 8 0; x) s Q := by
  have := PageSize.ge (S := S)
  refine .seq (makeNode_ok hp (by omega) (by omega)) fun _ _ ⟨v, e, hv, hc, hl, _⟩ => ?_
  subst e
  refine .step (setWord_eq (hp.set ..) (by omega) (by omega)) ?_
  rw [Mem.set_set, Mem.set_page]
  have ⟨hv, hc', hl'⟩ := hv.setWord (k := 0)
  rw [hc] at hc'; rw [hl] at hl'
  have he : entries S (s.set root (v.patch 8 (wordBytes 0))) root = [] := by simp [entries, hl', entriesOf, hc']
  refine h _ ⟨?_, by simp [hl'], by rw [he]; simp⟩ (by simp [treePages, hl', pagesOf, hc']) he
  rw [Mem.set_page, hl']
  constructor <;> simp [hv, hl', hc']

theorem clear_ok (h : StoreOk S s roots) (hr : root ∈ roots) :
    Post (clear (m := Model S) root) s fun _ s' => Changes S s s' roots root ∧ entries S s' root = [] := by
  have := PageSize.ge (S := S)
  have ht := (h.root root hr).tree
  have ha := h.split hr
  have hlen := ha.length_le
  have hroom := h.room
  have hin : root ∈ treePages S s root ++ otherPages S s roots root := List.mem_append_left _ mem_pagesOf
  have ⟨p, hl, hp, _⟩ := locate_ok (S := S) (ha.lt hin).2 ha.size_le
  unfold clear
  refine .step hl (.seq (allocate_ok ha hroom) fun page s₁ ⟨ha₁, hk₁, _, hs₁⟩ => ?_)
  have ⟨q, hl, hq, _⟩ := locate_ok (S := S) (ha₁.lt (List.mem_cons_self ..)).2 ha₁.size_le
  refine .step hl (.seq (copyNode_ok ⟨hp.toNat, hs₁ ▸ hp.lt⟩ hq (by omega) (hk₁.page _ hin ▸ ht.firstNode)) fun _ s₂ ⟨v, e, hv, hc, hl, _⟩ => ?_)
  subst e
  rw [hk₁.page _ hin] at hc hl
  have ⟨ha₂, _⟩ := ha₁.write (v := v) (List.mem_cons_self ..)
  have hk₂ := hk₁.trans (.write (v := v) (List.nodup_cons.1 ha₁.nodup).1)
  -- The new page has the cells of the first one, and with them the pages below.
  have ⟨ht₂, _, hq₂⟩ := ht.copy (s' := s₁.set page v) (q := page) (by simpa using hv) (by simpa using hc) (by simpa using hl)
    fun q hq => hk₂.page q (List.mem_append_left _ (List.mem_of_mem_tail hq))
  have hl₂ : levelOf ((s₁.set page v).page page) = levelOf (s.page root) := by simpa using hl
  refine .seq (abandon_ok (q := page) (used := root :: otherPages S s roots root) (hl₂ ▸ ht₂.dropped) (ha₂.perm ?_)) fun _ s₃ ⟨ha₃, hk₃, _, hs₃⟩ => ?_
  · rw [treePages, treePages, hl₂, hq₂, pagesOf_first]
    exact List.perm_middle.symm.cons _
  refine .makeEmpty (root := root) ⟨hp.toNat, (ha₃.lt (List.mem_cons_self ..)).2⟩ fun v' ⟨ht₄, hl₄, hn₄⟩ hq₄ he₄ => ?_
  have ⟨ha₄, _⟩ := ha₃.write (v := v') (List.mem_cons_self ..)
  have hk₄ := (hk₂.mono fun q hq => List.mem_append_right _ hq).trans
    ((hk₃.mono fun q hq => .tail _ hq).trans (.write (v := v') (List.nodup_cons.1 ha₃.nodup).1))
  have h₄ : Changing S s (s₃.set root v') roots root [] 0 :=
    ⟨ht₄, hl₄, he₄, by rw [hn₄, he₄]; rfl, by rw [hq₄]; exact ha₄, ⟨hk₄.page, hk₄.limit, hk₄.size⟩, hk₄.moves_le⟩
  refine .seq (moved_leaves ha₄) fun _ s₅ ⟨ha₅, hk₅, _, _, hm₅, hm₅'⟩ => .seq (reserve_ok ha₅) fun isEnough s₆ ⟨ha₆, hk₆, _, hf₆⟩ => .pure ?_
  have h₆ := h₄.congr (hq₄ ▸ ha₆) (hq₄ ▸ ⟨fun q hq => (hk₆.page q hq).trans (hk₅.page q hq), hk₆.limit.trans hk₅.limit, Nat.le_trans hk₅.size hk₆.size⟩)
    fun r => hk₆.moves ▸ hm₅ r
  refine ⟨h₆.changes h hr (hk₆.moves ▸ Nat.lt_of_le_of_lt (h₄.moves root) hm₅') ?_, h₆.entries⟩
  -- `reserve` only fails when nothing is left of dropped trees. Then each page is in use, or it can be taken, or it is page 0. There was one that could be
  -- taken, and no more pages are in use now, so there still is one.
  have := ha₆.length_eq
  have := h₆.others.size
  rw [treePages, pagesOf_first] at hlen
  simp only [List.length_append, List.length_cons] at *
  cases isEnough <;> simp at hf₆ <;> omega

theorem create_ok (h : StoreOk S s roots) :
    Post (create (m := Model S)) s fun answer s' => (∀ r ∈ roots, entries S s' r = entries S s r ∧ Stays s s' r) ∧ s'.limit = s.limit ∧
      match answer with
      | some root => StoreOk S s' (root :: roots) ∧ entries S s' root = []
      | none => StoreOk S s' roots ∧ s'.limit < s'.size + (2 - freePages s') ∧ (s'.page 0).word 32 = 0 := by
  have := h.room
  unfold create
  refine .seq (reserve_ok h.accounts) fun isEnough s₁ ⟨ha₁, hk₁, _, hf₁⟩ => ?_
  split
  · next e =>
    simp only [e, ite_true] at hf₁
    refine .seq (allocate_ok ha₁ (by omega)) fun root s₂ ⟨ha₂, hk₂, _, _⟩ => ?_
    have ⟨p, hl, hp, _⟩ := locate_ok (S := S) (ha₂.lt (List.mem_cons_self ..)).2 ha₂.size_le
    refine .step hl (.makeEmpty hp fun v ht hq he => .pure ?_)
    have ⟨ha₃, hf₃⟩ := ha₂.write (v := v) (List.mem_cons_self ..)
    have hk₃ := (hk₁.trans hk₂).trans (.write (v := v) (List.nodup_cons.1 ha₂.nodup).1)
    have ⟨hq', ho⟩ := trees_congr h.root hk₃.page hk₃.moves_le
    refine ⟨fun r hr => (ho r hr).2, hk₃.limit, ⟨by rw [List.flatMap_cons, hq, hq']; exact ha₃, ?_, by omega⟩, he⟩
    exact List.forall_mem_cons.2 ⟨ht, fun r hr => (ho r hr).1⟩
  · next e =>
    simp only [e] at hf₁
    have ⟨hq, ho⟩ := trees_congr h.root hk₁.page hk₁.moves_le
    exact .pure ⟨fun r hr => (ho r hr).2, hk₁.limit, ⟨hq ▸ ha₁, fun r hr => (ho r hr).1, by omega⟩, hf₁⟩

theorem drop_ok (h : StoreOk S s (root :: roots)) :
    Post (drop (m := Model S) root) s fun _ s' => StoreOk S s' roots ∧ (∀ r ∈ roots, entries S s' r = entries S s r ∧ Stays s s' r) ∧ s'.limit = s.limit := by
  unfold drop
  refine .seq (abandon_ok (h.root root (List.mem_cons_self ..)).tree.dropped h.accounts) fun _ s₁ ⟨ha₁, hk₁, hf₁, _⟩ => ?_
  refine .mono (moved_leaves ha₁) fun _ s₂ ⟨ha₂, hk₂, _, hf₂, hm₂, _⟩ => ?_
  have ⟨hq, ho⟩ := trees_congr (fun r hr => h.root r (.tail _ hr)) (fun q hq => (hk₂.page q hq).trans (hk₁.page q hq)) fun r => hk₁.moves ▸ hm₂ r
  exact ⟨⟨hq ▸ ha₂, fun r hr => (ho r hr).1, by rw [hf₂, hf₁]; exact h.room⟩, fun r hr => (ho r hr).2, hk₂.limit.trans hk₁.limit⟩

/-! ## The store -/

/-- As long as no page is free, a new tree gets the first one that has never been used. -/
private theorem create_first (h : StoreOk S s roots) (hw : (s.page 0).word 16 = 0) (hf : 1 < freePages s) :
    Post (create (m := Model S)) s fun answer _ => answer = some ((s.page 0).word 8) := by
  have := PageSize.ge (S := S)
  have hs := h.accounts.size_le
  have hn := h.accounts.next_le
  have ⟨p, hl, hp, _⟩ := locate_ok (S := S) h.accounts.size_pos hs
  have hr : Post (reserve (m := Model S) 1) s fun isEnough s' => isEnough = true ∧ s' = s := by
    unfold reserve
    rw [reserve.go]
    refine .seq (Q := fun n s' => n = freePages s ∧ s' = s) ?_ fun n s' ⟨hn, hs'⟩ => ?_
    · unfold available
      exact .step hl (.step (word_eq hp (by omega)) (.step (word_eq hp (by omega)) (.step size_eq (.pure ⟨rfl, rfl⟩))))
    · rw [ite_eq_left (hn ▸ hf)]
      exact .pure ⟨rfl, hs'⟩
  have ha : Post (allocate (m := Model S)) s fun page _ => page = (s.page 0).word 8 := by
    unfold allocate
    refine .step hl (.step (word_eq hp (by omega)) ?_)
    rw [ite_eq_left hw]
    exact .step (word_eq hp (by omega)) (.step (setWord_eq hp (by omega) (by omega)) (.pure rfl))
  unfold create
  refine .seq hr fun _ s' ⟨e, e'⟩ => ?_
  rw [ite_eq_left e, e']
  refine .seq (.both (allocate_ok h.accounts h.room) ha) fun page s₁ ⟨⟨ha, _⟩, e⟩ => ?_
  have ⟨p, hl, hp, _⟩ := locate_ok (S := S) (ha.lt (List.mem_cons_self ..)).2 ha.size_le
  exact .step hl (.makeEmpty hp fun _ _ _ _ => .pure (by rw [e]))

/-- A new store has one tree, its directory. -/
theorem openStore_new (h : s.size = 0) :
    Post (openStore (m := Model S)) s fun answer s' => match answer with
      | .ok _ => StoreOk S s' [directory] ∧ entries S s' directory = []
      | .error _ => s' = s ∧ s.limit < growth := by
  have := PageSize.ge (S := S)
  have := PageSize.le (S := S)
  have hmark : storeMark (Model S) < 2 ^ 64 := by simp only [storeMark, Memory.pageSize]; omega
  unfold openStore
  refine .step size_eq ?_
  rw [ite_eq_left h]
  by_cases hg : s.size + growth ≤ s.limit
  · refine .step (a := true) (s' := { s with size := s.size + growth }) (by simp [Memory.grow, hg]) ?_
    rw [ite_eq_left rfl]
    generalize hs₁ : ({ s with size := s.size + growth } : Mem) = s₁
    have hsize : s₁.size = 128 := by simp [← hs₁, h, growth]
    have ⟨p, hl, hp, _⟩ := locate_ok (S := S) (s := s₁) (n := 0) (by omega) (by omega)
    refine .step hl ?_
    iterate 5 refine .step (setWord_eq ⟨hp.toNat, hp.lt⟩ (by omega) (by omega)) ?_
    simp only [Mem.set_set, Mem.set_page]
    generalize hv : View.patch _ 32 _ = v
    have ⟨h₀, h₈, h₁₆, h₂₄, h₃₂⟩ : v.word 0 = storeMark (Model S) ∧ v.word 8 = 1 ∧ v.word 16 = 0 ∧ v.word 24 = 0 ∧ v.word 32 = 0 := by
      subst hv; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> read_patches
    have hf : freePages (s₁.set 0 v) = 127 := by simp [freePages, h₈, h₂₄, hsize]
    have hs₂ : StoreOk S (s₁.set 0 v) [] := by
      refine ⟨⟨by simp [hsize], by simp [h₀], by simp [h₈, hsize], [], [], ?_⟩, by simp, by omega⟩
      simp [Linked, h₈, h₁₆, h₂₄, h₃₂]
    refine .seq (.both (create_ok hs₂) (create_first hs₂ (by simp [h₁₆]) (by omega))) fun answer s₃ ⟨⟨_, _, h₃⟩, e⟩ => .pure ?_
    subst e
    simpa [h₈, directory] using h₃
  · refine .step (a := false) (s' := s) (by simp [Memory.grow, hg]) ?_
    exact .pure ⟨rfl, by omega⟩

/-- A store that is there is opened without any change. -/
theorem openStore_again (h : StoreOk S s roots) : openStore (m := Model S) s = some (.ok (), s) := by
  have := PageSize.ge (S := S)
  have hs := h.accounts.size_pos
  have ⟨p, hl, hp, _⟩ := locate_ok (S := S) hs h.accounts.size_le
  obtain ⟨_, _, e, rfl, rfl⟩ : Post (openStore (m := Model S)) s fun answer s' => answer = .ok () ∧ s' = s := by
    unfold openStore
    refine .step size_eq ?_
    rw [ite_eq_right (by omega)]
    refine .step hl (.step (word_eq hp (by omega)) ?_)
    rw [ite_eq_left h.accounts.mark]
    exact .pure ⟨rfl, rfl⟩
  exact e

/-- Memory with anything else is left alone. -/
theorem openStore_other (h : s.size ≠ 0) (hs : s.size ≤ 2 ^ 32) (hm : (s.page 0).word 0 ≠ storeMark (Model S)) :
    Post (openStore (m := Model S)) s fun answer s' => s' = s ∧ ∃ message, answer = .error message := by
  have := PageSize.ge (S := S)
  have ⟨p, hl, hp, _⟩ := locate_ok (S := S) (Nat.pos_of_ne_zero h) hs
  unfold openStore
  refine .step size_eq ?_
  rw [ite_eq_right h]
  refine .step hl (.step (word_eq hp (by omega)) ?_)
  rw [ite_eq_right hm]
  split <;> exact .pure ⟨rfl, _, rfl⟩

end IC.StableTree

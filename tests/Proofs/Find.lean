/-
Entries are found (IC/StableTree/Basic.lean): what a tree answers is what a sorted map with its entries does.

Before that comes what insertion and erasure need as well: what an operation does to a store.
-/
import Proofs.Outside

namespace IC.StableTree

variable {S : Nat} [PageSize S] {s s' : Mem} {roots : List Nat} {root : Nat} {key : ByteArray}

/-! ## What an operation does to a store -/

/-- What a loop over the tree with this first page can rely on: it can see from `moves` whether its place may be another one now. -/
structure Stays (s s' : Mem) (root : Nat) : Prop where
  moves : s.moves root ≤ s'.moves root
  places : s'.moves root = s.moves root →
    levelOf (s'.page root) = levelOf (s.page root) ∧ leavesOf s' (levelOf (s'.page root)) root = leavesOf s (levelOf (s.page root)) root

/-- What an operation on one tree does to a store: the other trees have the same entries. -/
structure Changes (S : Nat) (s s' : Mem) (roots : List Nat) (root : Nat) : Prop where
  store : StoreOk S s' roots
  others : ∀ r ∈ roots, r ≠ root → entries S s' r = entries S s r
  stays : ∀ r ∈ roots, Stays s s' r
  limit : s'.limit = s.limit

section
omit [PageSize S]

/-- An operation that leaves the pages of a tree alone leaves the tree alone. -/
theorem Stays.of_pages {level : Nat} (h : ∀ q ∈ pagesOf S s level root, s'.page q = s.page q) (hl : level = levelOf (s.page root))
    (hm : s.moves root ≤ s'.moves root) : Stays s s' root := by
  subst hl
  exact ⟨hm, fun _ => by rw [h root mem_pagesOf]; exact ⟨rfl, leavesOf_congr h⟩⟩

theorem entries_of_pages {level : Nat} (h : ∀ q ∈ pagesOf S s level root, s'.page q = s.page q) (hl : level = levelOf (s.page root)) :
    entries S s' root = entries S s root := by
  subst hl
  rw [entries, h root mem_pagesOf, entriesOf_congr h, entries]

/-- What holds of the trees whose pages stay as they are. -/
theorem RootOk.congr (h : RootOk S s root) (hp : ∀ q ∈ treePages S s root, s'.page q = s.page q) :
    RootOk S s' root ∧ treePages S s' root = treePages S s root := by
  have e := hp root mem_pagesOf
  rw [treePages, e, pagesOf_congr hp]
  exact ⟨⟨by rw [e]; exact h.tree.congr hp, by rw [e]; exact h.level, by rw [e, entries_of_pages hp rfl]; exact h.size⟩, rfl⟩

theorem StoreOk.sorted (h : StoreOk S s roots) (hr : root ∈ roots) : Sorted (entries S s root) := (h.root root hr).tree.sorted

/-- Each page of a tree in the store is one that there is. -/
theorem StoreOk.lt [PageSize S] (h : StoreOk S s roots) (hr : root ∈ roots) {q : Nat} (hq : q ∈ treePages S s root) : q < s.size :=
  (h.accounts.lt (List.mem_flatMap.2 ⟨root, hr, hq⟩)).2

end

/-! ## A key in a list of entries -/

section
variable {before part behind : List (Bytes × Bytes)} {k v : Bytes}

/-- Only a part of a list matters for a key if all keys before this part are smaller, and all keys behind it are larger. -/
theorem look_parts (h : ∀ e ∈ before, e.1 < k) (h' : ∀ e ∈ behind, k < e.1) : look k (before ++ (part ++ behind)) = look k part := by
  have h₁ : before.find? (fun e => e.1 = k) = none := by grind
  have h₂ : behind.find? (fun e => e.1 = k) = none := by grind
  simp [look, h₁, h₂]

-- The same if this part is the entry with the key, or nothing.

theorem look_found (h : ∀ e ∈ before, e.1 < k) (h' : ∀ e ∈ behind, k < e.1) : look k (before ++ (k, v) :: behind) = some v :=
  (look_parts (part := [(k, v)]) h h').trans (by simp [look])

theorem look_notFound (h : ∀ e ∈ before, e.1 < k) (h' : ∀ e ∈ behind, k < e.1) : look k (before ++ behind) = none :=
  look_parts (part := []) h h'

end

/-! ## A key in the leaf for it -/

section
omit [PageSize S]
variable {level page : Nat} {lo k : Bytes} {hi : Option Bytes} {place : Place} {as bs : List Cell}

/-- All keys before the leaf for a key are smaller, and all keys behind it are larger. The hypotheses are what `TreeOk.leaf` says of them. -/
theorem beside_leaf {before behind : List (Bytes × Bytes)} (hlo : lo ≤ k) (hhi : Under hi k) (h : ∀ e ∈ before, e.1 < lo)
    (h' : ∀ e ∈ behind, ∃ b, hi = some b ∧ b ≤ e.1) : (∀ e ∈ before, e.1 < k) ∧ ∀ e ∈ behind, k < e.1 := by
  refine ⟨fun e he => Std.lt_of_lt_of_le (h e he) hlo, fun e he => ?_⟩
  have ⟨b, hb, hle⟩ := h' e he
  exact Std.lt_of_lt_of_le (hhi b hb) hle

/-- The leaf for a key is right, and its pages are pages of the tree. -/
theorem TreeOk.leaf_ok (h : TreeOk S s level page lo hi) (hlo : lo ≤ k) (hhi : Under hi k) :
    (∃ lo' hi', LeafOk S s (leafOf s k level page) lo' hi') ∧ ∀ q ∈ pagesOf S s 0 (leafOf s k level page), q ∈ pagesOf S s level page := by
  have ⟨lo', hi', _, _, _, _, _, _, _, _, hl, _, _, _, _, hpages, _⟩ := h.leaf hlo hhi
  exact ⟨⟨lo', hi', hl⟩, fun q hq => hpages.mem_iff.2 (List.mem_append_left _ hq)⟩

/-- A key that is found is the one of the last cell up to its place. The keys before it are smaller. -/
theorem Splits.last {cs : List Cell} (h : Splits cs 0 k place as bs) (hs : cs.Pairwise fun a b => a.key < b.key) (hf : place.isFound = true) :
    ∃ as' c, as = as' ++ [c] ∧ cs = as' ++ c :: bs ∧ place.index = as'.length + 1 ∧ c.key = k ∧ ∀ d ∈ as', d.key < k := by
  have ⟨as', c, e, _, hc⟩ := h.found hf
  have hcs : cs = as' ++ c :: bs := by simp [h.eq, e]
  refine ⟨as', c, e, hcs, by simp [h.index, e], hc, fun d hd => ?_⟩
  rw [hcs, List.pairwise_append] at hs
  exact hc ▸ hs.2.2 d hd c (by simp)

/-- What a tree has of a key: the value of the last cell up to its place in the leaf, if it is found there. -/
theorem TreeOk.look_eq (h : TreeOk S s level page lo hi) (hlo : lo ≤ k) (hhi : Under hi k)
    (hsp : Splits (cellsOf (s.page (leafOf s k level page))) 0 k place as bs) :
    look k (entriesOf S s level page) = if place.isFound then as.getLast?.map (Cell.content S s) else none := by
  have ⟨_, _, _, _, _, _, _, hlo, hhi, _, hl, e, hbefore, hbehind, _⟩ := h.leaf hlo hhi
  have ⟨hbefore, hbehind⟩ := beside_leaf hlo hhi hbefore hbehind
  rw [e, look_parts hbefore hbehind, entriesOf]
  split
  next hf =>
    have ⟨as', c, e, hcs, _, hc, hlt⟩ := hsp.last hl.sorted hf
    rw [hcs, List.map_append, List.map_cons, hc, look_found (by simpa using hlt) (by simpa using hsp.lt)]
    simp [e]
  next hf =>
    rw [hsp.eq, List.map_append]
    exact look_notFound (by simpa using hsp.notFound (by simpa using hf)) (by simpa using hsp.lt)

/-- A key is found if the tree has it, and only then. -/
theorem TreeOk.isFound_eq (h : TreeOk S s level page lo hi) (hlo : lo ≤ k) (hhi : Under hi k)
    (hsp : Splits (cellsOf (s.page (leafOf s k level page))) 0 k place as bs) : place.isFound = (look k (entriesOf S s level page)).isSome := by
  rw [h.look_eq hlo hhi hsp]
  split
  next hf =>
    have ⟨_, _, e, _⟩ := hsp.found hf
    simp [e, hf]
  next hf => simpa using hf

end

/-! ## Search -/

omit [PageSize S] in
/-- If a program can only have this result, it has it. -/
private theorem eq_of_post {α : Type} {x : Model S α} {a : α} (h : Post x s fun a' s'' => a' = a ∧ s'' = s') : x s = some (a, s') := by
  have ⟨_, _, e, rfl, rfl⟩ := h
  exact e

/-- The way down from a page ends at the leaf for the key, and changes nothing. -/
private theorem leafFrom_ok {level page : Nat} {lo : Bytes} {hi : Option Bytes} {isLast : Bool} (h : TreeOk S s level page lo hi)
    (hs : ∀ q ∈ pagesOf S s level page, q < s.size) (hs' : s.size ≤ 2 ^ 32) :
    Post (leafFrom (m := Model S) key level page isLast) s fun a s' => s' = s ∧ a.1 = leafOf s key.list level page := by
  induction level generalizing page lo hi isLast with
  | zero => exact .pure ⟨rfl, rfl⟩
  | succ level ih =>
    have := PageSize.ge (S := S)
    have ⟨hn, hk⟩ := h
    have ⟨p, e, hp, _⟩ := locate_ok (S := S) (hs page mem_pagesOf) hs'
    have hcount : 1 ≤ countOf (s.page page) := by rw [← length_cellsOf]; exact List.length_pos_iff.2 hn.nonempty
    have ⟨place, as, bs, e', hsp⟩ := search_ok (key := key) (isLast := isLast) hp (by omega) hn.node hcount (KidsOk.sorted hk).1
    -- The last cell up to the place is the one for the key.
    obtain ⟨as, c, rfl⟩ := (List.eq_nil_or_concat as).resolve_left (List.ne_nil_of_length_pos hsp.first_le)
    have hcs : cellsOf (s.page page) = as ++ c :: bs := by simp [hsp.eq]
    have hc : c ∈ cellsOf (s.page page) := by simp [hcs]
    have hfor : cellFor key.list (cellsOf (s.page page)) = c := by
      rw [hcs]
      exact cellFor_eq (hcs ▸ hk) (fun hne => hsp.le c (by cases as <;> simp_all)) hsp.lt
    have hi : place.index - 1 < (cellsOf (s.page page)).length := by simp [hsp.index, hcs]
    have hchild : (cellsOf (s.page page))[place.index - 1] = c := by simp [hsp.index, hcs]
    unfold leafFrom
    refine .step e ?_
    refine .step (short_eq hp (by omega)) ?_
    refine .step e' ?_
    refine .step (childAt_eq hp hn.node hi (by rw [hchild]; exact (hn.value c hc).1)) ?_
    rw [hchild, leafOf, hfor]
    exact ih (KidsOk.bounds (hcs ▸ hk)).2.2.2 fun q hq => hs q (.tail _ (List.mem_flatMap.2 ⟨c, hc, hq⟩))

/-- The leaf for a key is found, and the place in it. -/
theorem find_ok (h : TreeOk S s (levelOf (s.page root)) root [] none) (hs : ∀ q ∈ treePages S s root, q < s.size) (hs' : s.size ≤ 2 ^ 32) :
    ∃ p place as bs, find (m := Model S) root key s = some ((p, place), s) ∧ At s p (leafOf s key.list (levelOf (s.page root)) root) ∧
      p = (leafOf s key.list (levelOf (s.page root)) root).toUInt64 ∧
      Splits (cellsOf (s.page (leafOf s key.list (levelOf (s.page root)) root))) 0 key.list place as bs := by
  have := PageSize.ge (S := S)
  have ⟨⟨_, _, hl⟩, hpages⟩ := h.leaf_ok (k := key.list) (List.nil_le _) nofun
  have ⟨p, e, hp, _⟩ := locate_ok (S := S) (hs root mem_pagesOf) hs'
  have ⟨⟨leaf, isLast⟩, _, e₁, rfl, hleaf⟩ := leafFrom_ok (key := key) (isLast := true) h hs hs'
  have ⟨q, e₂, hq, hq'⟩ := locate_ok (S := S) (hs _ (hpages _ mem_pagesOf)) hs'
  have ⟨place, as, bs, e₃, hsp⟩ := search_ok (key := key) (isLast := isLast) hq (by omega) hl.node (Nat.zero_le _) hl.sorted
  refine ⟨q, place, as, bs, eq_of_post ?_, hq, hq', hsp⟩
  rw [← hleaf] at e₂
  exact .step e (.step (short_eq hp (by omega)) (.step e₁ (.step e₂ (.step e₃ (.pure ⟨rfl, rfl⟩)))))

theorem get?_ok (h : StoreOk S s roots) (hr : root ∈ roots) :
    Post (get? (m := Model S) root key) s fun a s' => s' = s ∧ a.map ByteArray.list = look key.list (entries S s root) := by
  have ht := (h.root root hr).tree
  have ⟨⟨_, _, hl⟩, hpages⟩ := ht.leaf_ok (k := key.list) (List.nil_le _) nofun
  have ⟨p, place, as, bs, e, hp, _, hsp⟩ := find_ok (key := key) ht (fun _ => h.lt hr) h.accounts.size_le
  rw [entries, ht.look_eq (List.nil_le _) nofun hsp]
  generalize leafOf s key.list (levelOf (s.page root)) root = n at *
  unfold get?
  refine .step e ?_
  dsimp only
  split
  next hf =>
    have ⟨as', c, has, hcs, hi, _⟩ := hsp.last hl.sorted hf
    have hi' : place.index - 1 < (cellsOf (s.page n)).length := by simp [hi, hcs]
    have hcell : (cellsOf (s.page n))[place.index - 1] = c := by simp [hi, hcs]
    refine .step (slot_eq hp hl.node hi') ?_
    refine .seq (valueAt_ok none hp h.accounts.size_le hl.node hi' ?_ fun q hq => ?_) fun value _ ⟨hs, hv⟩ => .pure ⟨hs, by simp [hv, hcell, has, firstOf]⟩
    · exact (hl.entry _ (List.getElem_mem _)).outside
    · exact h.lt hr (hpages q (.tail _ (List.mem_flatMap.2 ⟨_, List.getElem_mem _, hq⟩)))
  next => exact .pure ⟨rfl, rfl⟩

theorem contains_ok (h : StoreOk S s roots) (hr : root ∈ roots) :
    contains (m := Model S) root key s = some ((look key.list (entries S s root)).isSome, s) := by
  have ht := (h.root root hr).tree
  have ⟨_, _, _, _, e, _, _, hsp⟩ := find_ok (key := key) ht (fun _ => h.lt hr) h.accounts.size_le
  exact eq_of_post (.step e (.pure ⟨ht.isFound_eq (List.nil_le _) nofun hsp, rfl⟩))

theorem size_ok (h : StoreOk S s roots) (hr : root ∈ roots) : size (m := Model S) root s = some ((entries S s root).length, s) := by
  have := PageSize.ge (S := S)
  have ⟨_, e, hp, _⟩ := locate_ok (S := S) (h.lt hr mem_pagesOf) h.accounts.size_le
  exact eq_of_post (.step e (.of_eq (word_eq hp (by omega)) ⟨(h.root root hr).size, rfl⟩))

end IC.StableTree

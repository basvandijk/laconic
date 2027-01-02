/-
Loops (IC/StableTree/Range.lean): each step gives the first entry behind the last one that the tree has at this moment.
-/
import Proofs.Find

namespace IC.StableTree

variable {S : Nat} [PageSize S] {s s' : Mem} {roots : List Nat}

/-- Is a key in the range? -/
def Range.Has (r : Range) (key : Bytes) : Prop := r.start.list ≤ key ∧ Under (r.stop.map ByteArray.list) key

/-- Does a loop come to this key later, if the last one was `last`? -/
def Range.IsAhead (r : Range) (last : Option Bytes) (key : Bytes) : Prop :=
  r.Has key ∧ ∀ k, last = some k → if r.down then key < k else k < key

open Classical in
/-- The entries that a loop still comes to, in its order. -/
noncomputable def Range.ahead (r : Range) (last : Option Bytes) (es : List (Bytes × Bytes)) : List (Bytes × Bytes) :=
  let es := es.filter fun e => r.IsAhead last e.1
  if r.down then es.reverse else es

open Classical in
/-- The place that a loop remembers is right, in the tree as it was when the loop looked for it: the cells from `first` to before `last` of a leaf are the next
ones that it comes to, and those behind them begin at `beside`, if there are any. -/
def Range.Placed (r : Range) (s : Mem) (last : Option Bytes) (c : Cursor) : Prop :=
  ∃ before behind q keys, leavesOf s (levelOf (s.page r.root)) r.root = before ++ (q, keys) :: behind ∧ c.page = q.toUInt64 ∧ c.last ≤ keys.length ∧
    let all := (leavesOf s (levelOf (s.page r.root)) r.root).flatMap (·.2)
    let here := (keys.take c.last).drop c.first
    all.filter (fun k => r.IsAhead last k) =
      if r.down then (match c.beside with | none => [] | some b => all.filter fun k => r.Has k ∧ k < b.list) ++ here
      else here ++ (match c.beside with | none => [] | some b => all.filter fun k => r.Has k ∧ b.list ≤ k)

/-- What holds of a loop between its steps. `last` is the key that it came to last. -/
structure Range.CursorOk (r : Range) (s : Mem) (last : Option Bytes) (c : Cursor) : Prop where
  begun : c.hasBegun = last.isSome
  key : ∀ k, last = some k → c.key.list = k
  moves : c.moves ≤ s.moves r.root
  placed : c.moves = s.moves r.root → r.Placed s last c
  /-- The keys from which a loop looks for its place are in the range. -/
  last_has : ∀ k, last = some k → r.Has k
  beside_has : ∀ b, c.beside = some b → r.Has b.list

namespace Range

open scoped Classical

/-! ## How a loop finds its place

The leaves of a tree have the keys of its entries, in order. Between two leaves there is a separator: a key of a page above them. So if a loop goes up, what is
ahead of it from some key on is in the leaf for this key, or not below the separator behind this leaf (`LeafAt.ahead_up`). If it goes down, what is ahead is in
the leaf, or below the separator before it (`LeafAt.ahead_down`). If the leaf has nothing of it, the loop looks again, from this separator on. There are fewer
separators than pages, so it has enough rounds for that. -/

/-- The keys of a page. -/
private abbrev pageKeys (v : View) : List Bytes := (cellsOf v).map Cell.key

/-- The keys of a tree whose first page has this level. -/
private abbrev treeKeys (s : Mem) (level page : Nat) : List Bytes := (leavesOf s level page).flatMap (·.2)

/-! ## Keys in order -/

private theorem under_of_le {hi : Option Bytes} {a b : Bytes} (h : Under hi b) (h' : a ≤ b) : Under hi a := fun k hk => List.lt_of_le_of_lt h' (h k hk)

/-- The first `n` keys have a property, and the others do not. -/
private structure Cut (p : Bytes → Prop) (n : Nat) (keys : List Bytes) : Prop where
  le : n ≤ keys.length
  yes : ∀ k ∈ keys.take n, p k
  no : ∀ k ∈ keys.drop n, ¬ p k

private theorem Cut.congr {p q : Bytes → Prop} {n : Nat} {keys : List Bytes} (h : Cut p n keys) (hpq : ∀ k, p k ↔ q k) : Cut q n keys := by
  rwa [← show p = q from funext fun k => propext (hpq k)]

private theorem Cut.of_cells {p : Bytes → Prop} {cs as bs : List Cell} (h : cs = as ++ bs) (has : ∀ c ∈ as, p c.key) (hbs : ∀ c ∈ bs, ¬ p c.key) :
    Cut p as.length (cs.map Cell.key) := by
  subst h
  exact ⟨by simp, by simpa [← List.map_take] using has, by simpa [← List.map_drop] using hbs⟩

private theorem Cut.whole {p : Bytes → Prop} {v : View} (h : ∀ c ∈ cellsOf v, p c.key) : Cut p (countOf v) (pageKeys v) := by
  simpa using Cut.of_cells (List.append_nil _).symm h nofun

/-- No cells are from `first` to before `last` if `last` is not above `first`. -/
private theorem none_between {first last : Nat} (h : last ≤ first) {keys : List Bytes} : (keys.take last).drop first = [] :=
  List.drop_eq_nil_of_le (Nat.le_trans (List.length_take_le ..) h)

/-- The keys between two cuts. -/
private theorem Cut.between {p q : Bytes → Prop} [DecidablePred p] [DecidablePred q] {m n : Nat} {keys : List Bytes} (hp : Cut (fun k => ¬ p k) m keys)
    (hq : Cut q n keys) : keys.filter (fun k => p k ∧ q k) = (keys.take n).drop m := by
  have h₁ : (keys.drop n).filter (fun k => p k ∧ q k) = [] := List.filter_eq_nil_iff.2 fun k hk h => hq.no k hk (of_decide_eq_true h).2
  have h₂ : ((keys.take n).take m).filter (fun k => p k ∧ q k) = [] := List.filter_eq_nil_iff.2 fun k hk h => by
    rw [List.take_take, Nat.min_comm, ← List.take_take] at hk
    exact hp.yes k (List.mem_of_mem_take hk) (of_decide_eq_true h).1
  have h₃ : ((keys.take n).drop m).filter (fun k => p k ∧ q k) = (keys.take n).drop m := List.filter_eq_self.2 fun k hk => decide_eq_true
    ⟨Classical.not_not.1 (hp.no k (by rw [List.drop_take] at hk; exact List.mem_of_mem_take hk)), hq.yes k (List.mem_of_mem_drop hk)⟩
  conv => lhs; rw [← List.take_append_drop n keys, ← List.take_append_drop m (keys.take n)]
  simp only [List.filter_append, h₁, h₂, h₃, List.nil_append, List.append_nil]

section
omit [PageSize S]

/-! ## Leaves -/

/-- The keys of a tree are those of its entries. -/
private theorem treeKeys_eq (S : Nat) {level page : Nat} : treeKeys s level page = (entriesOf S s level page).map (·.1) := by
  induction level generalizing page with
  | zero => simp [treeKeys, leavesOf, entriesOf]
  | succ level ih => simp only [treeKeys, leavesOf, entriesOf, List.flatMap_assoc, List.map_flatMap, ← ih]

/-- The keys below cells that are side by side are within the bounds of these. -/
private theorem keys_of_kids {level : Nat} {lo : Bytes} {hi : Option Bytes} {cs : List Cell} (h : KidsOk S s level lo hi cs) :
    ∀ k ∈ cs.flatMap fun c => treeKeys s level c.child, lo ≤ k ∧ Under hi k := by
  intro k hk
  obtain ⟨c, hc, hk⟩ := List.mem_flatMap.1 hk
  rw [treeKeys_eq S] at hk
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk
  obtain ⟨as, bs, rfl⟩ := List.append_of_mem hc
  have ⟨h₁, _, h₂, h₃⟩ := h.bounds
  have ⟨h₄, h₅⟩ := h₃.bounds e he
  exact ⟨List.le_trans h₁ h₄, h₂ _ h₅⟩

/-- The keys in the pages above the leaves. -/
private def separators (s : Mem) : (level page : Nat) → List Bytes
  | 0, _ => []
  | level + 1, page => (cellsOf (s.page page)).flatMap fun c => c.key :: separators s level c.child

/-- There are fewer of them than pages. -/
private theorem length_separators {level page : Nat} : (separators s level page).length < (pagesOf S s level page).length := by
  induction level generalizing page with
  | zero => simp [separators, pagesOf]
  | succ level ih =>
    simp only [separators, pagesOf, List.length_cons, Nat.lt_succ_iff]
    generalize cellsOf (s.page page) = cs
    induction cs with
    | nil => simp
    | cons c cs ih' =>
      have := @ih c.child
      simp only [List.flatMap_cons, List.length_append, List.length_cons] at ih' ⊢
      omega

/-- `q` is a leaf of a tree for the keys from `lo` on and below `hi`. It is for those from `lo'` on and below `hi'`: bounds of the tree, or separators. -/
private structure LeafAt (S : Nat) (s : Mem) (level page : Nat) (lo : Bytes) (hi : Option Bytes) (q : Nat) (lo' : Bytes) (hi' : Option Bytes) : Prop where
  leaf : LeafOk S s q lo' hi'
  mem : q ∈ pagesOf S s level page
  lt : Under hi' lo'
  lo_le : lo ≤ lo'
  le_hi : ∀ k, Under hi' k → Under hi k
  low : lo' = lo ∨ lo' ∈ separators s level page
  high : hi' = hi ∨ ∃ b ∈ separators s level page, hi' = some b
  leaves : ∃ before behind, leavesOf s level page = before ++ (q, pageKeys (s.page q)) :: behind ∧
    (∀ k ∈ before.flatMap (·.2), k < lo') ∧ ∀ k ∈ behind.flatMap (·.2), ¬ Under hi' k

private theorem LeafAt.self {page : Nat} {lo : Bytes} {hi : Option Bytes} (h : TreeOk S s 0 page lo hi) (hlt : Under hi lo) :
    LeafAt S s 0 page lo hi page lo hi :=
  ⟨h, mem_pagesOf, hlt, List.le_refl _, fun _ h => h, .inl rfl, .inl rfl, [], [], rfl, nofun, nofun⟩

/-- A leaf below a cell of a page is one of the tree of this page. -/
private theorem LeafAt.up {level page q : Nat} {lo lo' : Bytes} {hi hi' : Option Bytes} {as bs : List Cell} {c : Cell}
    (hl : LeafAt S s level c.child (loAt lo as c) (hiAt hi bs) q lo' hi') (h : KidsOk S s level lo hi (as ++ c :: bs))
    (hcs : cellsOf (s.page page) = as ++ c :: bs) : LeafAt S s (level + 1) page lo hi q lo' hi' := by
  obtain ⟨before, behind, e, h₁, h₂⟩ := hl.leaves
  have ⟨h₃, _, h₄, _⟩ := h.bounds
  have hsep (k : Bytes) (hk : k ∈ separators s level c.child) : k ∈ separators s (level + 1) page := by simp [separators, hcs, hk]
  refine ⟨hl.leaf, by simp [pagesOf, hcs, hl.mem], hl.lt, List.le_trans h₃ hl.lo_le, fun k hk => h₄ k (hl.le_hi k hk), ?_, ?_,
    as.flatMap (fun d => leavesOf s level d.child) ++ before, behind ++ bs.flatMap fun d => leavesOf s level d.child,
    by simp [leavesOf, hcs, e], fun k hk => ?_, fun k hk hk' => ?_⟩
  · rcases hl.low with rfl | hl
    · by_cases ha : as = [] <;> simp [loAt, ha, separators, hcs]
    · exact .inr (hsep _ hl)
  · rcases hl.high with rfl | ⟨b, hb, rfl⟩
    · cases bs with
      | nil => exact .inl rfl
      | cons d bs => exact .inr ⟨d.key, by simp [separators, hcs], rfl⟩
    · exact .inr ⟨b, hsep _ hb, rfl⟩
  · rw [List.flatMap_append, List.flatMap_assoc, List.mem_append] at hk
    rcases hk with hk | hk
    · have hne : as ≠ [] := by rintro rfl; simp at hk
      have hlo := hl.lo_le
      rw [loAt, ite_eq_right hne] at hlo
      exact Std.lt_of_lt_of_le ((keys_of_kids ((kidsOk_append hne).1 h).1 k hk).2 _ rfl) hlo
    · exact h₁ k hk
  · rw [List.flatMap_append, List.flatMap_assoc, List.mem_append] at hk
    rcases hk with hk | hk
    · exact h₂ k hk hk'
    · cases bs with
      | nil => simp at hk
      | cons d bs =>
        have h : KidsOk S s level lo hi ((as ++ [c]) ++ d :: bs) := by simpa using h
        exact (keys_of_kids ((kidsOk_append (by simp)).1 h).2 k hk).1 (hl.le_hi k hk' _ rfl)

/-- The keys with a property are in the leaves before this one, in this one, and in those behind it. -/
private theorem LeafAt.filter {level page q : Nat} {lo lo' : Bytes} {hi hi' : Option Bytes} (hl : LeafAt S s level page lo hi q lo' hi') (p : Bytes → Prop)
    [DecidablePred p] :
    (treeKeys s level page).filter (fun k => p k) = (treeKeys s level page).filter (fun k => p k ∧ k < lo') ++
      ((pageKeys (s.page q)).filter (fun k => p k) ++ (treeKeys s level page).filter fun k => p k ∧ ¬ Under hi' k) := by
  obtain ⟨before, behind, e, h₁, h₂⟩ := hl.leaves
  have hkeys (k : Bytes) (hk : k ∈ pageKeys (s.page q)) : lo' ≤ k ∧ Under hi' k := by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk; exact ⟨hl.leaf.lo c hc, hl.leaf.hi c hc⟩
  have hlt (k : Bytes) (h : k < lo') : Under hi' k := under_of_le hl.lt (List.le_of_lt h)
  have hall (ks : List Bytes) (p' : Bytes → Prop) [DecidablePred p'] (h : ∀ k ∈ ks, p' k) : ks.filter (fun k => p k ∧ p' k) = ks.filter fun k => p k :=
    List.filter_congr fun k hk => decide_eq_decide.2 (and_iff_left (h k hk))
  have hno (ks : List Bytes) (p' : Bytes → Prop) [DecidablePred p'] (h : ∀ k ∈ ks, ¬ p' k) : ks.filter (fun k => p k ∧ p' k) = [] :=
    List.filter_eq_nil_iff.2 fun k hk h' => h k hk (of_decide_eq_true h').2
  simp only [treeKeys, e, List.flatMap_append, List.flatMap_cons, List.filter_append]
  rw [hall _ _ h₁, hno _ _ fun k hk => List.not_lt.2 (hkeys k hk).1, hno _ _ fun k hk h => h₂ k hk (hlt k h),
    hno _ _ fun k hk => Classical.not_not.2 (hlt k (h₁ k hk)), hno _ _ fun k hk => Classical.not_not.2 (hkeys k hk).2, hall _ _ h₂]
  simp only [List.append_nil, List.nil_append]

/-- What is known of each leaf of a tree. -/
private theorem of_mem_leavesOf {level page q : Nat} {lo : Bytes} {hi : Option Bytes} {keys : List Bytes} (h : TreeOk S s level page lo hi)
    (hm : (q, keys) ∈ leavesOf s level page) :
    keys = pageKeys (s.page q) ∧ (∃ lo' hi', LeafOk S s q lo' hi') ∧ (∀ x ∈ pagesOf S s 0 q, x ∈ pagesOf S s level page) ∧
      ∀ e ∈ entriesOf S s 0 q, e ∈ entriesOf S s level page := by
  induction level generalizing page lo hi with
  | zero => obtain ⟨⟩ := List.mem_singleton.1 hm; exact ⟨rfl, ⟨lo, hi, h⟩, fun _ h => h, fun _ h => h⟩
  | succ level ih =>
    obtain ⟨c, hc, hm⟩ := List.mem_flatMap.1 hm
    obtain ⟨as, bs, e⟩ := List.append_of_mem hc
    have hk : KidsOk S s level lo hi (cellsOf (s.page page)) := h.2
    rw [e] at hk
    have ⟨h₁, h₂, h₃, h₄⟩ := ih hk.bounds.2.2.2 hm
    exact ⟨h₁, h₂, fun x hx => List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨c, hc, h₃ x hx⟩), fun x hx => List.mem_flatMap.2 ⟨c, hc, h₄ x hx⟩⟩

/-! ## What is ahead of a loop -/

/-- A loop that goes up looks for the keys with `p`: those from `key` on, or behind it. They are in the leaf for `key`, and from the bound of this leaf on. -/
private theorem LeafAt.ahead_up {r : Range} {p : Bytes → Prop} [DecidablePred p] {level page q first last : Nat} {lo lo' key : Bytes} {hi : Option Bytes}
    {b beside : Option ByteArray} (hl : LeafAt S s level page lo hi q lo' (b.map ByteArray.list)) (hlo : lo' ≤ key) (hhi : Under (b.map ByteArray.list) key)
    (hstart : r.start.list ≤ key) (hp : ∀ k, p k → key ≤ k) (hp' : ∀ k, key < k → p k)
    (hfirst : Cut (fun k => ¬ p k) first (pageKeys (s.page q))) (hlast : Cut (Under (r.stop.map ByteArray.list)) last (pageKeys (s.page q)))
    (hb : ∀ x, beside = some x ↔ b = some x ∧ Under (r.stop.map ByteArray.list) x.list) :
    (treeKeys s level page).filter (fun k => r.Has k ∧ p k) = ((pageKeys (s.page q)).take last).drop first ++
      match (generalizing := false) beside with | none => [] | some x => (treeKeys s level page).filter fun k => r.Has k ∧ x.list ≤ k := by
  rw [hl.filter, ← hfirst.between hlast, List.filter_eq_nil_iff.2 fun k _ h => ?_, List.nil_append]
  · congr 1
    · exact List.filter_congr fun k _ => decide_eq_decide.2 ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨List.le_trans hstart (hp k h.1), h.2⟩, h.1⟩⟩
    · cases beside with
      | none =>
        refine List.filter_eq_nil_iff.2 fun k _ h => ?_
        have ⟨⟨⟨_, hs⟩, _⟩, hk⟩ := of_decide_eq_true h
        cases b with
        | none => exact hk nofun
        | some x => exact nomatch (hb x).2 ⟨rfl, under_of_le hs (by simpa [Under] using hk)⟩
      | some x =>
        obtain ⟨rfl, _⟩ := (hb x).1 rfl
        exact List.filter_congr fun k _ => decide_eq_decide.2
          ⟨fun h => ⟨h.1.1, by simpa [Under] using h.2⟩, fun h => ⟨⟨h.1, hp' k (Std.lt_of_lt_of_le (hhi _ rfl) h.2)⟩, fun h' => h.2 (h' _ rfl)⟩⟩
  · have ⟨⟨_, h⟩, h'⟩ := of_decide_eq_true h
    exact hlo (List.lt_of_le_of_lt (hp k h) h')

/-- The lowest key that a leaf can have if this is the bound below its keys. The first leaf has none. -/
private def lowOf (beside : Option ByteArray) : Bytes := (beside.map ByteArray.list).getD []

/-- A loop that goes down looks for the keys with `p`: those below some key, or all. They are in the leaf for the last one, and below the bound of this leaf. -/
private theorem LeafAt.ahead_down {r : Range} {p : Bytes → Prop} [DecidablePred p] {level page q first last : Nat} {lo : Bytes} {hi hi' : Option Bytes}
    {b beside : Option ByteArray} (hl : LeafAt S s level page lo hi q (lowOf b) hi') (hlo : ∀ x, b = some x → p x.list) (hhi : ∀ k, p k → Under hi' k)
    (hstop : ∀ k, p k → Under (r.stop.map ByteArray.list) k) (hp : ∀ a b, a ≤ b → p b → p a)
    (hfirst : Cut (fun k => ¬ r.start.list ≤ k) first (pageKeys (s.page q))) (hlast : Cut p last (pageKeys (s.page q)))
    (hb : ∀ x, beside = some x ↔ b = some x ∧ r.start.list < x.list) :
    (treeKeys s level page).filter (fun k => r.Has k ∧ p k) =
      (match (generalizing := false) beside with | none => [] | some x => (treeKeys s level page).filter fun k => r.Has k ∧ k < x.list) ++
        ((pageKeys (s.page q)).take last).drop first := by
  rw [hl.filter, ← hfirst.between hlast, List.filter_eq_nil_iff (p := fun k => (r.Has k ∧ p k) ∧ ¬ Under hi' k).2 fun k _ h => ?_, List.append_nil]
  · congr 1
    · cases beside with
      | none =>
        refine List.filter_eq_nil_iff.2 fun k _ h => ?_
        have ⟨⟨⟨hs, _⟩, _⟩, hk⟩ := of_decide_eq_true h
        cases b with
        | none => simp [lowOf] at hk
        | some x => exact nomatch (hb x).2 ⟨rfl, List.lt_of_le_of_lt hs hk⟩
      | some x =>
        obtain ⟨rfl, _⟩ := (hb x).1 rfl
        exact List.filter_congr fun k _ => decide_eq_decide.2
          ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hp _ _ (List.le_of_lt h.2) (hlo x rfl)⟩, h.2⟩⟩
    · exact List.filter_congr fun k _ => decide_eq_decide.2 ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hstop k h.2⟩, h.2⟩⟩
  · have ⟨⟨_, h⟩, h'⟩ := of_decide_eq_true h
    exact h' (hhi k h)

/-- If `k` is the next key for a loop, the next entry has this key, and the other keys that were ahead still are when the loop has come to `k`. -/
private theorem ahead_of_keys {r : Range} {last : Option Bytes} {es : List (Bytes × Bytes)} {all ks : List Bytes} {k : Bytes} (hs : Sorted es)
    (hall : all = es.map (·.1)) (h : all.filter (fun k => r.IsAhead last k) = if r.down then ks ++ [k] else k :: ks) :
    r.Has k ∧ (∀ v, (k, v) ∈ es → ∃ rest, r.ahead last es = (k, v) :: rest) ∧ all.filter (fun x => r.IsAhead (some k) x) = ks := by
  have hk : k ∈ all.filter fun k => r.IsAhead last k := by rw [h]; split <;> simp
  have hk := of_decide_eq_true (List.mem_filter.1 hk).2
  refine ⟨hk.1, fun v hv => ?_, ?_⟩
  · have hf : (es.filter fun e => r.IsAhead last e.1).map (·.1) = if r.down then ks ++ [k] else k :: ks := by rw [← h, hall, List.filter_map]; rfl
    have key (e : Bytes × Bytes) (he : e ∈ es.filter fun e => r.IsAhead last e.1) : e.1 = k → e = (k, v) :=
      List.Pairwise.forall_of_forall_of_flip (R := fun a b => a.1 = b.1 → a = b) (fun _ _ _ => rfl) (hs.imp fun h e => absurd (e ▸ h) (List.lt_irrefl _))
        (hs.imp fun h e => absurd (e ▸ h) (List.lt_irrefl _)) (List.mem_filter.1 he).1 hv
    simp only [ahead]
    cases hd : r.down <;> simp only [hd] at hf
    · obtain ⟨e, rest, he, hek, -⟩ := List.map_eq_cons_iff.1 hf
      exact ⟨rest, by rw [he, key e (by simp [he]) hek]; rfl⟩
    · obtain ⟨rest, _, he, -, h'⟩ := List.map_eq_append_iff.1 hf
      obtain ⟨e, rfl, hek⟩ := List.map_eq_singleton_iff.1 h'
      exact ⟨rest.reverse, by rw [he, key e (by simp [he]) hek]; simp⟩
  · have e : all.filter (fun x => r.IsAhead (some k) x) = (all.filter fun x => r.IsAhead last x).filter fun x => decide (if r.down then x < k else k < x) := by
      rw [List.filter_filter]
      refine List.filter_congr fun x _ => ?_
      rw [← Bool.decide_and]
      refine decide_eq_decide.2 ?_
      simp only [IsAhead] at hk ⊢
      cases hd : r.down <;> simp only [hd] at hk ⊢ <;> grind [List.lt_trans]
    have hs : (all.filter fun k => r.IsAhead last k).Pairwise (· < ·) := (hall ▸ List.pairwise_map.2 hs).filter _
    rw [e, h]
    rw [h] at hs
    cases hd : r.down <;> simp only [hd] at hs ⊢
    · simpa using (List.pairwise_cons.1 hs).1
    · simpa using (List.pairwise_append.1 hs).2.2

/-- The next cell of a loop has the first key that is ahead. Behind this cell, the loop has its place again. -/
private theorem Placed.next {r : Range} {last : Option Bytes} {c : Cursor} (hs : Sorted (entries S s r.root)) (h : r.Placed s last c) (hlt : c.first < c.last) :
    ∃ q keys k, (q, keys) ∈ leavesOf s (levelOf (s.page r.root)) r.root ∧ c.page = q.toUInt64 ∧
      keys[if r.down then c.last - 1 else c.first]? = some k ∧ r.Has k ∧
      (∀ v, (k, v) ∈ entries S s r.root → ∃ rest, r.ahead last (entries S s r.root) = (k, v) :: rest) ∧
      r.Placed s (some k) (if r.down then { c with last := c.last - 1 } else { c with first := c.first + 1 }) := by
  obtain ⟨before, behind, q, keys, el, hq, hl, h⟩ := h
  cases hd : r.down with
  | false =>
    rw [hd] at h
    have hi : c.first < keys.length := Nat.lt_of_lt_of_le hlt hl
    have here : (keys.take c.last).drop c.first = keys[c.first] :: (keys.take c.last).drop (c.first + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega), List.getElem_take]
    obtain ⟨hhas, hahead, h'⟩ := ahead_of_keys hs (treeKeys_eq S) (h.trans (by rw [here, hd, List.cons_append]; rfl))
    exact ⟨q, keys, _, by simp [el], hq, List.getElem?_eq_getElem hi, hhas, hahead,
      before, behind, q, keys, el, hq, hl, by rw [hd]; exact h'⟩
  | true =>
    rw [hd] at h
    have hi : c.last - 1 < keys.length := by omega
    have here : (keys.take c.last).drop c.first = (keys.take (c.last - 1)).drop c.first ++ [keys[c.last - 1]] := by
      rw [← List.drop_append_of_le_length (by simp; omega), ← List.take_succ_eq_append_getElem hi, Nat.sub_add_cancel (by omega)]
    obtain ⟨hhas, hahead, h'⟩ := ahead_of_keys hs (treeKeys_eq S) (h.trans (by rw [here, hd, ← List.append_assoc]; rfl))
    exact ⟨q, keys, _, by simp [el], hq, List.getElem?_eq_getElem hi, hhas, hahead,
      before, behind, q, keys, el, hq, Nat.le_of_lt hi, by rw [hd]; exact h'⟩

/-- A loop is at its end if no cells come next, and nothing is beside them. -/
private theorem Placed.ahead_eq_nil {r : Range} {last : Option Bytes} {c : Cursor} (h : r.Placed s last c) (hle : c.last ≤ c.first) (hb : c.beside = none) :
    r.ahead last (entries S s r.root) = [] := by
  obtain ⟨_, _, _, _, _, _, _, h⟩ := h
  have h : (entries S s r.root).filter (fun e => r.IsAhead last e.1) = [] := by
    simp only [none_between hle, hb, treeKeys_eq S, List.filter_map, List.append_nil, ite_self] at h
    exact List.map_eq_nil_iff.1 h
  simp only [ahead, h, List.reverse_nil, ite_self]

/-! ## The way down to a leaf

From here on it is about programs. They only read the memory, so a theorem about one of them says what is enough for any `Q` to hold of its result. -/

private theorem map_eq {α β : Type} {x : Model S α} {f : α → β} {a : α} (h : x s = some (a, s')) : (f <$> x) s = some (f a, s') := by
  show (x s).bind _ = _
  rw [h]; rfl

private theorem childAt_middle {p : Page} {page level : Nat} {as bs : List Cell} {c : Cell} (hp : At s p page) (hv : InnerOk S (s.page page) level)
    (hcs : cellsOf (s.page page) = as ++ c :: bs) : childAt (m := Model S) p as.length s = some (c.child, s) := by
  have hc : (cellsOf (s.page page))[as.length]'(by simp [hcs]) = c := by simp [hcs]
  rw [childAt_eq hp hv.node _ (hc ▸ (hv.value c (by simp [hcs])).1), hc]

private theorem keyAt_middle {p : Page} {page : Nat} {as bs : List Cell} {c : Cell} (hp : At s p page) (hv : NodeOk S (s.page page))
    (hcs : cellsOf (s.page page) = as ++ c :: bs) : keyAt (m := Model S) p as.length s = some (c.key.array, s) := by
  rw [keyAt_eq hp hv (by simp [hcs])]; simp [hcs]

/-- The last of some cells has the same property as the others, unless it is the first cell of the page, whose key does not matter. -/
private theorem exists_last {p : Bytes → Prop} {cs as bs : List Cell} (h : cs = as ++ bs) (hle : 1 ≤ as.length) (has : ∀ c ∈ as.drop 1, p c.key) :
    ∃ as' c, cs = as' ++ c :: bs ∧ as.length = as'.length + 1 ∧ (as' ≠ [] → p c.key) := by
  obtain ⟨as', c, rfl⟩ : ∃ as' c, as = as' ++ [c] := ⟨_, _, (List.dropLast_concat_getLast (List.ne_nil_of_length_pos hle)).symm⟩
  exact ⟨as', c, by simpa using h, by simp, fun hne => has c (by simp [List.drop_append_of_le_length (List.length_pos_iff.2 hne)])⟩

/-- What `cellsBelow` answers: how many cells there are before the first one whose key is not below this one. -/
private theorem below_of_splits {cs as bs : List Cell} {first : Nat} {key : Bytes} {place : Place} (h : Splits cs first key place as bs)
    (hs : SortedFrom cs first) : ∃ as bs, cs = as ++ bs ∧ (if place.isFound then place.index - 1 else place.index) = as.length ∧
      first ≤ as.length ∧ (∀ c ∈ as.drop first, c.key < key) ∧ ∀ c ∈ bs, ¬ c.key < key := by
  cases hf : place.isFound with
  | false => exact ⟨as, bs, h.eq, h.index, h.first_le, h.notFound hf, fun c hc => List.lt_asymm (h.lt c hc)⟩
  | true =>
    obtain ⟨as, c, rfl, h₁, h₂⟩ := h.found hf
    refine ⟨as, c :: bs, by simp [h.eq], by simp [h.index], h₁, fun d hd => ?_,
      List.forall_mem_cons.2 ⟨h₂ ▸ List.lt_irrefl _, fun d hd => List.lt_asymm (h.lt d hd)⟩⟩
    rw [SortedFrom, h.eq, List.append_assoc, List.drop_append_of_le_length h₁, List.pairwise_append] at hs
    exact h₂ ▸ hs.2.2 d hd c (by simp)

private theorem cellsBelow_ok {Q : Nat → Mem → Prop} {p : Page} {n first : Nat} {key : ByteArray} (hp : At s p n) (hv : NodeOk S (s.page n))
    (h : first ≤ countOf (s.page n)) (hs : SortedFrom (cellsOf (s.page n)) first)
    (hQ : ∀ as bs, cellsOf (s.page n) = as ++ bs → first ≤ as.length → (∀ c ∈ as.drop first, c.key < key.list) → (∀ c ∈ bs, ¬ c.key < key.list) →
      Q as.length s) : Post (cellsBelow (m := Model S) p key first) s Q := by
  obtain ⟨place, as, bs, e, hsp⟩ := searchFrom_ok (key := key) hp hv h hs
  obtain ⟨as, bs, hcs, hi, h₁, h₂, h₃⟩ := below_of_splits hsp hs
  have := hv.layout.fits
  exact .step (short_eq hp (by omega)) (.step e (.pure (hi ▸ hQ as bs hcs h₁ h₂ h₃)))

/-- The keys of a leaf that are below this one are counted. -/
private theorem cellsBelow_leaf_ok {Q : Nat → Mem → Prop} {p : Page} {q : Nat} {key : ByteArray} {lo : Bytes} {hi : Option Bytes} (hp : At s p q)
    (hl : LeafOk S s q lo hi) (hQ : ∀ i, Cut (· < key.list) i (pageKeys (s.page q)) → Q i s) : Post (cellsBelow (m := Model S) p key 0) s Q :=
  cellsBelow_ok hp hl.node (Nat.zero_le _) hl.sorted fun _ _ hcs _ has hbs => hQ _ (.of_cells hcs has hbs)

end

omit [PageSize S] in
/-- The leaf for a key is found, and the bound above its keys, if there are leaves behind it. -/
private theorem leafUp_ok {Q : Page × Option ByteArray → Mem → Prop} {key : ByteArray} {level page : Nat} {lo : Bytes} {beside : Option ByteArray}
    (hs : s.size ≤ 2 ^ 32) (h : TreeOk S s level page lo (beside.map ByteArray.list)) (hp : ∀ q ∈ pagesOf S s level page, q < s.size)
    (hlo : lo ≤ key.list) (hhi : Under (beside.map ByteArray.list) key.list)
    (hQ : ∀ q lo' beside', LeafAt S s level page lo (beside.map ByteArray.list) q lo' (beside'.map ByteArray.list) → lo' ≤ key.list →
      Under (beside'.map ByteArray.list) key.list → Q (q.toUInt64, beside') s) :
    Post (leafUp (m := Model S) key level page beside) s Q := by
  induction level generalizing page lo beside with
  | zero =>
    obtain ⟨p, e, _, rfl⟩ := locate_ok (S := S) (hp page mem_pagesOf) hs
    exact .step e (.pure (hQ page lo beside (.self h (under_of_le hhi hlo)) hlo hhi))
  | succ level ih =>
    obtain ⟨hv, hk⟩ : InnerOk S (s.page page) (level + 1) ∧ KidsOk S s level lo (beside.map ByteArray.list) (cellsOf (s.page page)) := h
    obtain ⟨p, e, hp', -⟩ := locate_ok (S := S) (hp page mem_pagesOf) hs
    have := hv.node.layout.fits
    refine .step e (.step (short_eq hp' (by omega)) ?_)
    obtain ⟨place, as, bs, e, hsp⟩ := searchFrom_ok (key := key) hp' hv.node (length_cellsOf _ ▸ List.length_pos_iff.2 hv.nonempty) hk.sorted.1
    refine .step e ?_
    obtain ⟨as, c, hcs, hi, hc⟩ := exists_last (p := (· ≤ key.list)) hsp.eq hsp.first_le hsp.le
    have hlen : countOf (s.page page) = as.length + 1 + bs.length := by rw [← length_cellsOf, hcs]; simp; omega
    rw [hcs] at hk
    simp only [hsp.index, hi, Nat.add_sub_cancel]
    have goBelow (b : Option ByteArray) (hb : b.map ByteArray.list = hiAt (beside.map ByteArray.list) bs) :
        Post (do let below ← childAt (m := Model S) p as.length; leafUp key level below b) s Q := by
      refine .step (childAt_middle hp' hv hcs) (ih (lo := loAt lo as c) (hb ▸ hk.bounds.2.2.2) (fun q hq => hp q (by simp [pagesOf, hcs, hq])) ?_ ?_
        fun q lo' b' hl => hQ q lo' b' (.up (hb ▸ hl) hk hcs))
      · unfold loAt; split
        · exact hlo
        · exact hc ‹_›
      · rw [hb]
        cases bs with
        | nil => exact hhi
        | cons d bs => rintro _ ⟨⟩; exact hsp.lt d (by simp)
    cases bs with
    | nil => rw [ite_eq_right (by simp [hlen])]; exact .step rfl (goBelow _ rfl)
    | cons d bs =>
      rw [ite_eq_left (by simp [hlen])]
      have := keyAt_middle (as := as ++ [c]) (c := d) (bs := bs) hp' hv.node (by simpa using hcs)
      exact .step (map_eq (by simpa using this)) (goBelow _ (by simp [hiAt]))

omit [PageSize S] in
/-- The leaf for the last key before this one is found, or the last leaf, and the bound below its keys, if there are leaves before it. -/
private theorem leafDown_ok {Q : Page × Option ByteArray → Mem → Prop} {key : Option ByteArray} {level page : Nat} {hi : Option Bytes}
    {beside : Option ByteArray} (hs : s.size ≤ 2 ^ 32) (h : TreeOk S s level page (lowOf beside) hi) (hlt : Under hi (lowOf beside))
    (hp : ∀ q ∈ pagesOf S s level page, q < s.size)
    (hlo : ∀ b, beside = some b → Under (key.map ByteArray.list) b.list) (hhi : ∀ k, Under (key.map ByteArray.list) k → Under hi k)
    (hQ : ∀ q hi' beside', LeafAt S s level page (lowOf beside) hi q (lowOf beside') hi' → (∀ b, beside' = some b → Under (key.map ByteArray.list) b.list) →
      (∀ k, Under (key.map ByteArray.list) k → Under hi' k) → Q (q.toUInt64, beside') s) :
    Post (leafDown (m := Model S) key level page beside) s Q := by
  induction level generalizing page hi beside with
  | zero =>
    obtain ⟨p, e, _, rfl⟩ := locate_ok (S := S) (hp page mem_pagesOf) hs
    exact .step e (.pure (hQ page hi beside (.self h hlt) hlo hhi))
  | succ level ih =>
    obtain ⟨hv, hk⟩ : InnerOk S (s.page page) (level + 1) ∧ KidsOk S s level (lowOf beside) hi (cellsOf (s.page page)) := h
    obtain ⟨p, e, hp', -⟩ := locate_ok (S := S) (hp page mem_pagesOf) hs
    have hne : 1 ≤ countOf (s.page page) := length_cellsOf _ ▸ List.length_pos_iff.2 hv.nonempty
    have := hv.node.layout.fits
    refine .step e ?_
    extract_lets rest
    have goOn (as bs : List Cell) (hcs : cellsOf (s.page page) = as ++ bs) (hle : 1 ≤ as.length) (has : ∀ c ∈ as.drop 1, Under (key.map ByteArray.list) c.key)
        (hbs : ∀ c ∈ bs, ¬ Under (key.map ByteArray.list) c.key) : Post (rest as.length) s Q := by
      obtain ⟨as, c, hcs, hi, hc⟩ := exists_last hcs hle has
      rw [hcs] at hk
      simp only [rest, hi, Nat.add_sub_cancel]
      have goBelow (b : Option ByteArray) (hb : lowOf b = loAt (lowOf beside) as c) (hb' : ∀ x, b = some x → Under (key.map ByteArray.list) x.list) :
          Post (do let below ← childAt (m := Model S) p as.length; leafDown key level below b) s Q := by
        have ⟨_, h₁, _, h₂⟩ := hk.bounds
        refine .step (childAt_middle hp' hv hcs) (ih (hb ▸ h₂) (hb ▸ h₁) (fun q hq => hp q (by simp [pagesOf, hcs, hq])) hb' (fun k h => ?_)
          fun q hi' b' hl => hQ q hi' b' (.up (hb ▸ hl) hk hcs))
        cases bs with
        | nil => exact hhi k h
        | cons d bs => rintro _ ⟨⟩; exact List.not_le.1 fun h' => hbs d (by simp) (under_of_le h h')
      split
      · next ha =>
        have ha : as ≠ [] := List.length_pos_iff.1 (by omega)
        exact .step (map_eq (keyAt_middle hp' hv.node hcs)) (goBelow _ (by simp [lowOf, loAt, ha]) (by rintro _ ⟨⟩; simpa using hc ha))
      · next ha => exact .step rfl (goBelow _ (by simp [loAt, List.length_eq_zero_iff.1 (show as.length = 0 by omega)]) hlo)
    cases key with
    | none => exact .step (short_eq hp' (by omega)) (by simpa using goOn (cellsOf (s.page page)) [] (by simp) (by simpa) nofun nofun)
    | some key =>
      refine .bind (cellsBelow_ok hp' hv.node hne hk.sorted.1 fun as bs hcs h₁ has hbs => goOn as bs hcs h₁ ?_ fun c hc h => hbs c hc (h _ rfl))
      rintro c hc _ ⟨⟩; exact has c hc

/-! ## A loop looks for its place -/

omit [PageSize S] in
/-- What is known of a tree of the store. It has fewer separators than the store has pages, so a loop has enough rounds. -/
private theorem tree_ok (h : StoreOk S s roots) {root : Nat} (hr : root ∈ roots) :
    TreeOk S s (levelOf (s.page root)) root [] none ∧ (∀ q ∈ treePages S s root, q < s.size) ∧
      ∀ p : Bytes → Bool, ((separators s (levelOf (s.page root)) root).filter p).length < s.size := by
  refine ⟨(h.root _ hr).tree, fun q hq => (h.accounts.lt (List.mem_flatMap.2 ⟨root, hr, hq⟩)).2, fun p => ?_⟩
  have := h.accounts.length_le
  have : (treePages S s root).length ≤ (roots.flatMap (treePages S s)).length := by
    rw [List.flatMap_def]; exact (List.sublist_flatten_of_mem (List.mem_map_of_mem hr)).length_le
  have := List.length_filter_le p (separators s (levelOf (s.page root)) root)
  have : _ < (treePages S s root).length := length_separators (S := S) (s := s)
  omega

/-- A loop that goes on from a separator has one less ahead of it, so it needs one round less. -/
private theorem rounds_lt {p q : Bytes → Prop} [DecidablePred p] [DecidablePred q] {ks : List Bytes} {k : Bytes} {rounds : Nat}
    (h : (ks.filter fun k => p k).length < rounds + 1) (hk : k ∈ ks) (hp : p k) (hq : ¬ q k) (hqp : ∀ k, q k → p k) :
    (ks.filter fun k => q k).length < rounds := by
  have e : ks.filter (fun k => q k) = (ks.filter fun k => p k).filter fun k => q k := by
    rw [List.filter_filter]
    exact List.filter_congr fun k _ => by simpa using fun h => hqp k h
  have := (List.length_filter_lt_length_iff_exists (l := ks.filter fun k => p k) (p := fun k => q k)).2 ⟨k, by simp [hk, hp], by simpa using hq⟩
  rw [e]
  omega

/-- A loop has found its place: the next entries that it comes to are in this leaf, or there are none. -/
private structure Found (r : Range) (s : Mem) (last : Option Bytes) (c c' : Cursor) : Prop where
  placed : r.Placed s last c'
  here : c'.first < c'.last ∨ c'.beside = none
  moves : c'.moves = s.moves r.root
  beside : ∀ b, c'.beside = some b → r.Has b.list
  key : c'.key = c.key
  hasBegun : c'.hasBegun = c.hasBegun

omit [PageSize S] in
/-- A loop has found its place, or it goes on from the key beside the cells. -/
private theorem here_or_beside {Q : Cursor → Mem → Prop} {r : Range} {last : Option Bytes} {c c' : Cursor} {goOn : ByteArray → Model S Cursor}
    (hf : c'.first < c'.last ∨ c'.beside = none → r.Found s last c c') (hQ : ∀ c', r.Found s last c c' → Q c' s)
    (h : ∀ x, c'.last ≤ c'.first → c'.beside = some x → Post (goOn x) s Q) :
    Post (if c'.first < c'.last then pure c' else match c'.beside with | none => pure c' | some x => goOn x) s Q := by
  split
  · next h' => exact .pure (hQ _ (hf (.inl h')))
  · next h' =>
    split
    · next hb => exact .pure (hQ _ (hf (.inr hb)))
    · next x hb => exact h x (Nat.not_lt.1 h') hb

/-- If a loop that goes up comes to the keys from `key` on, or behind it, its place is found from there. -/
private theorem seekUp_ok {Q : Cursor → Mem → Prop} {r : Range} {last : Option Bytes} (h : StoreOk S s roots) (hr : r.root ∈ roots) (hd : r.down = false)
    {rounds : Nat} {c : Cursor} {key : ByteArray} {behind : Bool} (hstart : r.start.list ≤ key.list)
    (hrounds : ((separators s (levelOf (s.page r.root)) r.root).filter fun k => key.list < k).length < rounds)
    (hlast : (treeKeys s (levelOf (s.page r.root)) r.root).filter (fun k => r.IsAhead last k) =
      (treeKeys s (levelOf (s.page r.root)) r.root).filter fun k => r.Has k ∧ if behind then key.list < k else key.list ≤ k)
    (hQ : ∀ c', r.Found s last c c' → Q c' s) : Post (r.seekUp (m := Model S) c rounds key behind) s Q := by
  induction rounds generalizing c key behind with
  | zero => omega
  | succ rounds ih =>
    have ⟨ht, hp, _⟩ := tree_ok h hr
    have hs := h.accounts.size_le
    have := PageSize.ge (S := S)
    obtain ⟨p, e, hp', -⟩ := locate_ok (S := S) (hp r.root mem_pagesOf) hs
    refine .step e (.step (short_eq hp' (by omega)) (.bind ?_))
    refine leafUp_ok (beside := none) hs ht hp (List.nil_le _) nofun fun q lo b hl hlo hhi => ?_
    obtain ⟨_, e, hp', rfl⟩ := locate_ok (S := S) (hp q hl.mem) hs
    refine .step (short_eq hp' (by omega)) ?_
    obtain ⟨place, as, bs, e, hsp⟩ := searchFrom_ok (first := 0) (key := key) hp' hl.leaf.node (Nat.zero_le _) hl.leaf.sorted
    refine .step e ?_
    extract_lets first beside rest
    have hfirst : Cut (fun k => ¬ if behind then key.list < k else key.list ≤ k) first (pageKeys (s.page q)) := by
      cases behind with
      | false =>
        obtain ⟨as, bs, hcs, hi, -, h₁, h₂⟩ := below_of_splits hsp hl.leaf.sorted
        rw [show first = as.length by simpa [first] using hi]
        exact .of_cells hcs (fun c hc => List.not_le.2 (h₁ c hc)) fun c hc => Classical.not_not.2 (List.not_lt.1 (h₂ c hc))
      | true =>
        rw [show first = as.length by simpa [first] using hsp.index]
        exact .of_cells hsp.eq (fun c hc => List.not_lt.2 (hsp.le c hc)) fun c hc => Classical.not_not.2 (hsp.lt c hc)
    have hbeside (x : ByteArray) : beside = some x ↔ b = some x ∧ Under (r.stop.map ByteArray.list) x.list := by
      simp only [beside, Option.filter_eq_some_iff]
      cases r.stop <;> simp [Under, compare_list, compare_bytes_lt]
    clear_value first beside
    have hin (x : ByteArray) (h : beside = some x) : key.list < x.list ∧ r.Has x.list :=
      have ⟨hx, hx'⟩ := (hbeside x).1 h
      have hlt := hhi _ (by rw [hx]; rfl)
      ⟨hlt, List.le_trans hstart (List.le_of_lt hlt), hx'⟩
    have withLast (n : Nat) (hn : Cut (Under (r.stop.map ByteArray.list)) n (pageKeys (s.page q))) : Post (rest n) s Q := by
      have hf := hlast.trans (hl.ahead_up hlo hhi hstart (by intro k hk; cases behind <;> grind) (by intro k hk; cases behind <;> grind) hfirst hn hbeside)
      obtain ⟨before, behind', el, _⟩ := hl.leaves
      refine .step rfl ?_
      extract_lets c'
      refine here_or_beside (c := c) (c' := c') (fun hh => ⟨⟨before, behind', q, _, el, rfl, hn.le, ?_⟩, hh, rfl, fun x hx => (hin x hx).2, rfl, rfl⟩) hQ
        fun x hle hx => ?_
      · rw [hd]; exact hf
      · obtain rfl : beside = some x := hx
        have ⟨hlt, hhas⟩ := hin x rfl
        refine ih (behind := false) hhas.1 (rounds_lt hrounds ?_ hlt (List.lt_irrefl _) fun k => List.lt_trans hlt) ?_ fun c' hf => hQ c' { hf with }
        · rcases hl.high with h | ⟨y, hy, h⟩ <;> rw [((hbeside x).1 rfl).1] at h
          · exact nomatch h
          · exact Option.some.inj h ▸ hy
        · rwa [none_between hle, List.nil_append] at hf
    cases beside with
    | some x =>
      have ⟨hx, hx'⟩ := (hbeside x).1 rfl
      exact .step rfl (withLast _ (.whole fun c hc => under_of_le hx' (List.le_of_lt (hl.leaf.hi c hc _ (by rw [hx]; rfl)))))
    | none =>
      cases hstop : r.stop with
      | none => exact .step rfl (withLast _ (.whole fun _ _ => by simp [hstop, Under]))
      | some stop => exact .bind (cellsBelow_leaf_ok hp' hl.leaf fun i hi => withLast i (hi.congr fun k => by simp [hstop, Under]))

/-- If a loop that goes down comes to the keys below this one, or to all, its place is found from there. -/
private theorem seekDown_ok {Q : Cursor → Mem → Prop} {r : Range} {last : Option Bytes} (h : StoreOk S s roots) (hr : r.root ∈ roots) (hd : r.down = true)
    {rounds : Nat} {c : Cursor} {key : Option ByteArray} (hstop : ∀ k, Under (key.map ByteArray.list) k → Under (r.stop.map ByteArray.list) k)
    (hrounds : ((separators s (levelOf (s.page r.root)) r.root).filter fun k => Under (key.map ByteArray.list) k).length < rounds)
    (hlast : (treeKeys s (levelOf (s.page r.root)) r.root).filter (fun k => r.IsAhead last k) =
      (treeKeys s (levelOf (s.page r.root)) r.root).filter fun k => r.Has k ∧ Under (key.map ByteArray.list) k)
    (hQ : ∀ c', r.Found s last c c' → Q c' s) : Post (r.seekDown (m := Model S) c rounds key) s Q := by
  induction rounds generalizing c key with
  | zero => omega
  | succ rounds ih =>
    have ⟨ht, hp, _⟩ := tree_ok h hr
    have hs := h.accounts.size_le
    have := PageSize.ge (S := S)
    obtain ⟨p, e, hp', -⟩ := locate_ok (S := S) (hp r.root mem_pagesOf) hs
    refine .step e (.step (short_eq hp' (by omega)) (.bind ?_))
    refine leafDown_ok (beside := none) hs ht nofun hp nofun (fun _ _ => nofun) fun q hi b hl hlo hhi => ?_
    obtain ⟨_, e, hp', rfl⟩ := locate_ok (S := S) (hp q hl.mem) hs
    dsimp -zeta only
    extract_lets beside rest
    have hbeside (x : ByteArray) : beside = some x ↔ b = some x ∧ r.start.list < x.list := by
      simp [beside, Option.filter_eq_some_iff, compare_list, compare_bytes_lt]
    clear_value beside
    have hin (x : ByteArray) (h : beside = some x) : Under (key.map ByteArray.list) x.list ∧ r.start.list < x.list ∧ r.Has x.list :=
      have ⟨hx, hx'⟩ := (hbeside x).1 h
      ⟨hlo x hx, hx', List.le_of_lt hx', hstop _ (hlo x hx)⟩
    have withLast (n : Nat) (hn : Cut (Under (key.map ByteArray.list)) n (pageKeys (s.page q))) : Post (rest n) s Q := by
      unfold rest
      extract_lets rest'
      have withFirst (first : Nat) (hfirst : Cut (fun k => ¬ r.start.list ≤ k) first (pageKeys (s.page q))) : Post (rest' first) s Q := by
        have hf := hlast.trans (hl.ahead_down hlo hhi hstop (fun _ _ h h' => under_of_le h' h) hfirst hn hbeside)
        obtain ⟨before, behind, el, _⟩ := hl.leaves
        refine .step rfl ?_
        extract_lets c'
        refine here_or_beside (c := c) (c' := c') (fun hh => ⟨⟨before, behind, q, _, el, rfl, hn.le, ?_⟩, hh, rfl, fun x hx => (hin x hx).2.2, rfl, rfl⟩) hQ
          fun x hle hx => ?_
        · rw [hd]; exact hf
        · obtain rfl : beside = some x := hx
          have ⟨hlt, hx', hhas⟩ := hin x rfl
          refine ih (key := some x) ?_ (rounds_lt hrounds ?_ hlt (by simp [Under]) ?_) ?_ fun c' hf => hQ c' { hf with }
          · exact fun k hk => under_of_le hhas.2 (List.le_of_lt (hk _ rfl))
          · rcases hl.low with h | h <;> rw [((hbeside x).1 rfl).1] at h
            · simp [show x.list = [] from h] at hx'
            · exact h
          · exact fun k hk => under_of_le hlt (List.le_of_lt (hk _ rfl))
          · rw [none_between hle, List.append_nil] at hf
            exact hf.trans (List.filter_congr fun k _ => by simp [Under])
      cases beside with
      | none => exact .bind (cellsBelow_leaf_ok hp' hl.leaf fun i hi => withFirst i (hi.congr fun k => by simp))
      | some x =>
        refine .step rfl (withFirst 0 ⟨Nat.zero_le _, nofun, fun k hk => Classical.not_not.2 ?_⟩)
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
        obtain ⟨rfl, hx⟩ := (hbeside x).1 rfl
        exact List.le_trans (List.le_of_lt hx) (hl.leaf.lo c hc)
    cases key with
    | none => exact .step (short_eq hp' (by omega)) (withLast _ (.whole fun _ _ => nofun))
    | some key => exact .bind (cellsBelow_leaf_ok hp' hl.leaf fun i hi => withLast i (hi.congr fun k => by simp [Under]))

/-- A loop that has not come to an entry yet looks for its place from one end of the range. -/
private theorem seekFirst_ok {Q : Cursor → Mem → Prop} {r : Range} {c : Cursor} (h : StoreOk S s roots) (hr : r.root ∈ roots)
    (hQ : ∀ c', r.Found s none c c' → Q c' s) :
    Post (if r.down then r.seekDown (m := Model S) c s.size r.stop else r.seekUp c s.size r.start false) s Q := by
  have hrounds := (tree_ok h hr).2.2
  cases hd : r.down with
  | true => exact seekDown_ok h hr hd (fun _ h => h) (hrounds _) (List.filter_congr fun k _ => by simp +contextual [IsAhead, Has]) hQ
  | false => exact seekUp_ok h hr hd (List.le_refl _) (hrounds _) (List.filter_congr fun k _ => by simp +contextual [IsAhead, Has]) hQ

/-- The place that a loop remembers is right, or it looks for the one that is right now. -/
private theorem find_ok {Q : Cursor → Mem → Prop} {r : Range} {last : Option Bytes} {c : Cursor} (h : StoreOk S s roots) (hr : r.root ∈ roots)
    (hc : r.CursorOk s last c) (hQ : ∀ c', r.Found s last c c' → Q c' s) : Post (r.find (m := Model S) c) s Q := by
  have hrounds := (tree_ok h hr).2.2
  refine .step rfl (.step rfl ?_)
  by_cases hm : c.moves = s.moves r.root
  · rw [ite_eq_left hm]
    have placed := hc.placed hm
    refine here_or_beside (fun hh => ⟨placed, hh, hm, hc.beside_has, rfl, rfl⟩) hQ fun x hle hx => ?_
    have hhas := hc.beside_has x hx
    obtain ⟨_, _, _, _, -, -, -, placed⟩ := placed
    simp only [hx, none_between hle] at placed
    cases hd : r.down with
    | true =>
      rw [hd] at placed
      refine seekDown_ok (key := some x) h hr hd (fun k hk => under_of_le hhas.2 (List.le_of_lt (hk _ rfl))) (hrounds _) ?_ hQ
      exact (placed.trans (List.append_nil _)).trans (List.filter_congr fun k _ => by simp [Under])
    | false =>
      rw [hd] at placed
      exact seekUp_ok h hr hd hhas.1 (hrounds _) placed hQ
  · rw [ite_eq_right hm, hc.begun]
    cases last with
    | none => exact seekFirst_ok h hr hQ
    | some k =>
      have hhas := hc.last_has k rfl
      obtain rfl := hc.key k rfl
      cases hd : r.down with
      | true =>
        refine seekDown_ok (key := some c.key) h hr hd (fun k hk => under_of_le hhas.2 (List.le_of_lt (hk _ rfl))) (hrounds _) ?_ hQ
        exact List.filter_congr fun k _ => by simp [IsAhead, hd, Under]
      | false => exact seekUp_ok h hr hd hhas.1 (hrounds _) (List.filter_congr fun k _ => by simp [IsAhead, hd]) hQ

/-! ## A loop begins, and goes to the next entry -/

/-- An entry of a leaf is read. -/
private theorem readEntry_ok {Q : Cursor → Mem → Prop} {f : ByteArray → ByteArray → Model S Cursor} {p : Page} {q i : Nat} {lo : Bytes} {hi : Option Bytes}
    {e : Cell} {limit : Option Nat} (hp : At s p q) (hs : s.size ≤ 2 ^ 32) (hl : LeafOk S s q lo hi) (he : (cellsOf (s.page q))[i]? = some e)
    (hpages : ∀ x ∈ e.pages S s, x < s.size)
    (hQ : ∀ key value, key.list = e.key → value.list = firstOf limit (e.content S s) → Post (f key value) s Q) :
    Post (do
      let cell ← slot p i
      let size ← Memory.short p cell
      let key ← Memory.read p (cell + 4) size
      let value ← if limit = some 0 then pure .empty else valueAt p cell limit
      f key value) s Q := by
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 he
  have ⟨_, hsize⟩ := hl.node.layout.inside i h
  have hcell := hl.node.layout.isAt i h
  rw [← hcell, size_cellAt] at hsize
  refine .step (slot_eq hp hl.node h) (.step (short_eq hp (by omega)) (.step (read_eq hp (by omega)) ?_))
  have hkey : ((s.page q).extract (slotOf (s.page q) i + 4) ((s.page q).short (slotOf (s.page q) i))).array.list = (cellsOf (s.page q))[i].key := by
    rw [← hcell, list_array]; rfl
  split
  · next hlimit => exact .step rfl (hQ _ _ hkey (by simp [hlimit, firstOf]))
  · refine .seq (valueAt_ok limit hp hs hl.node h (hl.entry _ (List.getElem_mem h)).outside hpages) ?_
    rintro value _ ⟨rfl, hv⟩
    exact hQ _ _ hkey hv

end Range

theorem begin_ok {r : Range} (h : StoreOk S s roots) (hr : r.root ∈ roots) :
    Post (r.begin (m := Model S)) s fun c s' => s' = s ∧ r.CursorOk s none c :=
  .step rfl (Range.seekFirst_ok h hr fun _ hf => ⟨rfl, hf.hasBegun, nofun, Nat.le_of_eq hf.moves, fun _ => hf.placed, nofun, hf.beside⟩)

/-- A step of a loop does not change the memory. It gives the first entry that is ahead, and `none` if there is none. -/
theorem next_ok {r : Range} {last : Option Bytes} {c : Cursor} (h : StoreOk S s roots) (hr : r.root ∈ roots) (hc : r.CursorOk s last c) :
    Post (r.next (m := Model S) c) s fun c' s' => s' = s ∧
      match r.ahead last (entries S s r.root) with
      | [] => c'.isEntry = false ∧ r.CursorOk s last c'
      | (key, value) :: _ => c'.isEntry = true ∧ c'.key.list = key ∧ c'.value.list = firstOf r.valueLimit value ∧ r.CursorOk s (some key) c' := by
  refine .bind (Range.find_ok h hr hc fun c' hf => ?_)
  have ⟨ht, hp, _⟩ := Range.tree_ok h hr
  have hs := h.accounts.size_le
  by_cases hlt : c'.first < c'.last
  · rw [ite_eq_left hlt]
    obtain ⟨q, keys, k, hm, hq, hk, hhas, hahead, hplaced⟩ := hf.placed.next (h.sorted hr) hlt
    obtain ⟨rfl, ⟨lo, hi, hl⟩, hpages, hentries⟩ := Range.of_mem_leavesOf ht hm
    obtain ⟨p, -, hp', rfl⟩ := locate_ok (S := S) (hp q (hpages q mem_pagesOf)) hs
    rw [List.getElem?_map] at hk
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hk
    have he' := List.mem_of_getElem? he
    obtain ⟨rest, hrest⟩ := hahead _ (hentries _ (List.mem_map_of_mem he'))
    rw [hrest]
    refine Range.readEntry_ok (hq ▸ hp') hs hl he (fun x hx => hp x (hpages x (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨e, he', hx⟩))))
      fun key value hkey hvalue => ?_
    cases hd : r.down <;> rw [hd] at hplaced <;>
      exact .pure ⟨rfl, rfl, hkey, hvalue, rfl, by rintro _ ⟨⟩; exact hkey, Nat.le_of_eq hf.moves, fun _ => hplaced, by rintro _ ⟨⟩; exact hhas, hf.beside⟩
  · rw [ite_eq_right hlt, hf.placed.ahead_eq_nil (Nat.not_lt.1 hlt) (hf.here.resolve_left hlt)]
    exact .pure ⟨rfl, rfl, hf.hasBegun.trans hc.begun, fun k hk => (congrArg _ hf.key).trans (hc.key k hk), Nat.le_of_eq hf.moves, fun _ => hf.placed,
      hc.last_has, hf.beside⟩

/-- Any operation on the store may come between two steps. -/
theorem Range.CursorOk.change {r : Range} {last : Option Bytes} {c : Cursor} (h : Stays s s' r.root) (hc : r.CursorOk s last c) : r.CursorOk s' last c := by
  refine ⟨hc.begun, hc.key, Nat.le_trans hc.moves h.moves, fun hm => ?_, hc.last_has, hc.beside_has⟩
  have := hc.moves
  have := h.moves
  have placed := hc.placed (by omega)
  have ⟨_, hl⟩ := h.places (by omega)
  unfold Range.Placed at placed ⊢
  rwa [hl]

end IC.StableTree

import IC.CertifiedMap
import Std.Data.TreeMap.Lemmas

/-!
The laws of certified maps: what `m[k]?` and `toList` give after each operation. A map is determined by its entries.
-/

namespace IC.CertifiedMap
open Trie (difference_eq)

variable {κ α : Type} [ToLabel κ] [ToHashTree α] {m m' : CertifiedMap κ α} {k k' : κ} {a : α}

/-! ## The entries -/

theorem toList_some {t : Trie κ α} {d : Digest} {n : Nat} {h} : (⟨some t, d, n, h⟩ : CertifiedMap κ α).toList = t.toList := by
  simp [toList, Trie.before_eq]

theorem foldl_eq {β : Type} (f : β → κ → α → β) (init : β) (m : CertifiedMap κ α) :
    m.foldl f init = m.toList.foldl (fun b e => f b e.1 e.2) init := by
  obtain ⟨_ | t, d, n, h⟩ := m
  · rfl
  · rw [toList_some]; exact t.foldl_eq f init

theorem size_eq (m : CertifiedMap κ α) : m.size = m.toList.length := by
  obtain ⟨_ | t, d, n, h⟩ := m
  · exact h.2
  · rw [toList_some]; exact h.2.2

/-- The entries are in the order of their labels, and no two have the same label. -/
theorem toList_ascending (m : CertifiedMap κ α) : m.toList.Pairwise fun e e' => compare (toLabel e.1) (toLabel e'.1) = .lt := by
  obtain ⟨_ | t, d, n, h⟩ := m
  · exact .nil
  · rw [toList_some]; exact List.pairwise_map.1 h.1.ascending

/-- Maps with the same entries are the same, and so are their root hashes. -/
theorem ext (h : m.toList = m'.toList) : m = m' := by
  obtain ⟨_ | t, d, n, v⟩ := m <;> obtain ⟨_ | t', d', n', v'⟩ := m' <;> try simp only [toList_some] at h
  · obtain ⟨rfl, rfl⟩ := v; obtain ⟨rfl, rfl⟩ := v'; rfl
  · exact absurd h.symm t'.toList_ne_nil
  · exact absurd h t.toList_ne_nil
  · obtain rfl := v.1.toList_inj v'.1 h
    obtain ⟨_, rfl, rfl⟩ := v; obtain ⟨_, rfl, rfl⟩ := v'; rfl

@[simp] theorem toList_empty : (∅ : CertifiedMap κ α).toList = [] := rfl

theorem toList_insert : (m.insert k a).toList =
    m.toList.filter (fun e => compare (toLabel e.1) (toLabel k) == .lt) ++ (k, a) ::
    m.toList.filter (fun e => compare (toLabel e.1) (toLabel k) == .gt) := by
  obtain ⟨_ | t, d, n, h⟩ := m
  · rfl
  · unfold insert
    dsimp only
    split
    · next hd =>
      rw [toList_some, toList_some, newEntry_eq]
      exact (h.1.replace (a := a) (difference_eq hd).symm).toList
    · next hd =>
      rw [toList_some, toList_some, newEntry_eq]
      obtain ⟨h, rfl, _⟩ := h
      exact (h.add (a := a) (difference_eq hd)).toList

theorem mem_insert {e : κ × α} : e ∈ (m.insert k a).toList ↔ e = (k, a) ∨ e ∈ m.toList ∧ toLabel e.1 ≠ toLabel k := by
  rw [toList_insert]; exact Trie.mem_insertInto

theorem toList_erase : (m.erase k).toList = m.toList.filter fun e => toLabel e.1 != toLabel k := by
  obtain ⟨_ | t, d, n, h⟩ := m
  · rfl
  · unfold erase
    dsimp only
    rw [toList_some]
    split
    · next hk =>
      have hk : toLabel (t.closest (toLabel k)).1 = toLabel k := by simpa [Trie.get?] using hk
      have := h.1.remove hk
      split
      · next hr => rw [hr] at this; exact this.1.symm
      · next hr => rw [hr] at this; rw [toList_some]; exact this.2.2.1
    · next hk =>
      rw [toList_some]
      refine (List.filter_eq_self.2 fun e he => ?_).symm
      simp only [bne_iff_ne, ne_eq]
      intro eq
      have := (h.1.get?_eq_some (a := e.2)).2 ⟨e.1, he, eq⟩
      simp_all

/-! ## Searching -/

@[simp] theorem get?_eq (m : CertifiedMap κ α) (k : κ) : m.get? k = m[k]? := rfl

theorem getElem?_eq_some : m[k]? = some a ↔ ∃ k', (k', a) ∈ m.toList ∧ toLabel k' = toLabel k := by
  rw [← get?_eq]
  obtain ⟨_ | t, d, n, h⟩ := m
  · simp [get?, toList]
  · rw [toList_some]; exact h.1.get?_eq_some

theorem getElem?_eq_none : m[k]? = none ↔ ∀ e ∈ m.toList, toLabel e.1 ≠ toLabel k := by
  rw [Option.eq_none_iff_forall_ne_some]
  constructor
  · exact fun h e he eq => h e.2 (getElem?_eq_some.2 ⟨e.1, he, eq⟩)
  · rintro h a eq
    have ⟨k', he, eq⟩ := getElem?_eq_some.1 eq
    exact h _ he eq

@[simp] theorem getElem?_empty : (∅ : CertifiedMap κ α)[k]? = none := rfl

theorem getElem?_insert : (m.insert k a)[k']? = if toLabel k = toLabel k' then some a else m[k']? := by
  ext b
  rw [getElem?_eq_some]
  simp only [mem_insert]
  split
  · next eq =>
    constructor
    · rintro ⟨_, h | ⟨_, h⟩, eq'⟩
      · cases h; rfl
      · exact absurd (eq'.trans eq.symm) h
    · intro h; cases h; exact ⟨k, .inl rfl, eq⟩
  · next ne =>
    rw [getElem?_eq_some]
    constructor
    · rintro ⟨x, h | ⟨h, _⟩, eq'⟩
      · cases h; exact absurd eq' ne
      · exact ⟨x, h, eq'⟩
    · rintro ⟨x, h, eq'⟩
      exact ⟨x, .inr ⟨h, fun eq => ne (eq.symm.trans eq')⟩, eq'⟩

theorem getElem?_erase : (m.erase k)[k']? = if toLabel k = toLabel k' then none else m[k']? := by
  ext b
  rw [getElem?_eq_some, toList_erase]
  simp only [List.mem_filter, bne_iff_ne]
  split
  · next eq =>
    simp only [reduceCtorEq, iff_false, not_exists]
    rintro x ⟨⟨_, ne⟩, eq'⟩
    exact ne (eq'.trans eq.symm)
  · next ne =>
    rw [getElem?_eq_some]
    constructor
    · rintro ⟨x, ⟨h, _⟩, eq'⟩; exact ⟨x, h, eq'⟩
    · rintro ⟨x, h, eq'⟩; exact ⟨x, ⟨h, fun eq => ne (eq.symm.trans eq')⟩, eq'⟩

theorem getElem?_alter {f : Option α → Option α} : (m.alter k f)[k']? = if toLabel k = toLabel k' then f m[k]? else m[k']? := by
  unfold alter
  rw [get?_eq]
  split
  · next h => rw [getElem?_insert, h]
  · next h => rw [getElem?_erase, h]

theorem getElem?_modify {f : α → α} : (m.modify k f)[k']? = if toLabel k = toLabel k' then m[k]?.map f else m[k']? := by
  unfold modify
  rw [get?_eq]
  split
  · next h => rw [getElem?_insert, h]; rfl
  · next h =>
    split
    · next eq => rw [h]; exact getElem?_eq_none.2 (eq ▸ getElem?_eq_none.1 h)
    · rfl

/-! ## Entries and keys -/

theorem mem_toList {e : κ × α} : e ∈ m.toList ↔ m[e.1]? = some e.2 := by
  rw [getElem?_eq_some]
  constructor
  · exact fun h => ⟨e.1, h, rfl⟩
  · rintro ⟨k', h, eq⟩; cases ToLabel.injective eq; exact h

theorem nodup_toList (m : CertifiedMap κ α) : m.toList.Nodup :=
  m.toList_ascending.imp fun h eq => by cases eq; simp [Std.ReflOrd.compare_self] at h

/-- Maps that have the same at each key are equal, and so are their root hashes. -/
theorem ext_getElem? (h : ∀ k : κ, m[k]? = m'[k]?) : m = m' := by
  refine ext (List.Perm.eq_of_pairwise ?_ m.toList_ascending m'.toList_ascending
    ((List.perm_ext_iff_of_nodup m.nodup_toList m'.nodup_toList).2 fun e => by rw [mem_toList, mem_toList, h]))
  intro a b _ _ lt gt
  rw [Std.OrientedOrd.eq_swap, lt] at gt; cases gt

/-- For sums and the like: a new entry comes to the others. -/
theorem toList_insert_perm : (m.insert k a).toList.Perm ((k, a) :: (m.erase k).toList) := by
  refine (List.perm_ext_iff_of_nodup (nodup_toList _) (List.nodup_cons.2 ⟨?_, nodup_toList _⟩)).2 fun e => ?_
  · simp [mem_toList, getElem?_erase]
  · rw [mem_insert, List.mem_cons, toList_erase, List.mem_filter, bne_iff_ne]

theorem toList_perm (h : m[k]? = some a) : m.toList.Perm ((k, a) :: (m.erase k).toList) := by
  have : m.insert k a = m := ext_getElem? fun k' => by
    rw [getElem?_insert]; split
    · next eq => cases ToLabel.injective eq; exact h.symm
    · rfl
  exact (congrArg toList this).symm ▸ toList_insert_perm

theorem erase_eq (h : m[k]? = none) : m.erase k = m := ext_getElem? fun k' => by
  rw [getElem?_erase]; split
  · next eq => cases ToLabel.injective eq; exact h.symm
  · rfl

instance : LawfulGetElem (CertifiedMap κ α) κ α fun m k => m.contains k where
  getElem?_def m k _ := by
    show m.get? k = _
    split
    · next h => exact (Option.some_get h).symm
    · next h => exact Option.not_isSome_iff_eq_none.1 h

/-! ## Many entries at once -/

theorem Growing.toList_ascending {x : ByteArray} {t : Trie κ α} {d : Digest} {before : List (Nat × Trie κ α × Digest)} {n : Nat} {h} :
    (ascending x t d before n h).toMap.toList = Trie.waiting before ++ t.toList := by
  rw [toMap, toList_some]; exact h.join.2.2

theorem Growing.toMap_add (g : Growing κ α) : (g.add k a).toMap = g.toMap.insert k a := by
  unfold add
  dsimp only
  split
  · next m =>
    split
    · next hm =>
      obtain ⟨_ | t, d, n, h⟩ := m
      · exact CertifiedMap.ext (by rw [toList_insert]; rfl)
      · simp [isEmpty] at hm
    · rfl
  · next last t d before n h =>
    split
    · next bit hd =>
      split
      · next hb =>
        have ⟨h₁, h₂⟩ := h.add (a := a) (difference_eq hd) hb
        have all := (ascending _ _ _ _ _ h₁).toMap.toList_ascending
        rw [Growing.toList_ascending, h₂, Trie.toList_single, List.pairwise_append] at all
        refine CertifiedMap.ext ?_
        rw [Growing.toList_ascending, h₂, toList_insert, Growing.toList_ascending]
        exact (Trie.insertInto_right (r := []) fun e he => all.2.2 e he _ (List.mem_singleton_self _)).symm ▸ by simp [Trie.insertInto]
      · rfl
    · rfl

/-- Entries with ascending labels are the entries of the map that one gets from them. -/
private theorem toList_foldl_insert (l : List (κ × α)) (m : CertifiedMap κ α)
    (h : (m.toList ++ l).Pairwise fun e e' => compare (toLabel e.1) (toLabel e'.1) = .lt) :
    (l.foldl (fun m e => m.insert e.1 e.2) m).toList = m.toList ++ l := by
  induction l generalizing m with
  | nil => simp
  | cons e l ih =>
    have before (e') (he : e' ∈ m.toList) : compare (toLabel e'.1) (toLabel e.1) = .lt := (List.pairwise_append.1 h).2.2 e' he e (by simp)
    have next : (m.insert e.1 e.2).toList = m.toList ++ [e] := by
      rw [toList_insert, List.filter_eq_self.2 (by simpa using before), List.filter_eq_nil_iff.2 (fun e' he => by simp [before e' he])]
    rw [List.foldl_cons, ih _ (by simpa [next] using h), next, List.append_assoc]; rfl

private theorem foldl_insert_toList (m : CertifiedMap κ α) : m.toList.foldl (fun m e => m.insert e.1 e.2) ∅ = m :=
  ext (toList_foldl_insert _ ∅ (by simpa using m.toList_ascending))

private theorem Growing.toMap_foldl (l : List (κ × α)) (g : Growing κ α) :
    (l.foldl (fun g e => g.add e.1 e.2) g).toMap = l.foldl (fun m e => m.insert e.1 e.2) g.toMap := by
  induction l generalizing g with
  | nil => rfl
  | cons e l ih => rw [List.foldl_cons, ih, Growing.toMap_add]; rfl

namespace Entries

private instance : Std.LawfulEqCmp (compareOn (toLabel : κ → ByteArray)) where
  eq_of_compare h := ToLabel.injective (Std.LawfulEqOrd.eq_of_compare h)

private theorem getElem?_unordered (es : Std.TreeMap κ α (compareOn toLabel)) : (unordered es).toMap[k]? = es[k]? := by
  have : (unordered es).toMap.toList = es.toList := by
    rw [toMap, Std.TreeMap.foldl_eq_foldl_toList, Growing.toMap_foldl]
    exact toList_foldl_insert _ ∅ es.ordered_keys_toList
  ext a
  rw [← Std.TreeMap.mem_toList_iff_getElem?_eq_some, ← this, mem_toList]

private theorem toMap_insert (es : Std.TreeMap κ α (compareOn toLabel)) : (unordered (es.insert k a)).toMap = (unordered es).toMap.insert k a :=
  ext_getElem? fun k' => by
    have : compareOn toLabel k k' = .eq ↔ toLabel k = toLabel k' :=
      ⟨Std.LawfulEqOrd.eq_of_compare, fun h => (congrArg (compare _) h.symm).trans Std.ReflOrd.compare_self⟩
    rw [getElem?_unordered, Std.TreeMap.getElem?_insert, getElem?_insert, getElem?_unordered]
    simp only [this]

private theorem toMap_foldl_insert (l : List (κ × α)) (es : Std.TreeMap κ α (compareOn toLabel)) :
    (unordered (l.foldl (fun es e => es.insert e.1 e.2) es)).toMap = l.foldl (fun m e => m.insert e.1 e.2) (unordered es).toMap := by
  induction l generalizing es with
  | nil => rfl
  | cons e l ih => rw [List.foldl_cons, ih, toMap_insert]; rfl

theorem toMap_add (es : Entries κ α) : (es.add k a).toMap = es.toMap.insert k a := by
  match es with
  | unordered es => exact toMap_insert es
  | ascending g =>
    refine Eq.trans ?_ (g.toMap_add (k := k) (a := a))
    unfold add
    dsimp only
    split
    · next m eq =>
      rw [eq, foldl_eq, toMap_foldl_insert]
      exact m.foldl_insert_toList
    · rfl

end Entries

/-- Building a map at once is the same as inserting one entry after another. -/
theorem ofList_eq (l : List (κ × α)) : ofList l = l.foldl (fun m e => m.insert e.1 e.2) ∅ := by
  suffices ∀ es : Entries κ α, (l.foldl (fun es e => es.add e.1 e.2) es).toMap = l.foldl (fun m e => m.insert e.1 e.2) es.toMap from this _
  induction l with
  | nil => exact fun _ => rfl
  | cons e l ih => exact fun es => (ih _).trans (by rw [Entries.toMap_add]; rfl)

/-- Reading the entries that were written gives the same map. -/
theorem ofList_toList (m : CertifiedMap κ α) : ofList m.toList = m := (ofList_eq _).trans m.foldl_insert_toList

end IC.CertifiedMap

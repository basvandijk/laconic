import IC.CertifiedMap.Witness
import IC.HashTree.Sound

/-!
What a client learns from a witness that somebody gives it, when it knows the root hash of the map.
-/

namespace IC.CertifiedMap

variable {κ α : Type} [ToLabel κ] [ToHashTree α]

namespace Trie

variable {t : Trie κ α}

/-- The tree of the map is the witness that leaves nothing out. -/
theorem between_none (t : Trie κ α) : t.between (fun _ => true) IC.toHashTree none none = t.toHashTree := by
  induction t with
  | entry => rfl
  | fork b l r dl dr hl hr => simp [hl, hr]

/-- A witness is the tree without some of its parts. -/
theorem Valid.prunes_between {shown : ByteArray → Bool} {reveal : α → HashTree} {lo hi : Option ByteArray} (h : t.Valid)
    (hr : ∀ a, HashTree.Prunes (reveal a) (IC.toHashTree a)) : HashTree.Prunes (t.between shown reveal lo hi) t.toHashTree := by
  induction t generalizing lo hi with
  | entry k a d =>
    obtain rfl := valid_mkEntry.1 h
    refine .labeled _ ?_
    split
    · exact hr a
    · exact .pruned _
  | fork b l r dl dr hl hr =>
    have ⟨vl, vr, hdl, hdr, _⟩ := valid_mkFork.1 h
    subst hdl hdr
    rw [between_mkFork, toHashTree_mkFork]
    constructor
    · split
      · exact .pruned _
      · exact hl vl
    · split
      · exact .pruned _
      · exact hr vr

theorem labels_toHashTree (t : Trie κ α) : t.toHashTree.labels = t.labels := by
  induction t with
  | entry => rfl
  | fork b l r dl dr hl hr => simp [HashTree.labels, hl, hr]

theorem complete_toHashTree (h : ∀ e ∈ t.toList, (IC.toHashTree e.2).Complete) : t.toHashTree.Complete := by
  induction t with
  | entry k a => exact h (k, a) (by simp)
  | fork b l r dl dr hl hr => exact ⟨hl fun e he => h e (by simp [he]), hr fun e he => h e (by simp [he])⟩

theorem Valid.ordered_toHashTree (v : t.Valid) (h : ∀ e ∈ t.toList, (IC.toHashTree e.2).Ordered) : t.toHashTree.Ordered := by
  induction t with
  | entry k a => exact h (k, a) (by simp)
  | fork b l r dl dr hl hr =>
    have ⟨vl, vr, _, _, bits⟩ := valid_mkFork.1 v
    refine ⟨hl vl fun e he => h e (by simp [he]), hr vr fun e he => h e (by simp [he]), ?_⟩
    rw [labels_toHashTree, labels_toHashTree]
    exact fun x hx y hy => have ⟨h, h₀, h₁⟩ := bits x hx y hy; h.compare_eq_lt h₀ h₁

end Trie

open Trie (difference_eq)

theorem complete_toHashTree {m : CertifiedMap κ α} (h : ∀ e ∈ m.toList, (IC.toHashTree e.2).Complete) : m.toHashTree.Complete := by
  obtain ⟨_ | t, d, n, v⟩ := m
  · trivial
  · rw [toList_some] at h; exact Trie.complete_toHashTree h

theorem ordered_toHashTree {m : CertifiedMap κ α} (h : ∀ e ∈ m.toList, (IC.toHashTree e.2).Ordered) : m.toHashTree.Ordered := by
  obtain ⟨_ | t, d, n, v⟩ := m
  · trivial
  · rw [toList_some] at h; exact v.1.ordered_toHashTree h

/-- What a list of labels and values makes, such as `HashTree.ofList` or a structure with `.fields`, has a tree that is complete and
in order if those of the values are. -/
theorem complete_ordered_ofList {l : List (κ × α)} (h : ∀ e ∈ l, (IC.toHashTree e.2).Complete ∧ (IC.toHashTree e.2).Ordered) :
    (ofList l).toHashTree.Complete ∧ (ofList l).toHashTree.Ordered := by
  have sub (m : CertifiedMap κ α) : ∀ e ∈ (l.foldl (fun m e => m.insert e.1 e.2) m).toList, e ∈ m.toList ∨ e ∈ l := by
    clear h
    induction l generalizing m with
    | nil => exact fun _ => .inl
    | cons x l ih =>
      intro e he
      rcases ih _ e he with he | he
      · rcases mem_insert.1 he with rfl | ⟨he, _⟩
        · exact .inr (List.mem_cons_self ..)
        · exact .inl he
      · exact .inr (List.mem_cons_of_mem _ he)
  have all : ∀ e ∈ (ofList l).toList, e ∈ l := fun e he => (sub ∅ e (ofList_eq l ▸ he)).resolve_left (by simp)
  exact ⟨complete_toHashTree fun e he => (h e (all e he)).1, ordered_toHashTree fun e he => (h e (all e he)).2⟩

/-- Witnesses of a map are its tree without some parts, and so is what `HashTree.merge` makes of two of them (`Prunes.merge`).
They have the same hash, therefore (`Prunes.digest_eq`), what they show is right (`Prunes.lookup`), and what one of the two shows
is not lost (`Prunes.lookup_merge`). -/
theorem prunes_witnessRange (m : CertifiedMap κ α) (a b : κ) {reveal : α → HashTree} (hr : ∀ x, HashTree.Prunes (reveal x) (IC.toHashTree x)) :
    HashTree.Prunes (m.witnessRange a b reveal) m.toHashTree := by
  obtain ⟨_ | t, d, n, h⟩ := m
  · exact .empty
  · unfold witnessRange
    dsimp only
    split
    · obtain ⟨_, rfl, _⟩ := h; exact .pruned _
    · exact h.1.prunes_between hr

/-- The tree of the map has what the map has. -/
theorem lookup_toHashTree (m : CertifiedMap κ α) (k : κ) (path : List ByteArray) :
    m.toHashTree.lookup (toLabel k :: path) = match m[k]? with
      | some x => (IC.toHashTree x).lookup path
      | none => .absent := by
  have found (x : α) := getElem?_eq_some (m := m) (k := k) (a := x)
  have none_iff := getElem?_eq_none (m := m) (k := k)
  generalize m[k]? = value at found none_iff ⊢
  obtain ⟨_ | t, d, n, h⟩ := m
  · obtain rfl : value = none := none_iff.2 (by simp [toList])
    rfl
  · rw [toList_some] at found none_iff
    have ⟨h₁, h₂⟩ := h.1.find_between (x := toLabel k) (shown := fun _ => true) (reveal := IC.toHashTree) (lo := none) (hi := none) (by simp) (by simp)
    rw [t.between_none] at h₁ h₂
    show t.toHashTree.lookup _ = _
    rw [HashTree.lookup]
    cases value with
    | some x => obtain ⟨k', he, eq⟩ := (found x).1 rfl; rw [h₁ _ he eq]; rfl
    | none => rw [h₂ (none_iff.1 rfl)]

/-- A tree with the root hash of the map, whoever made it, says at a key what the map has there, or that it does not know.
Otherwise two different strings that are hashed for the two trees are a collision of SHA-256. -/
theorem lookup_sound (m : CertifiedMap κ α) (values : ∀ e ∈ m.toList, (IC.toHashTree e.2).Complete ∧ (IC.toHashTree e.2).Ordered)
    {w : HashTree} (h : w.rootHash = m.rootHash) (k : κ) (path : List ByteArray) :
    w.lookup (toLabel k :: path) = .unknown ∨
    w.lookup (toLabel k :: path) = (match m[k]? with | some x => (IC.toHashTree x).lookup path | none => .absent) ∨
    ∃ x ∈ w.inputs, ∃ y ∈ m.toHashTree.inputs, x ≠ y ∧ sha256 x = sha256 y := by
  rw [← m.lookup_toHashTree]
  exact HashTree.lookup_sound (complete_toHashTree fun e he => (values e he).1) (ordered_toHashTree fun e he => (values e he).2)
    ((Digest.bytes_inj.1 h).trans m.digest_toHashTree.symm) _

end IC.CertifiedMap

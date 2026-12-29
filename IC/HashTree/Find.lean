import IC.HashTree

/-!
What `lookup` finds among the parts of a tree.
-/

namespace IC.HashTree

variable {x : ByteArray} {hidden : Bool}

/-- Is this a part that was left out? -/
def IsPruned (t : HashTree) : Prop := ∃ d, t = .pruned d

@[simp] theorem go_pruned {d : Digest} {ts : List HashTree} : find.go x hidden (.pruned d :: ts) = find.go x true ts := rfl
@[simp] theorem go_leaf {v : ByteArray} {ts : List HashTree} : find.go x hidden (.leaf v :: ts) = find.go x true ts := rfl
@[simp] theorem go_labeled {l : ByteArray} {t : HashTree} {ts : List HashTree} : find.go x hidden (.labeled l t :: ts) =
    match compare l x with
    | .lt => find.go x false ts
    | .eq => some (some t)
    | .gt => if hidden then none else some none := rfl

theorem find_eq {ts : List HashTree} (h : ∀ v, ts ≠ [.leaf v]) : find x ts = find.go x false ts := by
  unfold find
  split
  · rfl
  · exact absurd rfl (h _)
  · rfl

/-- Parts that were left out hide what follows, up to the next label. -/
theorem go_append_pruned {ps ts : List HashTree} (h : ∀ p ∈ ps, IsPruned p) :
    find.go x hidden (ps ++ ts) = find.go x (hidden || !ps.isEmpty) ts := by
  induction ps generalizing hidden with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨d, rfl⟩ := h p (by simp)
    simp [ih fun p hp => h p (by simp [hp])]

/-- The label is there. -/
theorem go_eq_found {ts back : List HashTree} (ascending : ts.Pairwise fun t t' => ∀ l s l' s', t = .labeled l s → t' = .labeled l' s' → compare l l' = .lt)
    (labels : ∀ t ∈ ts, ∃ l s, t = .labeled l s) {s : HashTree} (h : .labeled x s ∈ ts) : find.go x hidden (ts ++ back) = some (some s) := by
  induction ts generalizing hidden with
  | nil => simp at h
  | cons t ts ih =>
    obtain ⟨l, s', rfl⟩ := labels t (by simp)
    have ⟨first, rest⟩ := List.pairwise_cons.1 ascending
    rw [List.cons_append, go_labeled]
    rcases List.mem_cons.1 h with h | h
    · cases h; simp [Std.ReflOrd.compare_self]
    · rw [first _ h _ _ _ _ rfl rfl]
      exact ih rest (fun t ht => labels t (by simp [ht])) h

/-- The label is not there, and what was left out does not hide that. -/
theorem go_eq_absent {ts back : List HashTree} (ascending : ts.Pairwise fun t t' => ∀ l s l' s', t = .labeled l s → t' = .labeled l' s' → compare l l' = .lt)
    (labels : ∀ t ∈ ts, ∃ l s, t = .labeled l s) (h : ∀ s, .labeled x s ∉ ts)
    (start : hidden = false ∨ ∃ l s, .labeled l s ∈ ts ∧ compare l x = .lt) (stop : back = [] ∨ ∃ l s, .labeled l s ∈ ts ∧ compare l x = .gt) :
    find.go x hidden (ts ++ back) = some none := by
  induction ts generalizing hidden with
  | nil =>
    have : hidden = false := by simpa using start
    have : back = [] := by simpa using stop
    simp [*, find.go]
  | cons t ts ih =>
    obtain ⟨l, s, rfl⟩ := labels t (by simp)
    have ⟨first, rest⟩ := List.pairwise_cons.1 ascending
    rw [List.cons_append, go_labeled]
    cases hl : compare l x with
    | lt =>
      refine ih rest (fun t ht => labels t (by simp [ht])) (fun s hs => h s (by simp [hs])) (.inl rfl) (stop.imp id ?_)
      rintro ⟨l', s', h', gt⟩
      rcases List.mem_cons.1 h' with h' | h'
      · cases h'; simp [hl] at gt
      · exact ⟨l', s', h', gt⟩
    | eq => exact absurd (List.mem_cons_self) (Std.LawfulEqOrd.eq_of_compare hl ▸ h s)
    | gt =>
      rcases start with rfl | ⟨l', s', h', lt⟩
      · rfl
      · rcases List.mem_cons.1 h' with h' | h'
        · cases h'; simp [hl] at lt
        · have := first _ h' _ _ _ _ rfl rfl
          have := Std.TransCmp.lt_trans (cmp := compare) this lt
          simp [hl] at this

end IC.HashTree

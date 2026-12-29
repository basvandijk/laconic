import IC.CertifiedMap.Witness

/-!
`range` gives the entries of the range, without a look at the others.
-/

namespace IC.CertifiedMap

namespace Trie

variable {κ α : Type} [ToLabel κ] [ToHashTree α] {x y : ByteArray} {b : Nat} {l r t : Trie κ α} {dl dr : Digest} {rest : List (κ × α)}

private theorem swap {x y : ByteArray} (h : compare x y = .lt) : compare y x = .gt := by rw [Std.OrientedOrd.eq_swap, h]; rfl

/-- The labels in the left part of a fork are before those in the right part, and the bit says where a label is. -/
private theorem Valid.sides (h : (mkFork b l r dl dr).Valid) :
    (∀ x ∈ l.labels, ∀ y ∈ r.labels, compare x y = .lt) ∧
    (∀ x ∈ (mkFork b l r dl dr).labels, if bitAt x b then x ∈ r.labels else x ∈ l.labels) := by
  have ⟨_, _, _, _, bits⟩ := valid_mkFork.1 h
  have ⟨u, hu⟩ := l.exists_label
  have ⟨v, hv⟩ := r.exists_label
  refine ⟨fun x hx y hy => have ⟨h, h₀, h₁⟩ := bits x hx y hy; h.compare_eq_lt h₀ h₁, fun x hx => ?_⟩
  rw [labels_mkFork] at hx
  rcases List.mem_append.1 hx with hx | hx
  · simpa [(bits x hx v hv).2.1] using hx
  · simpa [(bits u hu x hx).2.2] using hx

omit [ToLabel κ] [ToHashTree α] in
private theorem all {l : List (κ × α)} {p : κ × α → Bool} (h : ∀ e ∈ l, p e = true) : l.filter p = l := List.filter_eq_self.2 h
omit [ToLabel κ] [ToHashTree α] in
private theorem none {l : List (κ × α)} {p : κ × α → Bool} (h : ∀ e ∈ l, p e = false) : l.filter p = [] :=
  List.filter_eq_nil_iff.2 fun e he => by simp [h e he]

theorem Valid.entriesFrom_eq (h : t.Valid) (hx : x ∈ t.labels) :
    t.entriesFrom x rest = t.toList.filter (fun e => compare x (toLabel e.1) != .gt) ++ rest := by
  induction t generalizing rest with
  | entry k a =>
    obtain rfl : x = toLabel k := by simpa using hx
    show (k, a) :: rest = _
    simp [Std.ReflOrd.compare_self]
  | fork b l r dl dr hl hr =>
    have ⟨vl, vr, _⟩ := valid_mkFork.1 h
    have ⟨lt, side⟩ := h.sides
    have side := side x hx
    show (if bitAt x b then r.entriesFrom x rest else l.entriesFrom x (r.before rest)) = _
    rw [toList_mkFork, List.filter_append]
    split
    · next hb =>
      rw [ite_eq_left hb] at side
      rw [hr vr side, none (l := l.toList) fun e he => by simp [swap (lt _ (mem_labels he) x side)], List.nil_append]
    · next hb =>
      rw [ite_eq_right hb] at side
      rw [hl vl side, before_eq, all (l := r.toList) fun e he => by simp [lt x side _ (mem_labels he)], List.append_assoc]

theorem Valid.entriesTo_eq (h : t.Valid) (hx : x ∈ t.labels) :
    t.entriesTo x rest = t.toList.filter (fun e => compare (toLabel e.1) x != .gt) ++ rest := by
  induction t generalizing rest with
  | entry k a =>
    obtain rfl : x = toLabel k := by simpa using hx
    show (k, a) :: rest = _
    simp [Std.ReflOrd.compare_self]
  | fork b l r dl dr hl hr =>
    have ⟨vl, vr, _⟩ := valid_mkFork.1 h
    have ⟨lt, side⟩ := h.sides
    have side := side x hx
    show (if bitAt x b then l.before (r.entriesTo x rest) else l.entriesTo x rest) = _
    rw [toList_mkFork, List.filter_append]
    split
    · next hb =>
      rw [ite_eq_left hb] at side
      rw [hr vr side, before_eq, all (l := l.toList) fun e he => by simp [lt _ (mem_labels he) x side], List.append_assoc]
    · next hb =>
      rw [ite_eq_right hb] at side
      rw [hl vl side, none (l := r.toList) fun e he => by simp [swap (lt x side _ (mem_labels he))], List.append_nil]

theorem Valid.entries_eq (h : t.Valid) (hx : x ∈ t.labels) (hy : y ∈ t.labels) (le : compare x y ≠ .gt) :
    t.entries x y rest = t.toList.filter (fun e => compare x (toLabel e.1) != .gt && compare (toLabel e.1) y != .gt) ++ rest := by
  induction t generalizing rest with
  | entry k a =>
    obtain rfl : x = toLabel k := by simpa using hx
    obtain rfl : y = toLabel k := by simpa using hy
    show (k, a) :: rest = _
    simp [Std.ReflOrd.compare_self]
  | fork b l r dl dr hl hr =>
    have ⟨vl, vr, _⟩ := valid_mkFork.1 h
    have ⟨lt, side⟩ := h.sides
    have sx := side x hx
    have sy := side y hy
    show (if bitAt x b then r.entries x y rest else if bitAt y b then l.entriesFrom x (r.entriesTo y rest) else l.entries x y rest) = _
    rw [toList_mkFork, List.filter_append]
    split
    · next hb =>
      rw [ite_eq_left hb] at sx
      have sy : y ∈ r.labels := by
        split at sy
        · exact sy
        · exact absurd (swap (lt y sy x sx)) le
      rw [hr vr sx sy, none (l := l.toList) fun e he => by simp [swap (lt _ (mem_labels he) x sx)], List.nil_append]
    · next hb =>
      rw [ite_eq_right hb] at sx
      split
      · next hb' =>
        rw [ite_eq_left hb'] at sy
        rw [vl.entriesFrom_eq sx, vr.entriesTo_eq sy, List.append_assoc]
        congr 1
        · exact List.filter_congr fun e he => by simp [lt _ (mem_labels he) y sy]
        · congr 1
          exact List.filter_congr fun e he => by simp [lt x sx _ (mem_labels he)]
      · next hb' =>
        rw [ite_eq_right hb'] at sy
        rw [hl vl sx sy, none (l := r.toList) fun e he => by simp [swap (lt y sy _ (mem_labels he))], List.append_nil]

end Trie

open Trie (difference_eq)

variable {κ α : Type} [ToLabel κ] [ToHashTree α]

theorem range_eq (m : CertifiedMap κ α) (a b : κ) :
    m.range a b = m.toList.filter fun e => compare (toLabel a) (toLabel e.1) != .gt && compare (toLabel e.1) (toLabel b) != .gt := by
  obtain ⟨_ | t, d, n, h⟩ := m
  · rfl
  · rw [toList_some]
    unfold range
    dsimp only
    rw [h.1.ge_eq (difference_eq rfl), h.1.le_eq (difference_eq rfl)]
    have ascending := List.pairwise_map.1 h.1.ascending
    have flip {x y : ByteArray} : compare x y = .lt ↔ compare y x = .gt := by
      rw [Std.OrientedOrd.eq_swap (a := x)]; cases compare y x <;> simp
    -- The first entry from `a` on is before all others from there, and the last one up to `b` after all others up to there.
    have first {lo : κ × α} (hlo : (t.toList.filter fun e => compare (toLabel e.1) (toLabel a) != .lt).head? = some lo) :
        lo ∈ t.toList ∧ ∀ e ∈ t.toList, compare (toLabel a) (toLabel e.1) ≠ .gt ↔ compare (toLabel lo.1) (toLabel e.1) ≠ .gt := by
      have ⟨mem, ge⟩ := List.mem_filter.1 (List.mem_of_head? hlo)
      have ge : compare (toLabel a) (toLabel lo.1) ≠ .gt := fun h => by simp [flip.2 h] at ge
      refine ⟨mem, fun e he => ⟨fun h => ?_, Trie.le_trans ge⟩⟩
      have he : e ∈ t.toList.filter fun e => compare (toLabel e.1) (toLabel a) != .lt :=
        List.mem_filter.2 ⟨he, by simpa using fun h' => h (flip.1 h')⟩
      have sorted := ascending.filter fun e => compare (toLabel e.1) (toLabel a) != .lt
      match hs : t.toList.filter fun e => compare (toLabel e.1) (toLabel a) != .lt with
      | [] => simp [hs] at hlo
      | e' :: es =>
        rw [hs] at hlo he sorted
        obtain rfl : e' = lo := by simpa using hlo
        rcases List.mem_cons.1 he with rfl | he
        · simp [Std.ReflOrd.compare_self]
        · simp [(List.pairwise_cons.1 sorted).1 e he]
    have last {hi : κ × α} (hhi : (t.toList.filter fun e => compare (toLabel e.1) (toLabel b) != .gt).getLast? = some hi) :
        hi ∈ t.toList ∧ ∀ e ∈ t.toList, compare (toLabel e.1) (toLabel b) ≠ .gt ↔ compare (toLabel e.1) (toLabel hi.1) ≠ .gt := by
      have ⟨mem, le⟩ := List.mem_filter.1 (List.mem_of_getLast? hhi)
      have le : compare (toLabel hi.1) (toLabel b) ≠ .gt := by simpa using le
      refine ⟨mem, fun e he => ⟨fun h => ?_, (Trie.le_trans · le)⟩⟩
      have he : e ∈ t.toList.filter fun e => compare (toLabel e.1) (toLabel b) != .gt := List.mem_filter.2 ⟨he, by simpa using h⟩
      have sorted := ascending.filter fun e => compare (toLabel e.1) (toLabel b) != .gt
      obtain ⟨es, hs⟩ := List.getLast?_eq_some_iff.1 hhi
      rw [hs] at he sorted
      rcases List.mem_append.1 he with he | he
      · simp [(List.pairwise_append.1 sorted).2.2 e he hi (by simp)]
      · simp [List.mem_singleton.1 he, Std.ReflOrd.compare_self]
    split
    · next lo hi hlo hhi =>
      have ⟨mlo, lo_iff⟩ := first hlo
      have ⟨mhi, hi_iff⟩ := last hhi
      have eq : t.toList.filter (fun e => compare (toLabel a) (toLabel e.1) != .gt && compare (toLabel e.1) (toLabel b) != .gt) =
          t.toList.filter (fun e => compare (toLabel lo.1) (toLabel e.1) != .gt && compare (toLabel e.1) (toLabel hi.1) != .gt) :=
        List.filter_congr fun e he => by
          rw [Bool.eq_iff_iff]
          simp only [Bool.and_eq_true, bne_iff_ne]
          rw [lo_iff e he, hi_iff e he]
      rw [eq]
      split
      · next gt =>
        refine (List.filter_eq_nil_iff.2 fun e _ h => ?_).symm
        simp only [Bool.and_eq_true, bne_iff_ne] at h
        exact Trie.le_trans h.1 h.2 (by simpa using gt)
      · next le => rw [h.1.entries_eq (Trie.mem_labels mlo) (Trie.mem_labels mhi) (by simpa using le), List.append_nil]
    · next none =>
      refine (List.filter_eq_nil_iff.2 fun e he h => ?_).symm
      simp only [Bool.and_eq_true, bne_iff_ne] at h
      have h₁ : e ∈ t.toList.filter fun e => compare (toLabel e.1) (toLabel a) != .lt := List.mem_filter.2 ⟨he, by simpa using fun h' => h.1 (flip.1 h')⟩
      have h₂ : e ∈ t.toList.filter fun e => compare (toLabel e.1) (toLabel b) != .gt := List.mem_filter.2 ⟨he, by simpa using h.2⟩
      obtain ⟨lo, hlo⟩ := Option.isSome_iff_exists.1 (List.isSome_head?.2 (List.ne_nil_of_mem h₁))
      obtain ⟨hi, hhi⟩ := Option.isSome_iff_exists.1 (List.getLast?_isSome.2 (List.ne_nil_of_mem h₂))
      exact none lo hi hlo hhi

end IC.CertifiedMap

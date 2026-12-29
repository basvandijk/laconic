import IC.CertifiedMap.Laws
import IC.HashTree.Find

/-!
Witnesses have the root hash of the map, and they show what they should.
-/

namespace IC.CertifiedMap

namespace Trie

variable {κ α : Type} {k : κ} {a : α} {x : ByteArray} {b : Nat} {l r t : Trie κ α} {d dl dr : Digest}

@[simp] theorem last_mkFork : (mkFork b l r dl dr).last = r.last := rfl
@[simp] theorem first_mkFork : (mkFork b l r dl dr).first = l.first := rfl

theorem getLast?_toList (t : Trie κ α) : t.toList.getLast? = some t.last := by
  induction t with
  | entry => rfl
  | fork b l r dl dr hl hr => simp [hr]

theorem head?_toList (t : Trie κ α) : t.toList.head? = some t.first := by
  induction t with
  | entry => rfl
  | fork b l r dl dr hl hr => simp [hl]

variable [ToLabel κ] {shown : ByteArray → Bool} {reveal : α → HashTree} {lo hi : Option ByteArray}

@[simp] theorem between_mkEntry : (mkEntry k a d).between shown reveal lo hi =
    .labeled (toLabel k) (if shown (toLabel k) then reveal a else .pruned d) := rfl
@[simp] theorem between_mkFork : (mkFork b l r dl dr).between shown reveal lo hi = .fork
    (if lo.any (bitAt · b) then .pruned dl else l.between shown reveal lo (hi.filter (!bitAt · b)))
    (if hi.any (!bitAt · b) then .pruned dr else r.between shown reveal (lo.filter (bitAt · b)) hi) := rfl

/-! ## The hash of a witness -/

variable [ToHashTree α]

theorem Valid.digest_between (h : t.Valid) (hr : ∀ a, (reveal a).digest = (IC.toHashTree a).digest) :
    (t.between shown reveal lo hi).digest = t.toHashTree.digest := by
  induction t generalizing lo hi with
  | entry =>
    simp only [between_mkEntry, toHashTree_mkEntry, HashTree.digest]
    split
    · rw [hr]
    · rw [HashTree.digest, valid_mkEntry.1 h]
  | fork b l r dl dr ihl ihr =>
    have ⟨vl, vr, hdl, hdr, _⟩ := valid_mkFork.1 h
    simp only [between_mkFork, toHashTree_mkFork, HashTree.digest]
    congr 1
    · split
      · exact hdl
      · exact ihl vl
    · split
      · exact hdr
      · exact ihr vr

/-! ## Neighbours

`le` and `ge` find the last entry up to a label, and the first one from there. -/

theorem Valid.le_eq (h : t.Valid) {d : Option Nat} (hd : IsDifference x (toLabel (t.closest x).1) d) :
    t.le x d = (t.toList.filter fun e => compare (toLabel e.1) x != .gt).getLast? := by
  induction t with
  | entry k a =>
    show (if d.all (bitAt x ·) then _ else _) = _
    cases d with
    | none => simp [show x = toLabel k from hd, Std.ReflOrd.compare_self]
    | some d =>
      have := hd.compare_eq
      by_cases hx : bitAt x d <;> simp_all
  | fork b l r dl dr hl hr =>
    have ⟨vl, vr, _, _, bits⟩ := valid_mkFork.1 h
    show (if d.any (· < b) then (if d.all (bitAt x ·) then some r.last else none)
      else if bitAt x b then r.le x d <|> some l.last else l.le x d) = _
    split
    · next lt =>
      obtain ⟨d, rfl⟩ := Option.isSome_iff_exists.1 (Option.isSome_of_any lt)
      have all (e) (he : e ∈ (mkFork b l r dl dr).toList) := (h.difference_all hd (by simpa using lt) _ (mem_labels he)).compare_eq
      by_cases hx : bitAt x d
      · rw [List.filter_eq_self.2 fun e he => by simp [all e he, hx], getLast?_toList]; simp [hx]
      · rw [List.filter_eq_nil_iff.2 fun e he => by simp [all e he, hx]]; simp [hx]
    · next ge =>
      have agree := h.agree_all hd (by rintro n ⟨⟩; simpa using ge)
      rw [labels_mkFork] at agree
      rw [closest_mkFork] at hd
      have ⟨u, hu⟩ := l.exists_label
      have ⟨v, hv⟩ := r.exists_label
      split
      · next hb =>
        rw [ite_eq_left hb] at hd
        have before (e) (he : e ∈ l.toList) : compare (toLabel e.1) x = .lt :=
          (agree _ (List.mem_append_left _ (mem_labels he))).symm.compare_eq_lt (bits _ (mem_labels he) v hv).2.1 hb
        rw [hr vr hd, toList_mkFork, List.filter_append, List.filter_eq_self (l := l.toList).2 fun e he => by simp [before e he]]
        simp [List.getLast?_append, getLast?_toList]
      · next hb =>
        rw [ite_eq_right hb] at hd
        have after (e) (he : e ∈ r.toList) : compare (toLabel e.1) x = .gt := by
          rw [Std.OrientedOrd.eq_swap, (agree _ (List.mem_append_right _ (mem_labels he))).compare_eq_lt (by simpa using hb) (bits u hu _ (mem_labels he)).2.2]; rfl
        rw [hl vl hd, toList_mkFork, List.filter_append, List.filter_eq_nil_iff (l := r.toList).2 fun e he => by simp [after e he]]
        simp

theorem Valid.ge_eq (h : t.Valid) {d : Option Nat} (hd : IsDifference x (toLabel (t.closest x).1) d) :
    t.ge x d = (t.toList.filter fun e => compare (toLabel e.1) x != .lt).head? := by
  induction t with
  | entry k a =>
    show (if d.any (bitAt x ·) then _ else _) = _
    cases d with
    | none => simp [show x = toLabel k from hd, Std.ReflOrd.compare_self]
    | some d =>
      have := hd.compare_eq
      by_cases hx : bitAt x d <;> simp_all
  | fork b l r dl dr hl hr =>
    have ⟨vl, vr, _, _, bits⟩ := valid_mkFork.1 h
    show (if d.any (· < b) then (if d.any (bitAt x ·) then none else some l.first)
      else if bitAt x b then r.ge x d else l.ge x d <|> some r.first) = _
    split
    · next lt =>
      obtain ⟨d, rfl⟩ := Option.isSome_iff_exists.1 (Option.isSome_of_any lt)
      have all (e) (he : e ∈ (mkFork b l r dl dr).toList) := (h.difference_all hd (by simpa using lt) _ (mem_labels he)).compare_eq
      by_cases hx : bitAt x d
      · rw [List.filter_eq_nil_iff.2 fun e he => by simp [all e he, hx]]; simp [hx]
      · rw [List.filter_eq_self.2 fun e he => by simp [all e he, hx], head?_toList]; simp [hx]
    · next ge =>
      have agree := h.agree_all hd (by rintro n ⟨⟩; simpa using ge)
      rw [labels_mkFork] at agree
      rw [closest_mkFork] at hd
      have ⟨u, hu⟩ := l.exists_label
      have ⟨v, hv⟩ := r.exists_label
      split
      · next hb =>
        rw [ite_eq_left hb] at hd
        have before (e) (he : e ∈ l.toList) : compare (toLabel e.1) x = .lt :=
          (agree _ (List.mem_append_left _ (mem_labels he))).symm.compare_eq_lt (bits _ (mem_labels he) v hv).2.1 hb
        rw [hr vr hd, toList_mkFork, List.filter_append, List.filter_eq_nil_iff (l := l.toList).2 fun e he => by simp [before e he]]
        simp
      · next hb =>
        rw [ite_eq_right hb] at hd
        have after (e) (he : e ∈ r.toList) : compare (toLabel e.1) x = .gt := by
          rw [Std.OrientedOrd.eq_swap, (agree _ (List.mem_append_right _ (mem_labels he))).compare_eq_lt (by simpa using hb) (bits u hu _ (mem_labels he)).2.2]; rfl
        rw [hl vl hd, toList_mkFork, List.filter_append, List.filter_eq_self (l := r.toList).2 fun e he => by simp [after e he]]
        simp [List.head?_append, head?_toList]

/-! ## The parts of a witness -/

/-- Is an entry between two labels? -/
def InRange (lo hi : Option ByteArray) (e : κ × α) : Bool :=
  lo.all (compare · (toLabel e.1) != .gt) && hi.all (compare (toLabel e.1) · != .gt)

/-- What a witness has under the label of an entry. -/
def shows (shown : ByteArray → Bool) (reveal : α → HashTree) (e : κ × α) : HashTree :=
  if shown (toLabel e.1) then reveal e.2 else .pruned (IC.toHashTree e.2).digest

/-- A witness has the entries of the range, and some parts before and after them that were left out. -/
structure Parts (f : κ × α → HashTree) (lo hi : Option ByteArray) (es : List (κ × α)) (parts : List HashTree) : Prop where
  intro ::
  exists_eq : ∃ before after, parts = before ++ (es.filter (InRange lo hi)).map (fun e => .labeled (toLabel e.1) (f e)) ++ after ∧
    (∀ p ∈ before, HashTree.IsPruned p) ∧ (∀ p ∈ after, HashTree.IsPruned p) ∧ (before ≠ [] → lo.isSome) ∧ (after ≠ [] → hi.isSome)

theorem Valid.parts_between (h : t.Valid) (hlo : ∀ x ∈ lo, x ∈ t.labels) (hhi : ∀ x ∈ hi, x ∈ t.labels) :
    Parts (shows shown reveal) lo hi t.toList (t.between shown reveal lo hi).parts := by
  induction t generalizing lo hi with
  | entry k a =>
    refine ⟨[], [], ?_, by simp, by simp, by simp, by simp⟩
    have : InRange lo hi (k, a) := by
      simp only [labels_mkEntry, List.mem_singleton] at hlo hhi
      cases lo <;> cases hi <;> simp_all [InRange, Std.ReflOrd.compare_self]
    simp [this, HashTree.parts, shows, valid_mkEntry.1 h]
  | fork b l r dl dr hl hr =>
    have ⟨vl, vr, _, _, bits⟩ := valid_mkFork.1 h
    have ⟨u, hu⟩ := l.exists_label
    have ⟨v, hv⟩ := r.exists_label
    have lt (e) (he : e ∈ l.toList) (y) (hy : y ∈ r.labels) : compare (toLabel e.1) y = .lt :=
      have ⟨h, h₀, h₁⟩ := bits _ (mem_labels he) y hy; h.compare_eq_lt h₀ h₁
    have gt (e) (he : e ∈ r.toList) (x) (hx : x ∈ l.labels) : compare x (toLabel e.1) = .lt :=
      have ⟨h, h₀, h₁⟩ := bits x hx _ (mem_labels he); h.compare_eq_lt h₀ h₁
    have swap {x y : ByteArray} (h : compare x y = .lt) : compare y x = .gt := by rw [Std.OrientedOrd.eq_swap, h]; rfl
    simp only [labels_mkFork, List.mem_append] at hlo hhi
    have in_l {x} (hx : x ∈ l.labels ∨ x ∈ r.labels) (h : bitAt x b = false) : x ∈ l.labels :=
      hx.resolve_right fun hx => by simp [(bits u hu x hx).2.2] at h
    have in_r {x} (hx : x ∈ l.labels ∨ x ∈ r.labels) (h : bitAt x b = true) : x ∈ r.labels :=
      hx.resolve_left fun hx => by simp [(bits x hx v hv).2.1] at h
    rw [between_mkFork, HashTree.parts, toList_mkFork]
    -- What `left` and `right` show of the range.
    have left (h : lo.any (bitAt · b) = false) : Parts (shows shown reveal) lo (hi.filter (!bitAt · b)) l.toList (l.between shown reveal lo (hi.filter (!bitAt · b))).parts :=
      hl vl (by rintro x ⟨⟩; exact in_l (hlo x rfl) (by simpa using h))
        (by intro x hx; have ⟨hx, h⟩ := Option.mem_filter_iff.1 hx; exact in_l (hhi x hx) (by simpa using h))
    have right (h : hi.any (!bitAt · b) = false) : Parts (shows shown reveal) (lo.filter (bitAt · b)) hi r.toList (r.between shown reveal (lo.filter (bitAt · b)) hi).parts :=
      hr vr (by intro x hx; have ⟨hx, h⟩ := Option.mem_filter_iff.1 hx; exact in_r (hlo x hx) h)
        (by rintro x ⟨⟩; exact in_r (hhi x rfl) (by simpa using h))
    have eq_l : l.toList.filter (InRange lo (hi.filter (!bitAt · b))) = l.toList.filter (InRange lo hi) := List.filter_congr fun e he => by
      cases hi with
      | none => rfl
      | some y =>
        cases hy : bitAt y b
        · simp [Option.filter, hy]
        · simp [Option.filter, hy, InRange, lt e he y (in_r (hhi y rfl) hy)]
    have eq_r : r.toList.filter (InRange (lo.filter (bitAt · b)) hi) = r.toList.filter (InRange lo hi) := List.filter_congr fun e he => by
      cases lo with
      | none => rfl
      | some x =>
        cases hx : bitAt x b
        · simp [Option.filter, hx, InRange, gt e he x (in_l (hlo x rfl) hx)]
        · simp [Option.filter, hx]
    have nil_l (h : lo.any (bitAt · b) = true) : l.toList.filter (InRange lo hi) = [] := List.filter_eq_nil_iff.2 fun e he => by
      cases lo with
      | none => simp at h
      | some x => simp [InRange, swap (lt e he x (in_r (hlo x rfl) (by simpa using h)))]
    have nil_r (h : hi.any (!bitAt · b) = true) : r.toList.filter (InRange lo hi) = [] := List.filter_eq_nil_iff.2 fun e he => by
      cases hi with
      | none => simp at h
      | some y => simp [InRange, swap (gt e he y (in_l (hhi y rfl) (by simpa using h)))]
    split
    · next h₁ =>
      split
      · next h₂ =>
        refine ⟨[.pruned dl], [.pruned dr], by simp [nil_l h₁, nil_r h₂, HashTree.parts], ?_, ?_, ?_, ?_⟩
        · simp [HashTree.IsPruned]
        · simp [HashTree.IsPruned]
        · exact fun _ => Option.isSome_of_any h₁
        · exact fun _ => Option.isSome_of_any h₂
      · next h₂ =>
        have ⟨before, after, eq, hb, ha, _, hi'⟩ := right (by simpa using h₂)
        refine ⟨.pruned dl :: before, after, by simp [eq, eq_r, nil_l h₁, HashTree.parts], ?_, ha, fun _ => Option.isSome_of_any h₁, hi'⟩
        simpa [HashTree.IsPruned] using hb
    · next h₁ =>
      have ⟨before, after, eq, hb, ha, hlo', hhi'⟩ := left (by simpa using h₁)
      split
      · next h₂ =>
        refine ⟨before, after ++ [.pruned dr], by simp [eq, eq_l, nil_r h₂, HashTree.parts], hb, ?_, hlo', fun _ => Option.isSome_of_any h₂⟩
        intro p hp
        rcases List.mem_append.1 hp with hp | hp
        · exact ha p hp
        · exact ⟨dr, List.mem_singleton.1 hp⟩
      · next h₂ =>
        have ⟨before', after', eq', _, ha', hlo'', hhi''⟩ := right (by simpa using h₂)
        have nil : after = [] := Classical.byContradiction fun ne => h₂ (Option.isSome_filter.symm.trans (hhi' ne))
        have nil' : before' = [] := Classical.byContradiction fun ne => h₁ (Option.isSome_filter.symm.trans (hlo'' ne))
        exact ⟨before, after', by simp [eq, eq', eq_l, eq_r, nil, nil'], hb, ha', hlo', hhi''⟩

/-! ## What a client finds in a witness -/

theorem le_trans {x y z : ByteArray} (h : compare x y ≠ .gt) (h' : compare y z ≠ .gt) : compare x z ≠ .gt :=
  Ordering.isLE_iff_ne_gt.1 (Std.TransCmp.isLE_trans (Ordering.isLE_iff_ne_gt.2 h) (Ordering.isLE_iff_ne_gt.2 h'))

theorem lt_of_le {x y : ByteArray} (h : compare x y ≠ .gt) (ne : x ≠ y) : compare x y = .lt := by
  cases eq : compare x y
  · rfl
  · exact absurd (Std.LawfulEqOrd.eq_of_compare eq) ne
  · exact absurd eq h

/-- At a label from `lo` to `hi`, the tree between them shows what is there, or that there is nothing. -/
theorem Valid.find_between (h : t.Valid) (hlo : ∀ y ∈ lo, y ∈ t.labels ∧ compare y x ≠ .gt) (hhi : ∀ y ∈ hi, y ∈ t.labels ∧ compare x y ≠ .gt) :
    (∀ e ∈ t.toList, toLabel e.1 = x → HashTree.find x (t.between shown reveal lo hi).parts = some (some (shows shown reveal e))) ∧
    ((∀ e ∈ t.toList, toLabel e.1 ≠ x) → HashTree.find x (t.between shown reveal lo hi).parts = some none) := by
  have ⟨before, after, eq, hbefore, hafter, hb, ha⟩ := h.parts_between (shown := shown) (reveal := reveal) (fun y hy => (hlo y hy).1) (fun y hy => (hhi y hy).1)
  have mem {e : κ × α} (he : e ∈ t.toList) (h₁ : ∀ y ∈ lo, compare y (toLabel e.1) ≠ .gt) (h₂ : ∀ y ∈ hi, compare (toLabel e.1) y ≠ .gt) :
      .labeled (toLabel e.1) (shows shown reveal e) ∈ (t.toList.filter (InRange lo hi)).map fun e => HashTree.labeled (toLabel e.1) (shows shown reveal e) :=
    List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, by cases lo <;> cases hi <;> simp_all [InRange]⟩, rfl⟩
  have refl (y : ByteArray) : compare y y ≠ .gt := by simp [Std.ReflOrd.compare_self]
  generalize hts : (t.toList.filter (InRange lo hi)).map (fun e => HashTree.labeled (toLabel e.1) (shows shown reveal e)) = ts at eq mem
  have labels : ∀ t ∈ ts, ∃ l s, t = .labeled l s := by
    rw [← hts]; rintro _ h; obtain ⟨e, _, rfl⟩ := List.mem_map.1 h; exact ⟨_, _, rfl⟩
  have ascending : ts.Pairwise fun t t' => ∀ l s l' s', t = .labeled l s → t' = .labeled l' s' → compare l l' = .lt := by
    rw [← hts, List.pairwise_map]
    exact ((List.pairwise_map.1 h.ascending).filter _).imp fun lt => by rintro _ _ _ _ ⟨⟩ ⟨⟩; exact lt
  have not_leaf (v : ByteArray) : (t.between shown reveal lo hi).parts ≠ [.leaf v] := by
    intro eq'
    have : HashTree.leaf v ∈ before ++ ts ++ after := by simp [← eq, eq']
    simp only [List.mem_append] at this
    rcases this with (h | h) | h
    · have ⟨_, h⟩ := hbefore _ h; cases h
    · have ⟨_, _, h⟩ := labels _ h; cases h
    · have ⟨_, h⟩ := hafter _ h; cases h
  rw [HashTree.find_eq not_leaf, eq, List.append_assoc, HashTree.go_append_pruned hbefore]
  constructor
  · rintro e he rfl
    exact HashTree.go_eq_found ascending labels (mem he (fun y hy => (hlo y hy).2) (fun y hy => (hhi y hy).2))
  · intro absent
    refine HashTree.go_eq_absent ascending labels ?_ ?_ ?_
    · rintro s hs
      rw [← hts] at hs
      obtain ⟨e, he, eq⟩ := List.mem_map.1 hs
      cases eq; exact absent e (List.mem_filter.1 he).1 rfl
    · by_cases h : before = []
      · simp [h]
      · obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 (hb h)
        have ⟨hy, le⟩ := hlo y rfl
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
        exact .inr ⟨_, _, mem he (by rintro _ ⟨⟩; exact refl _) (fun y hy => le_trans le (hhi y hy).2), lt_of_le le (absent e he)⟩
    · by_cases h : after = []
      · simp [h]
      · obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 (ha h)
        have ⟨hy, le⟩ := hhi y rfl
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
        refine .inr ⟨_, _, mem he (fun y hy => le_trans (hlo y hy).2 le) (by rintro _ ⟨⟩; exact refl _), ?_⟩
        rw [Std.OrientedOrd.eq_swap, lt_of_le le (absent e he).symm]; rfl

end Trie

open Trie (difference_eq)

variable {κ α : Type} [ToLabel κ] [ToHashTree α] {reveal : α → HashTree}

/-- A witness has the root hash of the map, whatever it leaves out. -/
theorem digest_witnessRange (m : CertifiedMap κ α) (a b : κ) (hr : ∀ x, (reveal x).digest = (IC.toHashTree x).digest) :
    (m.witnessRange a b reveal).digest = m.digest := by
  obtain ⟨_ | t, d, n, h⟩ := m
  · exact h.1.symm
  · unfold witnessRange
    dsimp only
    split
    · rfl
    · rw [h.1.digest_between hr, h.2.1]

theorem digest_witness (m : CertifiedMap κ α) (k : κ) (hr : ∀ x, (reveal x).digest = (IC.toHashTree x).digest) :
    (m.witness k reveal).digest = m.digest := digest_witnessRange m k k hr

/-! ## What a client finds in a witness of a map -/

/-- At a label of its range a witness shows what the map has there, as `reveal` shows it, or that there is nothing. -/
theorem lookup_witnessRange (m : CertifiedMap κ α) {a b k : κ} (ha : compare (toLabel a) (toLabel k) ≠ .gt)
    (hb : compare (toLabel k) (toLabel b) ≠ .gt) (path : List ByteArray) :
    (m.witnessRange a b reveal).lookup (toLabel k :: path) = match m[k]? with
      | some x => (reveal x).lookup path
      | none => .absent := by
  have found (x : α) := getElem?_eq_some (m := m) (k := k) (a := x)
  have none_iff := getElem?_eq_none (m := m) (k := k)
  generalize m[k]? = value at found none_iff ⊢
  obtain ⟨_ | t, d, n, h⟩ := m
  · obtain rfl : value = none := none_iff.2 (by simp [toList])
    rfl
  · rw [toList_some] at found none_iff
    have hab : (compare (toLabel a) (toLabel b) == .gt) = false := by simpa using Trie.le_trans ha hb
    simp only [witnessRange, hab, HashTree.lookup]
    rw [h.1.le_eq (difference_eq rfl), h.1.ge_eq (difference_eq rfl), ite_eq_right (by simp)]
    have ⟨h₁, h₂⟩ := h.1.find_between (x := toLabel k) (shown := fun label => compare (toLabel a) label != .gt && compare label (toLabel b) != .gt) (reveal := reveal)
      (lo := (t.toList.filter fun e => compare (toLabel e.1) (toLabel a) != .gt).getLast?.map (toLabel ·.1))
      (hi := (t.toList.filter fun e => compare (toLabel e.1) (toLabel b) != .lt).head?.map (toLabel ·.1))
      (by
        intro y hy
        obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hy
        have ⟨he, le⟩ := List.mem_filter.1 (List.mem_of_getLast? he)
        exact ⟨Trie.mem_labels he, Trie.le_trans (by simpa using le) ha⟩)
      (by
        intro y hy
        obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hy
        have ⟨he, ge⟩ := List.mem_filter.1 (List.mem_of_head? he)
        refine ⟨Trie.mem_labels he, Trie.le_trans hb ?_⟩
        rw [Std.OrientedOrd.eq_swap]
        cases h : compare (toLabel e.1) (toLabel b) <;> simp_all)
    cases value with
    | some x =>
      obtain ⟨k', he, eq⟩ := (found x).1 rfl
      rw [h₁ _ he eq]
      simp [Trie.shows, eq, ha, hb]
    | none => rw [h₂ (none_iff.1 rfl)]

theorem lookup_witness (m : CertifiedMap κ α) (k : κ) (path : List ByteArray) :
    (m.witness k reveal).lookup (toLabel k :: path) = match m[k]? with
      | some x => (reveal x).lookup path
      | none => .absent :=
  m.lookup_witnessRange (by simp [Std.ReflOrd.compare_self]) (by simp [Std.ReflOrd.compare_self]) path

end IC.CertifiedMap

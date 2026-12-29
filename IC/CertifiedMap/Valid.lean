import IC.CertifiedMap.Bits

/-!
What holds for every tree that the operations make, and that they do what they should.
-/

namespace IC.CertifiedMap.Trie

variable {κ α : Type} {k : κ} {a : α} {x : ByteArray} {b : Nat} {l r t : Trie κ α} {d dl dr : Digest}

/-! ## Entries and forks

Proofs see them as `mkEntry` and `mkFork`, with one and two hashes, and not with eight and sixteen words. -/

@[elab_as_elim, induction_eliminator] theorem ind {motive : Trie κ α → Prop} (entry : ∀ k a d, motive (mkEntry k a d))
    (fork : ∀ b l r dl dr, motive l → motive r → motive (mkFork b l r dl dr)) (t : Trie κ α) : motive t :=
  t.rec (fun k a d₀ d₁ d₂ d₃ d₄ d₅ d₆ d₇ => entry k a ⟨d₀, d₁, d₂, d₃, d₄, d₅, d₆, d₇⟩) fun b l r l₀ l₁ l₂ l₃ l₄ l₅ l₆ l₇ r₀ r₁ r₂ r₃ r₄ r₅ r₆ r₇ =>
    fork b l r ⟨l₀, l₁, l₂, l₃, l₄, l₅, l₆, l₇⟩ ⟨r₀, r₁, r₂, r₃, r₄, r₅, r₆, r₇⟩

@[simp] theorem closest_mkEntry : (mkEntry k a d).closest x = (k, a) := rfl
@[simp] theorem closest_mkFork : (mkFork b l r dl dr).closest x = if bitAt x b then r.closest x else l.closest x := rfl

/-- The entries, in the order of their labels. Only proofs use this. -/
def toList : Trie κ α → List (κ × α)
  | entry k a .. => [(k, a)]
  | fork _ l r .. => l.toList ++ r.toList

@[simp] theorem toList_mkEntry : (mkEntry k a d).toList = [(k, a)] := rfl
@[simp] theorem toList_mkFork : (mkFork b l r dl dr).toList = l.toList ++ r.toList := rfl

theorem before_eq (rest : List (κ × α)) (t : Trie κ α) : before rest t = t.toList ++ rest := by
  induction t generalizing rest with
  | entry => rfl
  | fork b l r dl dr hl hr =>
    show before (before rest r) l = _
    rw [hl, hr, toList_mkFork, List.append_assoc]

theorem toList_ne_nil (t : Trie κ α) : t.toList ≠ [] := by
  induction t with
  | entry => simp
  | fork => simp [*]

theorem foldl_eq {β : Type} (f : β → κ → α → β) (init : β) (t : Trie κ α) :
    t.foldl f init = t.toList.foldl (fun b e => f b e.1 e.2) init := by
  induction t generalizing init with
  | entry => rfl
  | fork b l r dl dr hl hr =>
    show r.foldl f (l.foldl f init) = _
    rw [hl, hr, toList_mkFork, List.foldl_append]

theorem closest_mem (x : ByteArray) (t : Trie κ α) : t.closest x ∈ t.toList := by
  induction t with
  | entry => simp
  | fork => rw [closest_mkFork]; split <;> simp [*]

section
variable [ToLabel κ]

/-- The labels, in ascending order. -/
def labels (t : Trie κ α) : List ByteArray := t.toList.map (toLabel ·.1)

@[simp] theorem labels_mkEntry : (mkEntry k a d).labels = [toLabel k] := rfl
@[simp] theorem labels_mkFork : (mkFork b l r dl dr).labels = l.labels ++ r.labels := by simp [labels]

theorem mem_labels {e : κ × α} (h : e ∈ t.toList) : toLabel e.1 ∈ t.labels := List.mem_map_of_mem h
theorem exists_label (t : Trie κ α) : ∃ x, x ∈ t.labels := List.exists_mem_of_ne_nil _ (by simp [labels, toList_ne_nil])

variable [ToHashTree α]

@[simp] theorem toHashTree_mkEntry : (mkEntry k a d).toHashTree = .labeled (toLabel k) (IC.toHashTree a) := rfl
@[simp] theorem toHashTree_mkFork : (mkFork b l r dl dr).toHashTree = .fork l.toHashTree r.toHashTree := rfl

/-! ## The invariant -/

/-- The trees that the operations make. Each entry has the hash of its value, and each fork those of its two parts. The
labels in one part differ from those in the other at the bit of the fork for the first time. -/
def Valid : Trie κ α → Prop
  | entry _ a d₀ d₁ d₂ d₃ d₄ d₅ d₆ d₇ => ⟨d₀, d₁, d₂, d₃, d₄, d₅, d₆, d₇⟩ = (IC.toHashTree a).digest
  | fork b l r l₀ l₁ l₂ l₃ l₄ l₅ l₆ l₇ r₀ r₁ r₂ r₃ r₄ r₅ r₆ r₇ =>
    l.Valid ∧ r.Valid ∧
    ⟨l₀, l₁, l₂, l₃, l₄, l₅, l₆, l₇⟩ = l.toHashTree.digest ∧ ⟨r₀, r₁, r₂, r₃, r₄, r₅, r₆, r₇⟩ = r.toHashTree.digest ∧
    ∀ x ∈ l.labels, ∀ y ∈ r.labels, Agree b x y ∧ bitAt x b = false ∧ bitAt y b = true

@[simp] theorem valid_mkEntry : (mkEntry k a d).Valid ↔ d = (IC.toHashTree a).digest := Iff.rfl
@[simp] theorem valid_mkFork : (mkFork b l r dl dr).Valid ↔
    l.Valid ∧ r.Valid ∧ dl = l.toHashTree.digest ∧ dr = r.toHashTree.digest ∧
    ∀ x ∈ l.labels, ∀ y ∈ r.labels, Agree b x y ∧ bitAt x b = false ∧ bitAt y b = true := Iff.rfl

/-- All labels in a fork have the same bits before its own. -/
theorem Valid.agree (h : (mkFork b l r dl dr).Valid) {x y : ByteArray}
    (hx : x ∈ (mkFork b l r dl dr).labels) (hy : y ∈ (mkFork b l r dl dr).labels) : Agree b x y := by
  have ⟨_, _, _, _, bits⟩ := valid_mkFork.1 h
  have ⟨u, hu⟩ := l.exists_label
  have ⟨v, hv⟩ := r.exists_label
  rw [labels_mkFork, List.mem_append] at hx hy
  have to_v {x : ByteArray} (hx : x ∈ l.labels ∨ x ∈ r.labels) : Agree b x v := by
    rcases hx with hx | hx
    · exact (bits x hx v hv).1
    · exact (bits u hu x hx).1.symm.trans (bits u hu v hv).1
  exact (to_v hx).trans (to_v hy).symm

theorem Valid.ascending (h : t.Valid) : t.labels.Pairwise (compare · · = .lt) := by
  induction t with
  | entry => simp
  | fork b l r dl dr hl hr =>
    have ⟨vl, vr, _, _, bits⟩ := valid_mkFork.1 h
    rw [labels_mkFork, List.pairwise_append]
    exact ⟨hl vl, hr vr, fun x hx y hy => have ⟨agree, h₀, h₁⟩ := bits x hx y hy; agree.compare_eq_lt h₀ h₁⟩

theorem Valid.closest_eq (h : t.Valid) {e : κ × α} (he : e ∈ t.toList) : t.closest (toLabel e.1) = e := by
  induction t with
  | entry => simpa using (List.mem_singleton.1 he).symm
  | fork b l r dl dr hl hr =>
    have ⟨vl, vr, _, _, bits⟩ := valid_mkFork.1 h
    rcases List.mem_append.1 he with he | he
    · have ⟨y, hy⟩ := r.exists_label
      simp [(bits _ (mem_labels he) y hy).2.1, hl vl he]
    · have ⟨y, hy⟩ := l.exists_label
      simp [(bits y hy _ (mem_labels he)).2.2, hr vr he]

/-- If a label differs from the closest one before the bit of a fork, it differs from all labels there. -/
theorem Valid.difference_all (h : (mkFork b l r dl dr).Valid) {d : Nat}
    (hd : IsDifference x (toLabel ((mkFork b l r dl dr).closest x).1) (some d)) (lt : d < b) :
    ∀ y ∈ (mkFork b l r dl dr).labels, IsDifference x y (some d) := fun _ hy =>
  have agree := h.agree (mem_labels (closest_mem ..)) hy
  ⟨hd.1.trans (agree.mono (Nat.le_of_lt lt)), agree d lt ▸ hd.2⟩

/-- And if not, it agrees with all of them up to there. -/
theorem Valid.agree_all (h : (mkFork b l r dl dr).Valid) {d : Option Nat}
    (hd : IsDifference x (toLabel ((mkFork b l r dl dr).closest x).1) d) (ge : ∀ n ∈ d, b ≤ n) :
    ∀ y ∈ (mkFork b l r dl dr).labels, Agree b x y := fun _ hy => by
  have agree := h.agree (mem_labels (closest_mem x _)) hy
  cases d with
  | none => rw [show x = _ from hd]; exact agree
  | some d => exact (hd.1.mono (ge d rfl)).trans agree

theorem Valid.get?_eq_some (h : t.Valid) : t.get? x = some a ↔ ∃ k, (k, a) ∈ t.toList ∧ toLabel k = x := by
  have mem := t.closest_mem x
  simp only [get?]
  constructor
  · intro eq
    split at eq
    · next hx => cases eq; exact ⟨_, mem, by simpa using hx⟩
    · contradiction
  · rintro ⟨k, he, rfl⟩
    simp [h.closest_eq he]

/-- Trees with the same entries are the same. -/
theorem Valid.toList_inj {t t' : Trie κ α} (h : t.Valid) (h' : t'.Valid) (eq : t.toList = t'.toList) : t = t' := by
  induction t generalizing t' with
  | entry k a d =>
    cases t' using ind with
    | entry =>
      obtain ⟨rfl, rfl⟩ : k = _ ∧ a = _ := by simpa using eq
      rw [valid_mkEntry.1 h, valid_mkEntry.1 h']
    | fork b l r =>
      have := congrArg List.length eq
      have := List.length_pos_iff.2 l.toList_ne_nil
      have := List.length_pos_iff.2 r.toList_ne_nil
      simp at *; omega
  | fork b l r dl dr hl hr =>
    cases t' using ind with
    | entry =>
      have := congrArg List.length eq
      have := List.length_pos_iff.2 l.toList_ne_nil
      have := List.length_pos_iff.2 r.toList_ne_nil
      simp at *; omega
    | fork b' l' r' dl' dr' =>
      -- A label of `l` and one of `r` differ at `b`, so they cannot agree up to there in the other tree.
      have le {b b' : Nat} {l r l' r' : Trie κ α} {dl dr dl' dr' : Digest} (h : (mkFork b l r dl dr).Valid) (h' : (mkFork b' l' r' dl' dr').Valid)
          (eq : (mkFork b l r dl dr).labels = (mkFork b' l' r' dl' dr').labels) : b' ≤ b := by
        have ⟨x, hx⟩ := l.exists_label
        have ⟨y, hy⟩ := r.exists_label
        have ⟨_, h₀, h₁⟩ := (valid_mkFork.1 h).2.2.2.2 x hx y hy
        refine Nat.le_of_not_lt fun lt => ?_
        have := h'.agree (eq ▸ by simp [hx] : x ∈ _) (eq ▸ by simp [hy] : y ∈ _) b lt
        simp [h₀, h₁] at this
      have eq' : (mkFork b l r dl dr).labels = (mkFork b' l' r' dl' dr').labels := by simp only [labels, eq]
      obtain rfl : b = b' := Nat.le_antisymm (le h' h eq'.symm) (le h h' eq')
      have ⟨vl, vr, hdl, hdr, bits⟩ := valid_mkFork.1 h
      have ⟨vl', vr', hdl', hdr', bits'⟩ := valid_mkFork.1 h'
      have part {l r : Trie κ α} (bits : ∀ x ∈ l.labels, ∀ y ∈ r.labels, Agree b x y ∧ bitAt x b = false ∧ bitAt y b = true) :
          (l.toList ++ r.toList).filter (fun e => !bitAt (toLabel e.1) b) = l.toList ∧
          (l.toList ++ r.toList).filter (fun e => bitAt (toLabel e.1) b) = r.toList := by
        have ⟨x, hx⟩ := l.exists_label
        have ⟨y, hy⟩ := r.exists_label
        have zero (e : κ × α) (he : e ∈ l.toList) := (bits _ (mem_labels he) y hy).2.1
        have one (e : κ × α) (he : e ∈ r.toList) := (bits x hx _ (mem_labels he)).2.2
        have h₁ : l.toList.filter (fun e => !bitAt (toLabel e.1) b) = l.toList := List.filter_eq_self.2 fun e he => by simp [zero e he]
        have h₂ : r.toList.filter (fun e => !bitAt (toLabel e.1) b) = [] := List.filter_eq_nil_iff.2 fun e he => by simp [one e he]
        have h₃ : l.toList.filter (fun e => bitAt (toLabel e.1) b) = [] := List.filter_eq_nil_iff.2 fun e he => by simp [zero e he]
        have h₄ : r.toList.filter (fun e => bitAt (toLabel e.1) b) = r.toList := List.filter_eq_self.2 fun e he => by simp [one e he]
        simp [h₁, h₂, h₃, h₄]
      simp only [toList_mkFork] at eq
      obtain rfl := hl vl vl' (by rw [← (part bits).1, eq, (part bits').1])
      obtain rfl := hr vr vr' (by rw [← (part bits).2, eq, (part bits').2])
      rw [hdl, hdr, hdl', hdr']

end

end IC.CertifiedMap.Trie

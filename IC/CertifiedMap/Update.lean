import IC.CertifiedMap.Valid

/-!
What inserting and removing does to a tree: it stays valid, and has the right entries.
-/

namespace IC.CertifiedMap.Trie

variable {κ α : Type} [ToLabel κ] {k : κ} {a : α} {b : Nat} {l r t : Trie κ α} {dl dr : Digest}

/-! ## Insertion -/

/-- Entries with one more, or with another one at its label. -/
def insertInto (k : κ) (a : α) (l : List (κ × α)) : List (κ × α) :=
  l.filter (fun e => compare (toLabel e.1) (toLabel k) == .lt) ++ (k, a) :: l.filter (fun e => compare (toLabel e.1) (toLabel k) == .gt)

theorem insertInto_right {l r : List (κ × α)} (h : ∀ e ∈ l, compare (toLabel e.1) (toLabel k) = .lt) :
    insertInto k a (l ++ r) = l ++ insertInto k a r := by
  have h₁ : l.filter (fun e => compare (toLabel e.1) (toLabel k) == .lt) = l := List.filter_eq_self.2 fun e he => by simp [h e he]
  have h₂ : l.filter (fun e => compare (toLabel e.1) (toLabel k) == .gt) = [] := List.filter_eq_nil_iff.2 fun e he => by simp [h e he]
  simp [insertInto, h₁, h₂]

theorem insertInto_left {l r : List (κ × α)} (h : ∀ e ∈ r, compare (toLabel e.1) (toLabel k) = .gt) :
    insertInto k a (l ++ r) = insertInto k a l ++ r := by
  have h₁ : r.filter (fun e => compare (toLabel e.1) (toLabel k) == .gt) = r := List.filter_eq_self.2 fun e he => by simp [h e he]
  have h₂ : r.filter (fun e => compare (toLabel e.1) (toLabel k) == .lt) = [] := List.filter_eq_nil_iff.2 fun e he => by simp [h e he]
  simp [insertInto, h₁, h₂]

theorem mem_insertInto {l : List (κ × α)} {e : κ × α} :
    e ∈ insertInto k a l ↔ e = (k, a) ∨ e ∈ l ∧ toLabel e.1 ≠ toLabel k := by
  have : toLabel e.1 ≠ toLabel k ↔ compare (toLabel e.1) (toLabel k) = .lt ∨ compare (toLabel e.1) (toLabel k) = .gt := by
    rw [Ne, ← Std.LawfulEqOrd.compare_eq_iff_eq (α := ByteArray)]
    cases compare (toLabel e.1) (toLabel k) <;> simp
  simp only [insertInto, List.mem_append, List.mem_cons, List.mem_filter, beq_iff_eq, this]
  constructor
  · rintro (⟨h, h'⟩ | h | ⟨h, h'⟩) <;> simp [*]
  · rintro (h | ⟨h, h' | h'⟩) <;> simp [*]

variable [ToHashTree α] {result : Trie κ α × Digest}

/-- A tree with one entry. -/
def single (k : κ) (a : α) : Trie κ α := mkEntry k a (ToHashTree.digest a)

omit [ToLabel κ] in
@[simp] theorem toList_single : (single k a).toList = [(k, a)] := rfl
@[simp] theorem labels_single : (single k a).labels = [toLabel k] := rfl
@[simp] theorem valid_single : (single k a).Valid := (ToHashTree.digest a).2

/-- The tree and the hash are what comes out if an entry is inserted into `t`. -/
structure Inserted (k : κ) (a : α) (t : Trie κ α) (result : Trie κ α × Digest) : Prop where
  valid : result.1.Valid
  digest : result.2 = result.1.toHashTree.digest
  toList : result.1.toList = insertInto k a t.toList

namespace Inserted

theorem mem_labels (h : Inserted k a t result) {x : ByteArray} (hx : x ∈ result.1.labels) : x = toLabel k ∨ x ∈ t.labels := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  rw [h.toList, mem_insertInto] at he
  rcases he with rfl | ⟨he, _⟩
  · exact .inl rfl
  · exact .inr (Trie.mem_labels he)

/-- The new entry is in the right part of a fork. -/
theorem right (h : (mkFork b l r dl dr).Valid) (hb : bitAt (toLabel k) b = true)
    (agree : ∀ x ∈ l.labels, Agree b x (toLabel k)) (hr : Inserted k a r result) :
    Inserted k a (mkFork b l r dl dr) (mkFork b l result.1 dl result.2, HashTree.forkDigest dl result.2) := by
  have ⟨vl, vr, hdl, hdr, bits⟩ := valid_mkFork.1 h
  have ⟨y, hy⟩ := r.exists_label
  have zero (x : ByteArray) (hx : x ∈ l.labels) := (bits x hx y hy).2.1
  refine ⟨valid_mkFork.2 ⟨vl, hr.valid, hdl, hr.digest, fun x hx y hy => ?_⟩, ?_, ?_⟩
  · rcases hr.mem_labels hy with rfl | hy
    · exact ⟨agree x hx, zero x hx, hb⟩
    · exact bits x hx y hy
  · simp [HashTree.digest, ← hdl, ← hr.digest]
  · rw [toList_mkFork, toList_mkFork, hr.toList, insertInto_right]
    exact fun e he => (agree _ (Trie.mem_labels he)).compare_eq_lt (zero _ (Trie.mem_labels he)) hb

/-- The new entry is in the left part of a fork. -/
theorem left (h : (mkFork b l r dl dr).Valid) (hb : bitAt (toLabel k) b = false)
    (agree : ∀ x ∈ r.labels, Agree b (toLabel k) x) (hl : Inserted k a l result) :
    Inserted k a (mkFork b l r dl dr) (mkFork b result.1 r result.2 dr, HashTree.forkDigest result.2 dr) := by
  have ⟨vl, vr, hdl, hdr, bits⟩ := valid_mkFork.1 h
  have ⟨x, hx⟩ := l.exists_label
  have one (y : ByteArray) (hy : y ∈ r.labels) := (bits x hx y hy).2.2
  refine ⟨valid_mkFork.2 ⟨hl.valid, vr, hl.digest, hdr, fun x hx y hy => ?_⟩, ?_, ?_⟩
  · rcases hl.mem_labels hx with rfl | hx
    · exact ⟨agree y hy, hb, one y hy⟩
    · exact bits x hx y hy
  · simp [HashTree.digest, ← hdr, ← hl.digest]
  · rw [toList_mkFork, toList_mkFork, hl.toList, insertInto_left]
    intro e he
    rw [Std.OrientedOrd.eq_swap, (agree _ (Trie.mem_labels he)).compare_eq_lt hb (one _ (Trie.mem_labels he))]; rfl

/-- The new entry differs from all others at the same bit. -/
theorem top {d : Nat} (h : t.Valid) (diff : ∀ x ∈ t.labels, IsDifference (toLabel k) x (some d)) :
    let (new, dn, dt) := (single k a, (single k a).toHashTree.digest, t.toHashTree.digest)
    Inserted k a t (if bitAt (toLabel k) d then (mkFork d t new dt dn, HashTree.forkDigest dt dn)
      else (mkFork d new t dn dt, HashTree.forkDigest dn dt)) := by
  have side (e : κ × α) (he : e ∈ t.toList) := (diff _ (Trie.mem_labels he)).compare_eq
  dsimp only
  split
  · next hk =>
    refine ⟨valid_mkFork.2 ⟨h, valid_single, rfl, rfl, ?_⟩, rfl, ?_⟩
    · simpa using fun x hx => have ⟨agree, ne⟩ := diff x hx; ⟨agree.symm, by simpa [hk] using ne.symm, hk⟩
    · simpa [insertInto] using (insertInto_right (a := a) (r := []) fun e he => by simp [side e he, hk]).symm
  · next hk =>
    refine ⟨valid_mkFork.2 ⟨valid_single, h, rfl, rfl, ?_⟩, rfl, ?_⟩
    · simpa using fun x hx => have ⟨agree, ne⟩ := diff x hx; ⟨agree, by simpa using hk, by simpa [hk] using ne.symm⟩
    · simpa [insertInto] using (insertInto_left (a := a) (l := []) fun e he => by simp [side e he, hk]).symm

end Inserted

theorem Valid.replace (h : t.Valid) (hk : toLabel (t.closest (toLabel k)).1 = toLabel k) :
    Inserted k a t (Trie.replace (toLabel k) (single k a) (single k a).toHashTree.digest t) := by
  induction t with
  | entry k' a' =>
    refine ⟨valid_single, rfl, ?_⟩
    have : compare (toLabel k') (toLabel k) = .eq := Std.LawfulEqOrd.compare_eq_iff_eq.2 (by simpa using hk)
    show [(k, a)] = _
    simp [insertInto, this]
  | fork b l r dl dr hl hr =>
    have ⟨vl, vr, _, _, bits⟩ := valid_mkFork.1 h
    show Inserted k a _ (if bitAt (toLabel k) b then _ else _)
    rw [closest_mkFork] at hk
    split at hk
    · next hb =>
      rw [ite_eq_left hb]
      exact (hr vr hk).right h hb fun x hx => (bits x hx _ (hk ▸ mem_labels (closest_mem ..))).1
    · next hb =>
      rw [ite_eq_right hb]
      exact (hl vl hk).left h (by simpa using hb) fun y hy => (bits _ (hk ▸ mem_labels (closest_mem ..)) y hy).1

theorem Valid.add {d : Nat} (h : t.Valid) (hd : IsDifference (toLabel k) (toLabel (t.closest (toLabel k)).1) (some d)) :
    Inserted k a t (Trie.add (toLabel k) d (single k a) (single k a).toHashTree.digest t t.toHashTree.digest) := by
  induction t with
  | entry k' a' => exact Inserted.top h (by simpa using hd)
  | fork b l r dl dr hl hr =>
    have ⟨vl, vr, hdl, hdr, bits⟩ := valid_mkFork.1 h
    show Inserted k a _ (if d < b then _ else if bitAt (toLabel k) b then _ else _)
    split
    · next lt => exact Inserted.top h (h.difference_all hd lt)
    · next ge =>
      have agree := h.agree_all hd (by simpa using ge)
      rw [labels_mkFork] at agree
      rw [closest_mkFork] at hd
      split
      · next hb =>
        rw [ite_eq_left hb] at hd
        have ih := hr vr hd; rw [← hdr] at ih
        exact ih.right h hb fun x hx => (agree x (List.mem_append_left _ hx)).symm
      · next hb =>
        rw [ite_eq_right hb] at hd
        have ih := hl vl hd; rw [← hdl] at ih
        exact ih.left h (by simpa using hb) fun y hy => agree y (List.mem_append_right _ hy)

omit [ToLabel κ] in
theorem length_replace {x : ByteArray} {d : Digest} : (Trie.replace x (single k a) d t).1.toList.length = t.toList.length := by
  induction t with
  | entry => rfl
  | fork b l r dl dr hl hr =>
    show (if bitAt x b then _ else _ : Trie κ α × Digest).1.toList.length = _
    split <;> simp [hl, hr]

omit [ToLabel κ] in
theorem length_add {x : ByteArray} {bit : Nat} {d here : Digest} :
    (Trie.add x bit (single k a) d t here).1.toList.length = t.toList.length + 1 := by
  induction t generalizing here with
  | entry =>
    show (if bitAt x bit then _ else _ : Trie κ α × Digest).1.toList.length = _
    split <;> rfl
  | fork b l r dl dr hl hr =>
    show (if bit < b then (if bitAt x bit then _ else _) else if bitAt x b then _ else _ : Trie κ α × Digest).1.toList.length = _
    split
    · split <;> simp <;> omega
    · split <;> simp [hl, hr] <;> omega

/-! ## Removal -/

/-- What comes out if the entry with label `x` is removed from `t`. -/
def Removed (x : ByteArray) (t : Trie κ α) : Option (Trie κ α × Digest) → Prop
  | none => t.toList.filter (fun e => toLabel e.1 != x) = [] ∧ t.toList.length = 1
  | some (t', d) => t'.Valid ∧ d = t'.toHashTree.digest ∧ t'.toList = t.toList.filter (fun e => toLabel e.1 != x) ∧
    t'.toList.length + 1 = t.toList.length

theorem Valid.remove (h : t.Valid) {x : ByteArray} (hx : toLabel (t.closest x).1 = x) : Removed x t (t.remove x) := by
  induction t with
  | entry k a => simpa [show Trie.remove x (mkEntry k a _) = none from rfl, Removed] using hx
  | fork b l r dl dr hl hr =>
    have ⟨vl, vr, hdl, hdr, bits⟩ := valid_mkFork.1 h
    have same {t : Trie κ α} (ne : ∀ y ∈ t.labels, y ≠ x) : t.toList.filter (fun e => toLabel e.1 != x) = t.toList :=
      List.filter_eq_self.2 fun e he => by simpa using ne _ (mem_labels he)
    have sub {t t' : Trie κ α} (eq : t'.toList = t.toList.filter (fun e => toLabel e.1 != x)) {y : ByteArray} (hy : y ∈ t'.labels) : y ∈ t.labels := by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
      exact mem_labels (List.mem_filter.1 (eq ▸ he)).1
    show Removed x _ (if bitAt x b then (match r.remove x with | none => _ | some (r, dr) => _)
      else match l.remove x with | none => _ | some (l, dl) => _)
    rw [closest_mkFork] at hx
    split at hx
    · next hb =>
      have eq := same (t := l) fun y hy eq => by
        have := (bits y hy _ (mem_labels (r.closest_mem x))).2.1
        simp [eq, hb] at this
      have ih := hr vr hx
      rw [ite_eq_left hb]
      split
      · next h => rw [h] at ih; exact ⟨vl, hdl, by simp [eq, ih.1], by simp [ih.2]⟩
      · next r' dr' h =>
        rw [h] at ih
        have ⟨vr', hdr', eq', length⟩ := ih
        exact ⟨valid_mkFork.2 ⟨vl, vr', hdl, hdr', fun y hy z hz => bits y hy z (sub eq' hz)⟩, by simp [HashTree.digest, hdl, hdr'],
          by simp [eq, eq'], by simp; omega⟩
    · next hb =>
      have eq := same (t := r) fun y hy eq => by
        have := (bits _ (mem_labels (l.closest_mem x)) y hy).2.2
        simp [eq, hb] at this
      have ih := hl vl hx
      rw [ite_eq_right hb]
      split
      · next h => rw [h] at ih; exact ⟨vr, hdr, by simp [eq, ih.1], by simp [ih.2]; omega⟩
      · next l' dl' h =>
        rw [h] at ih
        have ⟨vl', hdl', eq', length⟩ := ih
        exact ⟨valid_mkFork.2 ⟨vl', vr, hdl', hdr, fun y hy z hz => bits y (sub eq' hy) z hz⟩, by simp [HashTree.digest, hdr, hdl'],
          by simp [eq, eq'], by simp; omega⟩

/-! ## Joining -/

/-- Trees that wait for what is to the right of them, the last one first. Each has the bit at which it will differ from that,
and from the last label, `x`. All bits are lower than `n`. -/
def Waiting (x : ByteArray) : Nat → List (Nat × Trie κ α × Digest) → Prop
  | _, [] => True
  | n, (b, l, dl) :: before => b < n ∧ l.Valid ∧ dl = l.toHashTree.digest ∧ bitAt x b = true ∧
    (∀ y ∈ l.labels, Agree b y x ∧ bitAt y b = false) ∧ Waiting x b before

/-- The entries of the trees that wait. -/
def waiting : List (Nat × Trie κ α × Digest) → List (κ × α)
  | [] => []
  | (_, l, _) :: before => waiting before ++ l.toList

/-- Another label can take the place of the last one if it agrees with that before all bits. -/
theorem Waiting.congr {x y : ByteArray} {n : Nat} {before : List (Nat × Trie κ α × Digest)} (h : Waiting x n before) (agree : Agree n x y) :
    Waiting y n before := by
  induction before generalizing n with
  | nil => trivial
  | cons e before ih =>
    have ⟨lt, hl, hdl, hb, bits, rest⟩ := h
    exact ⟨lt, hl, hdl, agree _ lt ▸ hb, fun z hz => ⟨(bits z hz).1.trans (agree.mono (Nat.le_of_lt lt)), (bits z hz).2⟩,
      ih rest (agree.mono (Nat.le_of_lt lt))⟩

theorem Valid.join {bit n : Nat} {x : ByteArray} {d : Digest} {before : List (Nat × Trie κ α × Digest)} (h : t.Valid)
    (hd : d = t.toHashTree.digest) (agree : ∀ y ∈ t.labels, Agree n y x) (hw : Waiting x n before) (hn : bit ≤ n) :
    let (t', d', before') := Trie.join bit t d before
    t'.Valid ∧ d' = t'.toHashTree.digest ∧ Waiting x bit before' ∧ waiting before' ++ t'.toList = waiting before ++ t.toList ∧
    ∀ m ≤ n, (∀ b ≥ bit, bitAt x b = true → m ≤ b) → ∀ y ∈ t'.labels, Agree m y x := by
  induction before generalizing t d n with
  | nil => exact ⟨h, hd, trivial, rfl, fun m hm _ y hy => (agree y hy).mono hm⟩
  | cons e before ih =>
    obtain ⟨b, l, dl⟩ := e
    have ⟨lt, hl, hdl, hb, bits, rest⟩ := hw
    rw [Trie.join]
    by_cases lt' : b < bit
    · rw [ite_eq_left lt']
      exact ⟨h, hd, ⟨lt', hl, hdl, hb, bits, rest⟩, rfl, fun m hm _ y hy => (agree y hy).mono hm⟩
    · rw [ite_eq_right lt']
      have ge := Nat.le_of_not_lt lt'
      have valid : (mkFork b l t dl d).Valid := valid_mkFork.2 ⟨hl, h, hdl, hd, fun y hy z hz =>
        ⟨(bits y hy).1.trans ((agree z hz).mono (Nat.le_of_lt lt)).symm, (bits y hy).2, (agree z hz b lt).trans hb⟩⟩
      have ⟨h₁, h₂, h₃, h₄, h₅⟩ := ih (d := HashTree.forkDigest dl d) valid (by simp [HashTree.digest, hdl, hd]) (fun y hy => by
        rw [labels_mkFork, List.mem_append] at hy
        rcases hy with hy | hy
        · exact (bits y hy).1
        · exact (agree y hy).mono (Nat.le_of_lt lt)) rest ge
      exact ⟨h₁, h₂, h₃, by simpa [waiting] using h₄, fun m _ hm => h₅ m (hm b ge hb) hm⟩

/-- With bit 0, all of them are joined. -/
theorem Waiting.nil_of_zero {x : ByteArray} {before : List (Nat × Trie κ α × Digest)} (h : Waiting x 0 before) : before = [] := by
  cases before with
  | nil => rfl
  | cons => exact absurd h.1 (Nat.not_lt_zero _)

/-- What holds while entries come in ascending order: `t` has the last one, with label `x`, and `before` the others. -/
structure Ascending (x : ByteArray) (t : Trie κ α) (d : Digest) (before : List (Nat × Trie κ α × Digest)) (size : Nat) : Prop where
  valid : t.Valid
  digest : d = t.toHashTree.digest
  labels : t.labels = [x]
  waits : ∃ n, Waiting x n before
  size_eq : size = (waiting before ++ t.toList).length

namespace Ascending

variable {x y : ByteArray} {d : Digest} {before : List (Nat × Trie κ α × Digest)} {size : Nat}

theorem agree (h : Ascending x t d before size) (n : Nat) : ∀ y ∈ t.labels, Agree n y x := by
  rw [h.labels]; intro y hy; rw [List.mem_singleton.1 hy]; exact .refl

/-- The whole tree. -/
theorem join (h : Ascending x t d before size) : let (t', d', _) := Trie.join 0 t d before
    t'.Valid ∧ d' = t'.toHashTree.digest ∧ t'.toList = waiting before ++ t.toList := by
  have ⟨n, hw⟩ := h.waits
  have ⟨h₁, h₂, h₃, h₄, _⟩ := h.valid.join h.digest (h.agree n) hw (Nat.zero_le _)
  exact ⟨h₁, h₂, by simpa [h₃.nil_of_zero, waiting] using h₄⟩

theorem single {k : κ} {a : α} : Ascending (toLabel k) (Trie.single k a) (Trie.single k a).toHashTree.digest [] 1 :=
  ⟨valid_single, rfl, rfl, ⟨0, trivial⟩, rfl⟩

/-- One more entry, after all others. -/
theorem add {k : κ} {a : α} {bit : Nat} (h : Ascending x t d before size) (hd : IsDifference x (toLabel k) (some bit))
    (hk : bitAt (toLabel k) bit = true) : let (t', d', before') := Trie.join bit t d before
    Ascending (toLabel k) (Trie.single k a) (Trie.single k a).toHashTree.digest ((bit, t', d') :: before') (size + 1) ∧
    waiting ((bit, t', d') :: before') = waiting before ++ t.toList := by
  have ⟨n, hw⟩ := h.waits
  have hx : bitAt x bit = false := by simpa [hk] using hd.2
  -- The bits of trees that wait can be larger than `bit`, but `n` has to be as well.
  have mono {n m : Nat} (hm : n ≤ m) (hw : Waiting x n before) : Waiting x m before := by
    cases before with
    | nil => trivial
    | cons => exact ⟨Nat.lt_of_lt_of_le hw.1 hm, hw.2⟩
  have ⟨h₁, h₂, h₃, h₄, h₅⟩ := h.valid.join (bit := bit) (n := n + bit + 1) h.digest (h.agree _) (mono (by omega) hw) (by omega)
  have agree := h₅ (bit + 1) (by omega) fun b hb hb' => by
    have : b ≠ bit := by rintro rfl; simp [hx] at hb'
    omega
  refine ⟨⟨valid_single, rfl, rfl, ⟨bit + 1, Nat.lt_succ_self _, h₁, h₂, hk, fun y hy => ?_, h₃.congr hd.1⟩, ?_⟩, h₄⟩
  · exact ⟨((agree y hy).mono (Nat.le_succ _)).trans hd.1, (agree y hy bit (Nat.lt_succ_self _)).trans hx⟩
  · rw [h.size_eq, ← h₄]; simp [waiting]; omega

end Ascending

end IC.CertifiedMap.Trie

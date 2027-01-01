import IC.Http.Tree
import IC.CertifiedMap.Laws

/-!
What a site has after each change.
-/

namespace IC.Http.Internal

/-- A path whose segments are not `<$>` or `<*>`, which mean something else in the tree. Browsers write them as `%3C$%3E`. -/
def _root_.IC.Http.Path.Plain (path : Path) : Prop := ∀ s ∈ path, s ≠ "<$>" ∧ s ≠ "<*>"
instance (path : Path) : Decidable path.Plain := inferInstanceAs (Decidable (∀ s ∈ path, _))

/-- A place that a site has room for. -/
def Place.Fits (p : Place) : Prop := p.path.Plain ∧ p.path.length ≤ Path.maxDepth
instance (p : Place) : Decidable p.Fits := inferInstanceAs (Decidable (_ ∧ _))

namespace Folder

/-! ## Labels -/

/-- Labels that begin with segments and end with `<$>` or `<*>`. -/
def IsPlace (labels : List String) : Prop :=
  ∃ path last, labels = path ++ [last] ∧ (∀ s ∈ path, s ≠ "<$>" ∧ s ≠ "<*>") ∧ (last = "<$>" ∨ last = "<*>")

theorem IsPlace.ne_nil {labels : List String} (h : IsPlace labels) : labels ≠ [] := by
  obtain ⟨path, last, rfl, _⟩ := h; simp

theorem IsPlace.tail {label next : String} {labels : List String} (h : IsPlace (label :: next :: labels)) :
    (label ≠ "<$>" ∧ label ≠ "<*>") ∧ IsPlace (next :: labels) := by
  obtain ⟨path, last, eq, inner, hlast⟩ := h
  cases path with
  | nil => simp at eq
  | cons s path =>
    simp only [List.cons_append, List.cons.injEq] at eq
    obtain ⟨rfl, eq⟩ := eq
    exact ⟨inner label (by simp), path, last, eq, fun s hs => inner s (by simp [hs]), hlast⟩

theorem IsPlace.single {label : String} (h : IsPlace [label]) : label = "<$>" ∨ label = "<*>" := by
  obtain ⟨path, last, eq, _, hlast⟩ := h
  cases path with
  | nil => simp at eq; exact eq ▸ hlast
  | cons s path => simp at eq

/-! ## What may be at a label -/

/-- At `<$>` and `<*>` there may be an entry, and elsewhere a folder. -/
def Allowed (sane : φ → Prop) (label : String) : Option (Node φ) → Prop
  | none => True
  | some (.entry _) => label = "<$>" ∨ label = "<*>"
  | some (.folder below) => label ≠ "<$>" ∧ label ≠ "<*>" ∧ sane below

/-- A folder as it should be. None is so deep that there is no room in it. -/
def Sane : {n : Nat} → Folder n → Prop
  | 0, _ => False
  | n + 1, (t : Map n) => ∀ label : String, Allowed (Sane (n := n)) label t[label]?

theorem sane_empty (n : Nat) : Sane (∅ : Folder (n + 1)) := fun label => by
  show Allowed _ label (∅ : Map n)[label]?
  rw [CertifiedMap.getElem?_empty]; trivial

/-- What `insert` puts at a place leaves the folder as it should be. -/
theorem Sane.insert : {n : Nat} → {t : Folder n} → t.Sane → {labels : List String} → labels.length ≤ n → IsPlace labels → (e : Entry) →
    (t.insert labels e).Sane
  | _ + 1, _, _, [], _, place, _ => absurd rfl place.ne_nil
  | n + 1, (t : Map n), sane, [last], _, place, e => fun label => by
    show Allowed _ label (CertifiedMap.insert t last (.entry e))[label]?
    rw [CertifiedMap.getElem?_insert]
    split
    · next eq => rw [← toLabel_inj.1 eq]; exact place.single
    · exact sane label
  | n + 2, (t : Map (n + 1)), sane, s :: next :: labels, short, place, e => fun label => by
    show Allowed _ label (CertifiedMap.insert t s (.folder (Folder.insert _ (next :: labels) e)))[label]?
    rw [CertifiedMap.getElem?_insert]
    split
    · next eq =>
      rw [← toLabel_inj.1 eq]
      have ⟨⟨h₁, h₂⟩, inner⟩ := place.tail
      refine ⟨h₁, h₂, Sane.insert ?_ (Nat.le_of_succ_le_succ short) inner e⟩
      have here := sane s
      generalize t[s]? = at? at here ⊢
      match at?, here with
      | none, _ => exact sane_empty n
      | some (.entry _), _ => exact sane_empty n
      | some (.folder below), h => exact h.2.2
    · exact sane label
  | 1, _, _, _ :: _ :: _, short, _, _ => by simp at short

theorem Sane.erase : {n : Nat} → {t : Folder n} → t.Sane → (labels : List String) → (t.erase labels).Sane
  | _ + 1, _, sane, [] => sane
  | n + 1, (t : Map n), sane, [last] => fun label => by
    show Allowed _ label (CertifiedMap.erase t last)[label]?
    rw [CertifiedMap.getElem?_erase]
    split
    · trivial
    · exact sane label
  | n + 1, (t : Map n), sane, s :: next :: labels => fun label => by
    have here := sane s
    show Allowed _ label (match (t[s]? : Option (Node (Folder n))) with
      | some (.folder below) =>
        if (Folder.erase below (next :: labels)).isEmpty then CertifiedMap.erase t s else CertifiedMap.insert t s (.folder (Folder.erase below (next :: labels)))
      | _ => t)[label]?
    generalize t[s]? = at? at here ⊢
    match at?, here with
    | none, _ => exact sane label
    | some (.entry _), _ => exact sane label
    | some (.folder below), h =>
      dsimp only
      split
      · rw [CertifiedMap.getElem?_erase]
        split
        · trivial
        · exact sane label
      · rw [CertifiedMap.getElem?_insert]
        split
        · next eq => rw [← toLabel_inj.1 eq]; exact ⟨h.1, h.2.1, h.2.2.erase _⟩
        · exact sane label

/-! ## What is there after a change -/

theorem look_of_isEmpty : {n : Nat} → {t : Folder n} → t.Sane → t.isEmpty = true → {labels : List String} → labels ≠ [] → t.look labels = .nothing
  | _ + 1, _, _, _, [], ne => absurd rfl ne
  | n + 1, (t : Map n), _, h, label :: labels, _ => by
    have h : CertifiedMap.isEmpty t = true := h
    have : t[label]? = none := by
      obtain ⟨_ | _, _, _, _⟩ := t
      · rfl
      · cases h
    simp only [look, this]

theorem look_empty {n : Nat} {labels : List String} (ne : labels ≠ []) : (∅ : Folder (n + 1)).look labels = .nothing :=
  look_of_isEmpty (sane_empty n) rfl ne

theorem look_insert : {n : Nat} → {t : Folder n} → t.Sane → {labels other : List String} → labels.length ≤ n → IsPlace labels → IsPlace other → (e : Entry) →
    (t.insert labels e).look other = if labels = other then .entry e else t.look other
  | _ + 1, _, _, [], _, _, place, _, _ => absurd rfl place.ne_nil
  | _ + 1, _, _, _, [], _, _, place, _ => absurd rfl place.ne_nil
  | n + 1, (t : Map n), _, [last], label :: labels, _, place, place', e => by
    show Folder.look (n := n + 1) (CertifiedMap.insert t last (.entry e)) (label :: labels) = _
    simp only [look, CertifiedMap.getElem?_insert]
    by_cases eq : last = label
    · subst eq
      cases labels with
      | nil => simp
      | cons => have := place'.tail.1; rcases place.single with h | h <;> simp [h] at this
    · rw [ite_eq_right fun h => eq (toLabel_inj.1 h), ite_eq_right fun h => eq (by simpa using congrArg List.head? h)]
  | 1, _, _, _ :: _ :: _, _, short, _, _, _ => by simp at short
  | n + 2, (t : Map (n + 1)), sane, s :: next :: rest, label :: labels, short, place, place', e => by
    have here := sane s
    show Folder.look (n := n + 2) (CertifiedMap.insert t s (.folder (Folder.insert _ (next :: rest) e))) (label :: labels) = _
    simp only [look, CertifiedMap.getElem?_insert]
    by_cases eq : s = label
    · subst eq
      have ⟨⟨h₁, h₂⟩, inner⟩ := place.tail
      cases labels with
      | nil => exact absurd place'.single (by simp [h₁, h₂])
      | cons next' rest' =>
        have short : (next :: rest).length ≤ n + 1 := by simpa using short
        simp only [ite_true, List.cons.injEq, true_and]
        generalize t[s]? = at? at here ⊢
        match at?, here with
        | none, _ => exact (look_insert (sane_empty n) short inner place'.tail.2 e).trans (by rw [look_empty (by simp)]; simp)
        | some (.entry _), h => exact (Or.elim h h₁ h₂ : False).elim
        | some (.folder below), h => exact (look_insert h.2.2 short inner place'.tail.2 e).trans (by simp only [List.cons.injEq]; rfl)
    · rw [ite_eq_right fun h => eq (toLabel_inj.1 h), ite_eq_right fun h => eq (by simpa using congrArg List.head? h)]

theorem look_erase : {n : Nat} → {t : Folder n} → t.Sane → {labels other : List String} → IsPlace labels → IsPlace other →
    (t.erase labels).look other = if labels = other then .nothing else t.look other
  | _ + 1, _, _, [], _, place, _ => absurd rfl place.ne_nil
  | _ + 1, _, _, _, [], _, place => absurd rfl place.ne_nil
  | n + 1, (t : Map n), _, [last], label :: labels, place, place' => by
    show Folder.look (n := n + 1) (CertifiedMap.erase t last) (label :: labels) = _
    simp only [look, CertifiedMap.getElem?_erase]
    by_cases eq : last = label
    · subst eq
      cases labels with
      | nil => simp
      | cons => have := place'.tail.1; rcases place.single with h | h <;> simp [h] at this
    · rw [ite_eq_right fun h => eq (toLabel_inj.1 h), ite_eq_right fun h => eq (by simpa using congrArg List.head? h)]
  | n + 1, (t : Map n), sane, s :: next :: rest, label :: labels, place, place' => by
    have here := sane s
    have ⟨⟨h₁, h₂⟩, inner⟩ := place.tail
    show Folder.look (n := n + 1) (match (t[s]? : Option (Node (Folder n))) with
      | some (.folder below) =>
        if (Folder.erase below (next :: rest)).isEmpty then CertifiedMap.erase t s else CertifiedMap.insert t s (.folder (Folder.erase below (next :: rest)))
      | _ => t) (label :: labels) = _
    by_cases eq : s = label
    · subst eq
      cases labels with
      | nil => exact absurd place'.single (by simp [h₁, h₂])
      | cons next' rest' =>
        simp only [List.cons.injEq, true_and]
        generalize at' : t[s]? = at? at here ⊢
        match at?, here with
        | none, _ => simp [look, at']
        | some (.entry _), h => exact (Or.elim h h₁ h₂ : False).elim
        | some (.folder below), h =>
          have ih := look_erase h.2.2 inner place'.tail.2
          dsimp only
          cases gone : (Folder.erase below (next :: rest)).isEmpty with
          | true =>
            rw [look_of_isEmpty (h.2.2.erase _) gone (by simp)] at ih
            show Folder.look (n := n + 1) (CertifiedMap.erase t s) _ = _
            simp only [look, CertifiedMap.getElem?_erase, at', ite_true]
            simpa using ih
          | false =>
            show Folder.look (n := n + 1) (CertifiedMap.insert t s (.folder (Folder.erase below (next :: rest)))) _ = _
            simp only [look, CertifiedMap.getElem?_insert, at', ite_true]
            simpa using ih
    · rw [ite_eq_right fun h => eq (by simpa using congrArg List.head? h)]
      have ne : ¬ toLabel s = toLabel label := fun h => eq (toLabel_inj.1 h)
      generalize (t[s]? : Option (Node (Folder n))) = at?
      match at? with
      | none | some (.entry _) => rfl
      | some (.folder below) =>
        dsimp only
        cases (Folder.erase below (next :: rest)).isEmpty with
        | true =>
          show Folder.look (n := n + 1) (CertifiedMap.erase t s) _ = _
          simp only [look, CertifiedMap.getElem?_erase, ite_eq_right ne]
        | false =>
          show Folder.look (n := n + 1) (CertifiedMap.insert t s (.folder (Folder.erase below (next :: rest)))) _ = _
          simp only [look, CertifiedMap.getElem?_insert, ite_eq_right ne]

end Folder

/-! ## Sites -/

theorem Place.isPlace {p : Place} (plain : p.path.Plain) : Folder.IsPlace p.labels := ⟨_, _, rfl, plain, by cases p.all <;> simp⟩
theorem Place.Fits.short {p : Place} (h : p.Fits) : p.labels.length ≤ Path.maxDepth + 1 := by simpa [labels] using h.2

theorem Place.labels_inj {p q : Place} : p.labels = q.labels ↔ p = q := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  obtain ⟨path, all⟩ := p
  obtain ⟨path', all'⟩ := q
  obtain ⟨rfl, h⟩ := List.append_inj' h rfl
  cases all <;> cases all' <;> simp at h ⊢

/-- A site that was made with the functions of this library, from nothing. -/
inductive Site.Made : Site → Prop where
  | empty : Made ∅
  | insert {site : Site} {place : Place} (e : Entry) : Made site → place.Fits → Made (site.insert place e)
  | erase {site : Site} (place : Place) : Made site → Made (site.erase place)

namespace Site
variable {site : Site} {p q : Place}

theorem Made.sane (h : Made site) : Folder.Sane site := by
  induction h with
  | empty => exact Folder.sane_empty _
  | insert e _ fits ih => exact ih.insert fits.short (Place.isPlace fits.1) e
  | erase place _ ih => exact ih.erase _

theorem get?_insert (made : site.Made) (fits : p.Fits) (plain : q.path.Plain) (e : Entry) : (site.insert p e).get? q = if p = q then some e else site.get? q := by
  unfold get? insert
  rw [Folder.look_insert made.sane fits.short (Place.isPlace fits.1) (Place.isPlace plain)]
  simp only [Place.labels_inj]
  split <;> rfl

theorem get?_erase (made : site.Made) (plain : p.path.Plain) (plain' : q.path.Plain) : (site.erase p).get? q = if p = q then none else site.get? q := by
  unfold get? erase
  rw [Folder.look_erase made.sane (Place.isPlace plain) (Place.isPlace plain')]
  simp only [Place.labels_inj]
  split <;> rfl

end Site
end IC.Http.Internal

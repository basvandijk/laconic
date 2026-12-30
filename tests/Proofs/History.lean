/-
What is proved about values of earlier versions, in six theorems. The rules that they are about are in IC/Candid/History.lean, and it is the code that
runs in canisters.

- `taken_for_the_same`: no value is ever taken for one that means something else. An upgrade cannot see whether an amount is one of dollars or of cents.
  So the authors have to keep to three rules. A type means the same whenever values have it (`means` depends on nothing else). If the values of a new type
  mean something else than those of the version that a canister has, there is a clause for these (`Rule`). And if the name of a field or a case is gone, it
  does not come back for something else. This follows from the second rule: as long as there is no clause, all of these versions mean the same, and not only
  two that follow one another. There is no other rule for versions that are installed again. They do not know what has happened since, and can come in any
  order. But if nothing is left of what others have written since a version, they are forgotten, and count as new ones after that.
- `nothing_is_lost`: what a program has a place for, no version has given up since the values were written, or the upgrade fails. That is so up to the
  program, or up to the version from which one of its clauses takes them.
- `read_by_its_clause`: if a program has a clause for the type that a value was written with, it reads the value with this clause, or the upgrade fails.
- `no_clause_is_missing`: if a version since then had a clause for that type, the program has one as well, or the upgrade fails.
- `reads_the_same_again`: if a program is installed again, it reads the values that were there as it did before, or the upgrade fails, whatever other
  versions have run and written in between.
- `can_come_back`: if nothing is left of what the versions since have written, and none of them had its type, a program that has not been forgotten can
  always be installed again.

What the proofs do not cover, and tests/Tests/Stored.lean tests:

- that a step from one type to the next does what it should, and that it loses nothing unless `loses` says so (`Faithful`)
- that the directory in stable memory has the history, and which versions have values
- that the names of types, conditions and default values are the ones that the program has
- that old values are what the versions since then have made of them, if their type comes back (`cameBackAsOthers`, and `knows` in `goBack`)
- the rules about versions that were left out, and about clauses that are almost right. They are in IC/Candid/Stored.lean, and only refuse more
-/
import IC.Candid.History

namespace IC.Candid.History

variable {loses : Nat → Nat → Nat → Bool} {p : Version}

/-! ## Nothing is taken for something else -/

variable {Meaning : Type} {means : Nat → Meaning}

/-- What is so in a history if all authors keep to their rule (`Rule` below). -/
def Honest (means : Nat → Meaning) : List Version → Prop
  | w :: v :: before =>
    (w.type ∉ (v :: before).map (·.type) → v.type ∉ w.clauses → means v.type = means w.type) ∧ Honest means (v :: before)
  | _ => True

theorem Honest.tail {v : Version} : {past : List Version} → Honest means (v :: past) → Honest means past
  | [], _ => trivial
  | _ :: _, h => h.2

theorem Honest.suffix {past : List Version} : (more : List Version) → Honest means (more ++ past) → Honest means past
  | [], h => h
  | _ :: more, h => Honest.suffix more h.tail

/-- The type that stands for the one of a new version. -/
def standsFor (v : Version) (before : List Version) : Nat :=
  match (meanings before).table.lookup v.type with
  | some type => type
  | none => if before.isEmpty || v.clauses.any ((meanings before).table.lookup · == some (meanings before).now) then v.type else (meanings before).now

theorem meanings_now (v : Version) (before : List Version) : (meanings (v :: before)).now = standsFor v before := rfl

theorem lookup_meanings (v : Version) (before : List Version) (t : Nat) :
    (meanings (v :: before)).table.lookup t = if t = v.type then some (standsFor v before) else
      ((meanings before).table.lookup t).or ((((v.clauses.filter
        fun c => (((v.type, standsFor v before) :: (meanings before).table).lookup c).isNone)).map fun c => (c, c)).lookup t) := by
  show (((v.type, standsFor v before) :: (meanings before).table) ++ _).lookup t = _
  rw [List.cons_append, List.lookup_cons, List.lookup_append]
  by_cases h : t = v.type
  · simp [h]
  · have : (t == v.type) = false := by simpa using h
    simp only [this, h, ite_false]
    rfl

theorem lookup_self {l : List Nat} {t m : Nat} (h : (l.map fun x => (x, x)).lookup t = some m) : m = t := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    simp only [List.map_cons, List.lookup_cons] at h
    split at h
    · simp_all
    · exact ih h

/-- What the table of `meanings` says is so. -/
structure Right (means : Nat → Meaning) (past : List Version) : Prop where
  table : ∀ t m, (meanings past).table.lookup t = some m → means t = means m
  now : ∀ v before, past = v :: before → (meanings past).table.lookup v.type = some (meanings past).now
  all : ∀ v ∈ past, ((meanings past).table.lookup v.type).isSome

theorem right : (past : List Version) → Honest means past → Right means past
  | [], _ => ⟨by simp [meanings], by simp, by simp⟩
  | v :: before, honest => by
    have ih := right before honest.tail
    -- The type of the new version means the same as the one that stands for it.
    have own : means v.type = means (standsFor v before) := by
      unfold standsFor
      split
      · next h => exact ih.table _ _ h
      · next unknown =>
        split
        · rfl
        · next h =>
          match before, honest, ih, unknown, h with
          | u :: before, honest, ih, unknown, h =>
            simp only [List.isEmpty_cons, Bool.false_or, List.any_eq_true, not_exists, not_and] at h
            have isNew : v.type ∉ (u :: before).map (·.type) := fun hv => by
              obtain ⟨w, hw, e⟩ := List.mem_map.mp hv
              have := ih.all w hw
              rw [e, unknown] at this
              cases this
            have noClause : u.type ∉ v.clauses := fun hu => h _ hu (by rw [ih.now u before rfl]; simp)
            rw [← honest.1 isNew noClause, ih.table _ _ (ih.now u before rfl)]
    refine ⟨fun t m h => ?_, fun u rest e => ?_, fun u hu => ?_⟩
    · rw [lookup_meanings] at h
      split at h
      · next e => cases h; rw [e, own]
      · rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
        · exact ih.table _ _ h
        · rw [lookup_self h]
    · cases e
      rw [lookup_meanings, ite_eq_left rfl, meanings_now]
    · rw [lookup_meanings]
      split
      · rfl
      · next ne =>
        rcases List.mem_cons.mp hu with e | hu
        · exact absurd (by rw [e]) ne
        · have := ih.all u hu
          cases h : (meanings before).table.lookup u.type with
          | none => rw [h] at this; cases this
          | some m => rfl

theorem way_next {w v : Version} {later before : List Version} (h : way loses p (w :: later) v before = .next) :
    v.type ∉ p.clauses ∧ (∀ s ∈ w :: later, v.type ∉ s.clauses) ∧ (∀ s ∈ onTheWay p (w :: later).dropLast, loses v.type s.type p.type = false) ∧
      (meanings (v :: before)).allows w.type := by
  unfold way at h
  simp only at h
  split at h
  · split at h <;> cases h
  next hc =>
  split at h
  · repeat (first | cases h | split at h)
  next hw =>
  split at h
  · cases h
  split at h
  · cases h
  next hl =>
  split at h
  · next ha => exact ⟨by simpa using hc, by simpa [wasConverted] using hw, by simpa using hl, ha⟩
  · cases h

theorem way_clause {w v : Version} {later before : List Version} (h : way loses p (w :: later) v before = .clause) : v.type ∈ p.clauses := by
  unfold way at h
  simp only at h
  split at h
  · next c => simpa using c
  · repeat (first | cases h | split at h)

/-- If values are read as those of the next version, they mean the same. -/
theorem next_means_the_same {w v : Version} {later before : List Version} (honest : Honest means (w :: v :: before))
    (h : way loses p (w :: later) v before = .next) : means v.type = means w.type := by
  obtain ⟨_, hc, _, ha⟩ := way_next h
  have r := right (v :: before) honest.tail
  have now := r.now v before rfl
  have own := r.table _ _ now
  unfold Meanings.allows at ha
  cases known : (meanings (v :: before)).table.lookup w.type with
  | none =>
    refine honest.1 (fun hw => ?_) (hc w (by simp))
    obtain ⟨u, hu, e⟩ := List.mem_map.mp hw
    have := r.all u hu
    rw [e, known] at this
    cases this
  | some m =>
    rw [known] at ha
    have : m = (meanings (v :: before)).now := by simpa using ha
    rw [own, ← this, r.table _ _ known]

/-! ## How values are read -/

section
variable {Value : Type} (step : Nat → Nat → Value → Option Value) (convert : Nat → Value → Value)

/-- What the program `p` reads of a value that was written while the version `v` was the last one. The `later` versions begin with the next one, and those
`before` it with the last one. `step s t` is what becomes of a value of the type `s` as one of the type `t`, and `convert t` is the clause for the type `t`.
There is no result if the upgrade fails because of such a value. -/
def read (loses : Nat → Nat → Nat → Bool) (p : Version) : (later : List Version) → (v : Version) → (before : List Version) → Value → Option Value
  | [], _, _, x => some x
  | w :: later, v, before, x => match way loses p (w :: later) v before with
    | .clause => some (convert v.type x)
    | .next => (step v.type w.type x).bind (read loses p later w (v :: before))
    | _ => none

/-- One step after the other. -/
def follow : Nat → List Nat → Value → Option Value
  | _, [], x => some x
  | s, t :: ts, x => (step s t x).bind (follow t ts)

/-- What is asked of the steps, and of `loses`: a value that has had other types and has its first one again is what it was, if it has lost no part. -/
def Faithful (loses : Nat → Nat → Nat → Bool) : Prop :=
  ∀ t ts x y, (∀ s ∈ ts, loses t s t = false) → follow step t (ts ++ [t]) x = some y → y = x

variable {step convert}

/-- The program `p` has run, and `q` is what the history has of that: its type, and its clauses. There can be more, those of other versions with its type. -/
structure Ran (p q : Version) : Prop where
  type : q.type = p.type
  clauses : ∀ t ∈ p.clauses, t ∈ q.clauses

/-- A program that has run before knows of no version since then. -/
theorem Ran.knows_nothing {q : Version} (ran : Ran p q) (since before : List Version) : knows p since (q :: before) = false := by
  simp only [knows, List.any_eq_false, Bool.and_eq_true, Bool.not_eq_true', not_and]
  intro t ht _
  simp [ran.type, ran.clauses t ht]

theorem onTheWay_all : (since : List Version) → (∀ s ∈ since, s.type ∉ p.clauses) → onTheWay p since = since
  | [], _ => rfl
  | v :: since, h => by
    have : p.clauses.contains v.type = false := by simpa using h v (by simp)
    simp only [onTheWay, this, Bool.false_eq_true, ite_false]
    rw [onTheWay_all since fun s hs => h s (List.mem_cons_of_mem _ hs)]

/-- If its own values are not refused, they have lost no part since then, and it has no clause for those of any version since. -/
theorem way_back {q w : Version} {later before : List Version} (ran : Ran p q) (h : way loses p (w :: later) q before = .next) :
    ∀ s ∈ (w :: later).dropLast, s.type ∉ p.clauses ∧ loses p.type s.type p.type = false := by
  have kept := (way_next h).2.2.1
  unfold way at h
  simp only [ran.type, ran.knows_nothing, beq_self_eq_true, Bool.true_and, Bool.not_false, Bool.and_true] at h
  split at h
  · split at h <;> cases h
  split at h
  · repeat (first | cases h | split at h)
  split at h
  · cases h
  next hc =>
  have none : ∀ s ∈ (w :: later).dropLast, s.type ∉ p.clauses := by simpa using hc
  rw [onTheWay_all _ none, ran.type] at kept
  exact fun s hs => ⟨none s hs, kept s hs⟩

theorem read_follows : (later : List Version) → (w : Version) → (before : List Version) → {x y : Value} →
    (∀ s ∈ (w :: later).dropLast, s.type ∉ p.clauses) → read step convert loses p later w before x = some y →
    follow step w.type (later.map (·.type)) x = some y
  | [], _, _, _, _, _, h => h
  | u :: later, w, before, x, y, no, h => by
    have hw : w.type ∉ p.clauses := no w (by simp)
    unfold read at h
    split at h
    · next c => exact absurd (way_clause c) hw
    · obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [List.map_cons, follow, hz, Option.bind_some]
      exact read_follows later u (w :: before) (fun s hs => no s (by
        rw [List.dropLast_cons_of_ne_nil (by simp)]
        exact List.mem_cons_of_mem _ hs)) h
    · cases h

/-- What it reads of its own values. -/
theorem read_own {q : Version} {since before : List Version} {x y : Value} (faithful : Faithful step loses) (ran : Ran p q)
    (own : p.type ∉ p.clauses) (last : ∀ ne : since ≠ [], (since.getLast ne).type = p.type)
    (h : read step convert loses p since q before x = some y) : y = x := by
  match since, last with
  | [], _ => cases h; rfl
  | w :: since, last =>
    have last := last (by simp)
    have h' := h
    unfold read at h
    split at h
    · next c => exact absurd (ran.type ▸ way_clause c) own
    · next n =>
      have kept := way_back ran n
      have := read_follows (w :: since) q before (fun s hs => by
        rw [List.dropLast_cons_of_ne_nil (by simp)] at hs
        rcases List.mem_cons.mp hs with e | hs
        · rw [e, ran.type]; exact own
        · exact (kept s hs).1) h'
      rw [← List.dropLast_concat_getLast (l := w :: since) (by simp), List.map_append, List.map_singleton, last, ran.type] at this
      refine faithful p.type _ x y (fun t ht => ?_) this
      obtain ⟨s, hs, e⟩ := List.mem_map.mp ht
      exact e ▸ (kept s hs).2
    · cases h

/-- What it reads of the values from before it. The history had `q` of it at that time, and `q'` later. -/
theorem read_earlier {q q' : Version} (faithful : Faithful step loses) (ran : Ran p q) (ran' : Ran p q') (own : p.type ∉ p.clauses) {since : List Version}
    (last : ∀ ne : since ≠ [], (since.getLast ne).type = p.type) : (later : List Version) → (v : Version) → (before : List Version) → {x y z : Value} →
    read step convert loses p (later ++ [q]) v before x = some y → read step convert loses p (later ++ q' :: since) v before x = some z → z = y := by
  intro later
  induction later with
  | nil =>
    intro v before x y z h h'
    unfold read at h h'
    simp only [List.nil_append] at h h'
    split at h
    · next c =>
      split at h'
      · rw [← Option.some.inj h, ← Option.some.inj h']
      · next n => exact absurd (way_clause c) (way_next n).1
      · cases h'
    · next n =>
      split at h'
      · next c => exact absurd (way_clause c) (way_next n).1
      · obtain ⟨x₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨x₂, h₂, h'⟩ := Option.bind_eq_some_iff.mp h'
        rw [ran'.type, ← ran.type, h₁] at h₂
        cases h₂
        cases h
        exact read_own faithful ran' own last h'
      · cases h'
    · cases h
  | cons w later ih =>
    intro v before x y z h h'
    unfold read at h h'
    simp only [List.cons_append] at h h'
    split at h
    · next c =>
      split at h'
      · rw [← Option.some.inj h, ← Option.some.inj h']
      · next n => exact absurd (way_clause c) (way_next n).1
      · cases h'
    · next n =>
      split at h'
      · next c => exact absurd (way_clause c) (way_next n).1
      · obtain ⟨x₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨x₂, h₂, h'⟩ := Option.bind_eq_some_iff.mp h'
        rw [h₁] at h₂
        cases h₂
        exact ih w (v :: before) h h'
      · cases h'
    · cases h

end

/-! ## Versions start -/

/-- When a program has started, the last version of the history is `Ran`. -/
theorem ran_add (p : Version) (past : List Version) : ∃ q before, add p past = q :: before ∧ Ran p q := by
  unfold add
  split
  · next last before =>
    split
    · next e =>
      refine ⟨_, before, rfl, by simpa using e, fun t ht => ?_⟩
      by_cases h : t ∈ last.clauses
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨ht, by simpa using h⟩)
    · exact ⟨p, _, rfl, rfl, fun _ h => h⟩
  · exact ⟨p, [], rfl, rfl, fun _ h => h⟩

theorem add_ran {q : Version} (ran : Ran p q) (before : List Version) : add p (q :: before) = q :: before := by
  have : p.clauses.filter (fun t => !q.clauses.contains t) = [] := by
    rw [List.filter_eq_nil_iff]
    intro t ht
    simpa using ran.clauses t ht
  simp only [add, ran.type, beq_self_eq_true, this, List.append_nil, ite_true]
  rw [← ran.type]

theorem goBack_suffix (hasValues : Nat → Bool) (past : List Version) : ∃ more, past = more ++ goBack hasValues p past := by
  unfold goBack
  simp only
  split
  · exact ⟨[], rfl⟩
  · exact ⟨past.take (past.takeWhile (·.type != p.type)).length, (List.take_append_drop _ _).symm⟩

/-- It forgets no version before the last one of its own type. -/
theorem goBack_own {q : Version} (e : q.type = p.type) (hasValues : Nat → Bool) (before more : List Version) :
    before.length < (goBack hasValues p (more ++ q :: before)).length := by
  have drops : (more ++ q :: before).drop ((more ++ q :: before).takeWhile (·.type != p.type)).length = more.dropWhile (·.type != p.type) ++ q :: before := by
    induction more with
    | nil => simp [e]
    | cons m more ih =>
      by_cases h : m.type = p.type
      · simp [h]
      · simp only [List.cons_append, List.takeWhile_cons, List.dropWhile_cons]
        simpa [h] using ih
  unfold goBack
  simp only
  split
  · simp only [List.length_append, List.length_cons]; omega
  · rw [drops]; simp only [List.length_append, List.length_cons]; omega

/-- Only versions without values are forgotten. So there is no value whose version the history does not have any more. -/
theorem forgets_no_values {past : List Version} {hasValues : Nat → Bool} {i : Nat} (forgotten : (goBack hasValues p past).length ≤ i)
    (was : i < past.length) : hasValues i = false := by
  unfold goBack at forgotten
  simp only at forgotten
  split at forgotten
  · omega
  · next h =>
    simp only [Bool.or_eq_true, not_or, List.any_eq_true, List.mem_range, not_exists, not_and, Bool.not_eq_true] at h
    simp only [List.length_drop] at forgotten h
    have := h.2 (i - (past.length - (past.takeWhile (·.type != p.type)).length)) (by omega)
    rwa [Nat.add_sub_cancel' forgotten] at this

/-- What the history has become since it was `q :: before`: there can be more versions, and more clauses with the last one. -/
structure Grown (q : Version) (before now : List Version) : Prop where
  is : ∃ q' more, now = more ++ q' :: before ∧ q'.type = q.type ∧ ∀ t ∈ q.clauses, t ∈ q'.clauses

theorem Grown.goBack {q : Version} {before now : List Version} (g : Grown q before now) (hasValues : Nat → Bool)
    (h : before.length < (goBack hasValues p now).length) : Grown q before (goBack hasValues p now) := by
  obtain ⟨q', more, e, hq⟩ := g
  obtain ⟨gone, e'⟩ := goBack_suffix (p := p) hasValues now
  generalize History.goBack hasValues p now = kept at h e'
  -- Both end with the same versions, and these are more than those before `q`.
  have le : gone.length ≤ more.length := by
    have := congrArg List.length (e'.symm.trans e)
    simp only [List.length_append, List.length_cons] at this
    omega
  refine ⟨q', more.drop gone.length, ?_, hq⟩
  have := congrArg (List.drop gone.length) (e'.symm.trans e)
  rwa [List.drop_left, List.drop_append_of_le_length le] at this

theorem Grown.add {q : Version} {before now : List Version} (g : Grown q before now) (p : Version) :
    ∃ q' since, add p now = since.reverse ++ q' :: before ∧ q'.type = q.type ∧ (∀ t ∈ q.clauses, t ∈ q'.clauses) ∧
      ∀ ne : since ≠ [], (since.getLast ne).type = p.type := by
  obtain ⟨q', more, rfl, type, clauses⟩ := g
  match more with
  | [] =>
    unfold History.add
    simp only [List.nil_append]
    split
    · exact ⟨_, [], rfl, type, fun t ht => List.mem_append_left _ (clauses t ht), fun ne => absurd rfl ne⟩
    · exact ⟨q', [p], rfl, type, clauses, fun _ => rfl⟩
  | m :: more =>
    unfold History.add
    simp only [List.cons_append]
    split
    · next e =>
      exact ⟨q', more.reverse ++ [{ m with clauses := m.clauses ++ p.clauses.filter (!m.clauses.contains ·) }], by simp, type, clauses,
        fun _ => by simpa using e⟩
    · exact ⟨q', more.reverse ++ [m, p], by simp, type, clauses, fun _ => by simp⟩

/-! ## The theorems -/

/-- The rule for the authors of versions: if the values of a new type mean something else than those of the version that a canister has, there is a clause for
these. In a canister that has skipped versions, that is not the one that the author had last. IC/Candid/Stored.lean refuses most of what can go wrong then. -/
def Rule (means : Nat → Meaning) (p : Version) (past : List Version) : Prop :=
  ∀ last before, past = last :: before → p.type ∉ past.map (·.type) → last.type ∉ p.clauses → means last.type = means p.type

/-- The histories that there can be. One version starts after the other, and each can be any program, also one that was there before. -/
inductive Possible (means : Nat → Meaning) : List Version → Prop where
  | new : Possible means []
  | start {past : List Version} (p : Version) (hasValues : Nat → Bool) : Possible means past → Rule means p (goBack hasValues p past) →
      Possible means (add p (goBack hasValues p past))

theorem Possible.honest {past : List Version} (h : Possible means past) : Honest means past := by
  induction h with
  | new => trivial
  | @start past p hasValues _ rule ih =>
    obtain ⟨more, e⟩ := goBack_suffix (p := p) hasValues past
    have honest : Honest means (goBack hasValues p past) := Honest.suffix more (e ▸ ih)
    revert honest rule
    generalize goBack hasValues p past = past
    intro rule honest
    unfold add
    match past, rule, honest with
    | [], _, _ => trivial
    | last :: before, rule, honest =>
      simp only
      split
      · match before, honest with
        | [], _ => trivial
        | v :: before, honest => exact ⟨fun isNew no => honest.1 isNew fun h => no (List.mem_append_left _ h), honest.2⟩
      · exact ⟨rule last before rfl, honest⟩

/-- The types that the values of the version `v` are taken for, one after the other, up to the one that the program reads them as: its own, or one that it
has a clause for. -/
def takenFor (loses : Nat → Nat → Nat → Bool) (p : Version) : (later : List Version) → (v : Version) → (before : List Version) → List Nat
  | [], v, _ => [v.type]
  | w :: later, v, before => v.type :: if way loses p (w :: later) v before = .next then takenFor loses p later w (v :: before) else []

/-- No value is ever taken for one that means something else, whatever versions there were. -/
theorem taken_for_the_same : (later : List Version) → (v : Version) → (before : List Version) → Possible means (later.reverse ++ v :: before) →
    ∀ t ∈ takenFor loses p later v before, means t = means v.type
  | [], v, before, _, t, ht => by cases List.mem_singleton.mp ht; rfl
  | w :: later, v, before, h, t, ht => by
    unfold takenFor at ht
    rcases List.mem_cons.mp ht with e | ht
    · rw [e]
    split at ht
    · next n =>
      have e : (w :: later).reverse ++ v :: before = later.reverse ++ w :: v :: before := by simp
      rw [e] at h
      rw [next_means_the_same (Honest.suffix later.reverse h.honest) n]
      exact taken_for_the_same later w (v :: before) h t ht
    · cases ht

/-- What values are taken for on their way are the types of the versions that they go through. -/
theorem takenFor_onTheWay : (later : List Version) → (w : Version) → (before : List Version) → ((w :: later).getLast (by simp)).type = p.type →
    ∀ t ∈ takenFor loses p later w before, t = p.type ∨ ∃ s ∈ onTheWay p (w :: later).dropLast, s.type = t
  | [], w, _, last, t, ht => by cases List.mem_singleton.mp ht; exact .inl last
  | u :: later, w, before, last, t, ht => by
    rw [List.dropLast_cons_of_ne_nil (by simp)]
    unfold takenFor at ht
    unfold onTheWay
    rcases List.mem_cons.mp ht with e | ht
    · exact .inr ⟨w, by simp, e.symm⟩
    split at ht
    · next n =>
      -- There is no clause for these, or they would not go on.
      have goesOn : p.clauses.contains w.type = false := by simpa using (way_next n).1
      rw [goesOn]
      rcases takenFor_onTheWay later u (w :: before) (by rwa [List.getLast_cons (by simp)] at last) t ht with e | ⟨s, hs, e⟩
      · exact .inl e
      · exact .inr ⟨s, by simpa using .inr hs, e⟩
    · cases ht

/-- No type that values have had on their way has lost a part of them that the program has a place for. -/
theorem nothing_is_lost {later before : List Version} {v : Version} (last : ((v :: later).getLast (by simp)).type = p.type) :
    ∀ t ∈ takenFor loses p later v before, t = v.type ∨ t = p.type ∨ loses v.type t p.type = false := by
  intro t ht
  match later, last with
  | [], _ => exact .inl (List.mem_singleton.mp ht)
  | w :: later, last =>
    unfold takenFor at ht
    rcases List.mem_cons.mp ht with e | ht
    · exact .inl e
    split at ht
    · next n =>
      rcases takenFor_onTheWay later w (v :: before) (by rwa [List.getLast_cons (by simp)] at last) t ht with e | ⟨s, hs, e⟩
      · exact .inr (.inl e)
      · exact .inr (.inr (e ▸ (way_next n).2.2.1 s hs))
    · cases ht

/-- If a program has a clause for the type that a value was written with, this clause reads it, or the upgrade fails. -/
theorem read_by_its_clause {Value : Type} {step : Nat → Nat → Value → Option Value} {convert : Nat → Value → Value} (own : p.type ∉ p.clauses)
    {later before : List Version} {v : Version} (last : ((v :: later).getLast (by simp)).type = p.type) (has : v.type ∈ p.clauses) {x y : Value}
    (reads : read step convert loses p later v before x = some y) : y = convert v.type x := by
  match later, last with
  | [], last => exact absurd has (last ▸ own)
  | w :: later, _ =>
    unfold read at reads
    split at reads
    · exact (Option.some.inj reads).symm
    · next n => exact absurd has (way_next n).1
    · cases reads

/-- If a version since then had a clause for the type that a value was written with, it has become another one with that. So the program needs one as well. -/
theorem no_clause_is_missing {Value : Type} {step : Nat → Nat → Value → Option Value} {convert : Nat → Value → Value} {later before : List Version}
    {v s : Version} (since : s ∈ later) (had : v.type ∈ s.clauses) {x y : Value} (reads : read step convert loses p later v before x = some y) :
    v.type ∈ p.clauses := by
  match later, since with
  | w :: later, since =>
    unfold read at reads
    split at reads
    · next c => exact way_clause c
    · next n => exact absurd had ((way_next n).2.1 s since)
    · cases reads

/-- The history has become `now` since a program has started, with any versions, of which none has forgotten this one. (That happens only if nothing is
left of what it has written: `forgets_no_values`.) -/
inductive Since (started : List Version) : (now : List Version) → Prop where
  | nothing : Since started started
  | start {now : List Version} (p : Version) (hasValues : Nat → Bool) : Since started now → started.length ≤ (goBack hasValues p now).length →
      Since started (add p (goBack hasValues p now))

theorem Since.grown {q : Version} {before now : List Version} (h : Since (q :: before) now) : Grown q before now := by
  induction h with
  | nothing => exact ⟨q, [], rfl, rfl, fun _ h => h⟩
  | start p hasValues _ long ih =>
    obtain ⟨q', since, e, type, clauses, _⟩ := (ih.goBack hasValues long).add p
    exact ⟨q', since.reverse, e, type, clauses⟩

/-- If a program starts again, it reads the values that were there as it did before, or the upgrade fails. In between, any versions can have run. -/
theorem reads_the_same_again {Value : Type} {step : Nat → Nat → Value → Option Value} {convert : Nat → Value → Value} (faithful : Faithful step loses)
    -- A program has no clause for its own type.
    (own : p.type ∉ p.clauses)
    {past now : List Version} {hasValues hasValues' : Nat → Bool} (since : Since (add p (goBack hasValues p past)) now)
    -- The values were written while the version with this number was the last one: `v` at the time when the program ran before, and `v'` now.
    {later later' before before' : List Version} {v v' : Version} (same : before.length = before'.length)
    (h : add p (goBack hasValues p past) = later.reverse ++ v :: before) (h' : add p (goBack hasValues' p now) = later'.reverse ++ v' :: before')
    {x y z : Value} (reads : read step convert loses p later v before x = some y) (reads' : read step convert loses p later' v' before' x = some z) :
    z = y := by
  obtain ⟨q, b, e, ran⟩ := ran_add p (goBack hasValues p past)
  rw [e] at h since
  have grown := since.grown
  have long : b.length < (goBack hasValues' p now).length := by
    obtain ⟨q', more, rfl, type, _⟩ := grown
    exact goBack_own (type.trans ran.type) hasValues' b more
  obtain ⟨q', since, e', type, clauses, last⟩ := (grown.goBack hasValues' long).add p
  rw [e'] at h'
  have ran' : Ran p q' := ⟨type.trans ran.type, fun t ht => clauses t (ran.clauses t ht)⟩
  match later, h with
  | [], h =>
    cases h
    obtain ⟨hl, hr⟩ := List.append_inj' h' (by simp [same])
    cases hr
    cases List.reverse_inj.mp hl
    cases reads
    exact read_own faithful ran' own last reads'
  | w :: later, h =>
    -- The program is the last of the later versions, and all others are the same ones as before.
    have hl : ∃ later₁, w :: later = later₁ ++ [q] ∧ b = later₁.reverse ++ v :: before := by
      refine ⟨(w :: later).dropLast, ?_, ?_⟩
      · have := congrArg List.head? h
        simp only [List.head?_cons, List.head?_append, List.head?_reverse] at this
        rw [List.getLast?_eq_some_getLast (by simp)] at this
        simp only [Option.some_or, Option.some.injEq] at this
        rw [this, List.dropLast_concat_getLast]
      · have := congrArg List.tail h
        rw [← List.dropLast_concat_getLast (l := w :: later) (by simp)] at this
        simpa using this
    obtain ⟨later₁, hl, hb⟩ := hl
    rw [hl] at reads
    have : since.reverse ++ q' :: b = (later₁ ++ q' :: since).reverse ++ v :: before := by rw [hb]; simp
    rw [this] at h'
    obtain ⟨hl', hr⟩ := List.append_inj' h' (by simp [same])
    cases hr
    cases List.reverse_inj.mp hl'
    exact read_earlier faithful ran ran' own last later₁ v before reads reads'

/-- If no version since it ran has the same type, and no values are left of these, a program can start again, and it is as if they had never been. -/
theorem can_come_back {past since : List Version} {hasValues hasValues' : Nat → Bool} (others : ∀ v ∈ since, v.type ≠ p.type)
    (none : ∀ i, (add p (goBack hasValues p past)).length ≤ i → hasValues' i = false) :
    add p (goBack hasValues' p (since ++ add p (goBack hasValues p past))) = add p (goBack hasValues p past) := by
  obtain ⟨q, before, e, ran⟩ := ran_add p (goBack hasValues p past)
  rw [e] at none ⊢
  have hw : (since ++ q :: before).takeWhile (·.type != p.type) = since := by
    rw [List.takeWhile_append_of_pos (by simpa using others)]
    simp [ran.type]
  have back : goBack hasValues' p (since ++ q :: before) = q :: before := by
    unfold goBack
    simp only [hw, List.drop_left, ran.knows_nothing, Bool.or_false, List.isEmpty_cons, Bool.false_or]
    rw [ite_eq_right]
    simpa using fun i _ => none _ (Nat.le_add_right _ _)
  rw [back, add_ran ran]

/-- info: 'IC.Candid.History.taken_for_the_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms taken_for_the_same
/-- info: 'IC.Candid.History.nothing_is_lost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nothing_is_lost
/-- info: 'IC.Candid.History.read_by_its_clause' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms read_by_its_clause
/-- info: 'IC.Candid.History.no_clause_is_missing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_clause_is_missing
/-- info: 'IC.Candid.History.reads_the_same_again' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reads_the_same_again
/-- info: 'IC.Candid.History.can_come_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms can_come_back

end IC.Candid.History

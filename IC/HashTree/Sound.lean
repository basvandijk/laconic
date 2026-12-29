import IC.HashTree.Inputs
import IC.HashTree.Find

/-!
Witnesses do not lie. If a witness has the hash of a tree, then it is that tree without some of its parts, and `lookup`
finds in it what is in the tree, or that it does not know. Otherwise somebody has found two strings with the same SHA-256 hash.
-/

namespace IC.HashTree

/-! ## What is hashed for a tree -/

/-- The string whose hash is that of the tree. For a pruned tree nobody knows it. -/
def input : HashTree → Option ByteArray
  | empty => some emptyInput
  | fork l r => some (forkInput l.digest r.digest)
  | labeled x t => some (labeledInput x t.digest)
  | leaf v => some (leafInput v)
  | pruned _ => none

theorem digest_eq_of_input {t : HashTree} {x : ByteArray} (h : t.input = some x) : t.digest = .of x := by
  cases t <;> cases h
  · exact emptyDigest_eq
  · exact forkDigest_eq ..
  · exact labeledDigest_eq ..
  · exact leafDigest_eq ..

/-- All strings that are hashed for the hash of a tree. -/
def inputs : HashTree → List ByteArray
  | empty => [emptyInput]
  | fork l r => forkInput l.digest r.digest :: (l.inputs ++ r.inputs)
  | labeled x t => labeledInput x t.digest :: t.inputs
  | leaf v => [leafInput v]
  | pruned _ => []

theorem mem_inputs {t : HashTree} {x : ByteArray} (h : t.input = some x) : x ∈ t.inputs := by
  cases t <;> cases h <;> simp [inputs]

/-- Among the strings that are hashed for two trees are two different ones with the same hash. -/
def Collision (w t : HashTree) : Prop := ∃ x ∈ w.inputs, ∃ y ∈ t.inputs, x ≠ y ∧ sha256 x = sha256 y

theorem Collision.mono {w t w' t' : HashTree} (h : Collision w t) (hw : ∀ x ∈ w.inputs, x ∈ w'.inputs) (ht : ∀ x ∈ t.inputs, x ∈ t'.inputs) :
    Collision w' t' :=
  have ⟨x, hx, y, hy, h⟩ := h; ⟨x, hw x hx, y, ht y hy, h⟩

/-! ## Pruning -/

/-- `Prunes w t`: `w` is `t`, but there can be hashes in the place of parts. -/
inductive Prunes : HashTree → HashTree → Prop where
  | pruned (t : HashTree) : Prunes (.pruned t.digest) t
  | empty : Prunes .empty .empty
  | leaf (v : ByteArray) : Prunes (.leaf v) (.leaf v)
  | labeled (x : ByteArray) {w t : HashTree} : Prunes w t → Prunes (.labeled x w) (.labeled x t)
  | fork {l r l' r' : HashTree} : Prunes l l' → Prunes r r' → Prunes (.fork l r) (.fork l' r')

theorem Prunes.refl : (t : HashTree) → Prunes t t
  | .empty => .empty
  | .leaf v => .leaf v
  | .labeled x t => .labeled x (refl t)
  | .fork l r => .fork (refl l) (refl r)
  | .pruned d => .pruned (.pruned d)

theorem Prunes.digest_eq {w t : HashTree} (h : Prunes w t) : w.digest = t.digest := by
  induction h with
  | pruned | empty | leaf => rfl
  | labeled x _ ih => rw [digest, digest, ih]
  | fork _ _ hl hr => rw [digest, digest, hl, hr]

/-- Two witnesses of one tree make a third one. -/
theorem Prunes.merge {t w w' : HashTree} (h : Prunes w t) (h' : Prunes w' t) : Prunes (w.merge w') t := by
  induction h generalizing w' with
  | pruned t => rw [HashTree.merge]; exact h'
  | empty => cases h' <;> exact .empty
  | leaf v => cases h' <;> exact .leaf v
  | labeled x p ih =>
    cases h' with
    | pruned => rw [HashTree.merge]; exact .labeled x p; all_goals simp
    | labeled _ p' => exact .labeled x (ih p')
  | fork pl pr ihl ihr =>
    cases h' with
    | pruned => rw [HashTree.merge]; exact .fork pl pr; all_goals simp
    | fork pl' pr' => exact .fork (ihl pl') (ihr pr')

/-- Nothing is left out. -/
def Complete : HashTree → Prop
  | fork l r => l.Complete ∧ r.Complete
  | labeled _ t => t.Complete
  | pruned _ => False
  | _ => True

/-- A tree with the hash of a complete one is that one without some parts, or there is a collision. -/
theorem prunes_or_collision {w t : HashTree} (complete : t.Complete) (h : w.digest = t.digest) : Prunes w t ∨ Collision w t := by
  -- If the two nodes are not hashed from the same string, the strings are a collision.
  have node {w t : HashTree} (h : w.digest = t.digest) {x y : ByteArray} (hw : w.input = some x) (ht : t.input = some y) : x = y ∨ Collision w t :=
    (Classical.em (x = y)).imp id fun ne => ⟨x, mem_inputs hw, y, mem_inputs ht, ne, by rw [sha256, sha256, ← digest_eq_of_input hw, ← digest_eq_of_input ht, h]⟩
  induction w generalizing t with
  | pruned d => obtain rfl : d = t.digest := h; exact .inl (.pruned t)
  | labeled x w ih =>
    cases t with
    | labeled x' t =>
      rcases node h rfl rfl with eq | c
      · obtain ⟨rfl, same⟩ := labeledInput_inj.1 eq
        exact (ih (t := t) complete same).imp (.labeled _) (·.mono (by simp +contextual [inputs]) (by simp +contextual [inputs]))
      · exact .inr c
    | pruned => exact complete.elim
    | _ => exact (node h rfl rfl).imp (fun eq => absurd (congrArg kind eq) (by simp [kind_empty, kind_leaf, kind_labeled, kind_fork])) id
  | fork l r ihl ihr =>
    cases t with
    | fork l' r' =>
      rcases node h rfl rfl with eq | c
      · have ⟨eql, eqr⟩ := forkInput_inj.1 eq
        rcases ihl complete.1 eql with pl | c
        · exact (ihr complete.2 eqr).imp (.fork pl) (·.mono (by simp +contextual [inputs]) (by simp +contextual [inputs]))
        · exact .inr (c.mono (by simp +contextual [inputs]) (by simp +contextual [inputs]))
      · exact .inr c
    | pruned => exact complete.elim
    | _ => exact (node h rfl rfl).imp (fun eq => absurd (congrArg kind eq) (by simp [kind_empty, kind_leaf, kind_labeled, kind_fork])) id
  | leaf v =>
    cases t with
    | leaf v' => exact (node h rfl rfl).imp (fun eq => by cases leafInput_inj.1 eq; exact .leaf v) id
    | pruned => exact complete.elim
    | _ => exact (node h rfl rfl).imp (fun eq => absurd (congrArg kind eq) (by simp [kind_empty, kind_leaf, kind_labeled, kind_fork])) id
  | empty =>
    cases t with
    | empty => exact .inl .empty
    | pruned => exact complete.elim
    | _ => exact (node h rfl rfl).imp (fun eq => absurd (congrArg kind eq) (by simp [kind_empty, kind_leaf, kind_labeled, kind_fork])) id

theorem Prunes.eq {w t : HashTree} (p : Prunes w t) (complete : w.Complete) : w = t := by
  induction p with
  | pruned => exact complete.elim
  | empty | leaf => rfl
  | labeled x _ ih => rw [ih complete]
  | fork _ _ ihl ihr => rw [ihl complete.1, ihr complete.2]

/-- The hash of a complete tree says what the tree is, or there is a collision. -/
theorem eq_or_collision {w t : HashTree} (complete : w.Complete) (complete' : t.Complete) (h : w.digest = t.digest) : w = t ∨ Collision w t :=
  (prunes_or_collision complete' h).imp (·.eq complete) id

/-! ## What `lookup` says -/

/-- The labels at the top of the tree, from left to right. -/
def labels : HashTree → List ByteArray
  | fork l r => l.labels ++ r.labels
  | labeled x _ => [x]
  | _ => []

/-- The labels ascend, as the specification demands. -/
def Ordered : HashTree → Prop
  | fork l r => l.Ordered ∧ r.Ordered ∧ ∀ x ∈ l.labels, ∀ y ∈ r.labels, compare x y = .lt
  | labeled _ t => t.Ordered
  | _ => True

/-- What is found in a witness is found in the tree, or the witness does not know. -/
inductive Agrees : Option (Option HashTree) → Option (Option HashTree) → Prop where
  | unknown {b : Option (Option HashTree)} : Agrees none b
  | absent : Agrees (some none) (some none)
  | found {w t : HashTree} : Prunes w t → t.Ordered → Agrees (some (some w)) (some (some t))

variable {x : ByteArray} {w w' t : HashTree}

/-- Labels before `x` do not matter. -/
theorem go_below {ts : List HashTree} (h : ∀ l ∈ t.labels, compare l x = .lt) (hidden : Bool) :
    ∃ hidden', find.go x hidden (t.parts ++ ts) = find.go x hidden' ts := by
  induction t generalizing ts hidden with
  | empty => exact ⟨hidden, rfl⟩
  | pruned | leaf => exact ⟨true, rfl⟩
  | labeled l t => exact ⟨false, by simp [parts, h l (by simp [labels])]⟩
  | fork l r ihl ihr =>
    have ⟨h', eq⟩ := ihl (ts := r.parts ++ ts) (fun l hl => h l (by simp [labels, hl])) hidden
    have ⟨h'', eq'⟩ := ihr (ts := ts) (fun l hl => h l (by simp [labels, hl])) h'
    exact ⟨h'', by rw [parts, List.append_assoc, eq, eq']⟩

/-- When something before is left out, labels after `x` do not help. -/
theorem go_above {ws : List HashTree} (p : Prunes w t) (h : ∀ l ∈ t.labels, compare l x = .gt) (rest : find.go x true ws = none) :
    find.go x true (w.parts ++ ws) = none := by
  induction p generalizing ws with
  | pruned | empty | leaf => exact rest
  | labeled l => simp [parts, h l (by simp [labels])]
  | fork _ _ ihl ihr =>
    rw [parts, List.append_assoc]
    exact ihl (fun l hl => h l (by simp [labels, hl])) (ihr (fun l hl => h l (by simp [labels, hl])) rest)

theorem go_agrees {ws ts : List HashTree} (p : Prunes w t) (ordered : t.Ordered)
    (rest : ∀ {h h' : Bool}, (h' → h) → Agrees (find.go x h ws) (find.go x h' ts))
    (above : ∀ l ∈ t.labels, compare l x ≠ .lt → find.go x true ws = none) {h h' : Bool} (hh : h' → h) :
    Agrees (find.go x h (w.parts ++ ws)) (find.go x h' (t.parts ++ ts)) := by
  induction p generalizing ws ts h h' with
  | pruned t =>
    show Agrees (find.go x true ws) _
    by_cases below : ∀ l ∈ t.labels, compare l x = .lt
    · have ⟨h'', eq⟩ := go_below (ts := ts) below h'
      rw [eq]; exact rest fun _ => rfl
    · have ⟨l, hl, ge⟩ : ∃ l ∈ t.labels, compare l x ≠ .lt := by simpa using below
      rw [above l hl ge]; exact .unknown
  | empty => exact rest hh
  | leaf => exact rest fun _ => rfl
  | labeled l p =>
    simp only [parts, List.cons_append, List.nil_append, go_labeled]
    cases compare l x with
    | lt => exact rest id
    | eq => exact .found p ordered
    | gt =>
      cases h with
      | true => exact .unknown
      | false => cases h' <;> simp at hh; exact .absent
  | fork _ pr ihl ihr =>
    have ⟨ol, or, lt⟩ := ordered
    simp only [parts, List.append_assoc]
    refine ihl ol (ihr or rest fun l hl => above l (by simp [labels, hl])) (fun l hl ge => ?_) hh
    refine go_above pr (fun l' hl' => ?_) (above l (by simp [labels, hl]) ge)
    have := Std.TransCmp.lt_of_isLE_of_lt (cmp := compare) (a := x) (b := l) (c := l') (by rw [Std.OrientedOrd.eq_swap (a := x)]; cases h : compare l x <;> simp_all) (lt l hl l' hl')
    rw [Std.OrientedOrd.eq_swap (a := l'), this]; rfl

/-- If a witness has only leaves, nothing was left out. -/
theorem Prunes.parts_eq (p : Prunes w t) (leaves : ∀ part ∈ w.parts, ∃ v, part = .leaf v) : t.parts = w.parts := by
  induction p with
  | pruned | labeled => simp [parts] at leaves
  | empty | leaf => rfl
  | fork _ _ ihl ihr =>
    rw [parts, parts, ihl fun part h => leaves part (by simp [parts, h]), ihr fun part h => leaves part (by simp [parts, h])]

theorem find_agrees (p : Prunes w t) (ordered : t.Ordered) : Agrees (find x w.parts) (find x t.parts) := by
  have nil {h h' : Bool} (hh : h' → h) : Agrees (find.go x h []) (find.go x h' []) := by
    cases h with
    | true => exact .unknown
    | false => cases h' <;> simp at hh; exact .absent
  have h := go_agrees (h := false) (h' := false) p ordered nil (fun _ _ _ => rfl) id
  rw [List.append_nil, List.append_nil] at h
  by_cases hw : ∃ v, w.parts = [.leaf v]
  · obtain ⟨v, hw⟩ := hw
    rw [p.parts_eq (by simp [hw]), hw]; exact .absent
  · rw [find_eq (by simpa using hw)]
    by_cases ht : ∃ v, t.parts = [.leaf v]
    · obtain ⟨v, ht⟩ := ht
      rw [ht] at h
      generalize find.go x false w.parts = a at h ⊢
      cases h; exact .unknown
    · rwa [find_eq (by simpa using ht)]

theorem Prunes.lookup (p : Prunes w t) (ordered : t.Ordered) (path : List ByteArray) :
    w.lookup path = .unknown ∨ w.lookup path = t.lookup path := by
  induction path generalizing w t with
  | nil => cases p <;> simp [HashTree.lookup]
  | cons x path ih =>
    have h := find_agrees (x := x) p ordered
    rw [HashTree.lookup, HashTree.lookup]
    generalize find x w.parts = a, find x t.parts = b at h
    cases h with
    | unknown => exact .inl rfl
    | absent => exact .inr rfl
    | found p ordered => exact ih p ordered

/-- Whoever has a witness with the hash of a tree, and trusts that hash, learns what is in the tree: what `lookup` finds is there,
and what is `absent` is not. The only way out is a collision of SHA-256 among the strings that are hashed for the two. -/
theorem lookup_sound (complete : t.Complete) (ordered : t.Ordered) (h : w.digest = t.digest) (path : List ByteArray) :
    w.lookup path = .unknown ∨ w.lookup path = t.lookup path ∨ ∃ x ∈ w.inputs, ∃ y ∈ t.inputs, x ≠ y ∧ sha256 x = sha256 y := by
  rcases prunes_or_collision complete h with p | c
  · exact (p.lookup ordered path).imp id .inl
  · exact .inr (.inr c)

/-! ## What a joined witness says -/

theorem Prunes.labels_subset (p : Prunes w t) : ∀ l ∈ w.labels, l ∈ t.labels := by
  induction p with
  | pruned | empty | leaf | labeled => simp [labels]
  | fork _ _ ihl ihr => exact fun l hl => List.mem_append.2 ((List.mem_append.1 hl).imp (ihl l) (ihr l))

theorem Prunes.ordered (p : Prunes w t) (h : t.Ordered) : w.Ordered := by
  induction p with
  | pruned | empty | leaf => trivial
  | labeled _ _ ih => exact ih h
  | fork pl pr ihl ihr => exact ⟨ihl h.1, ihr h.2.1, fun a ha b hb => h.2.2 a (pl.labels_subset a ha) b (pr.labels_subset b hb)⟩

/-- Each of two witnesses is their join without some parts. -/
theorem Prunes.left_merge (h : Prunes w t) (h' : Prunes w' t) : Prunes w (w.merge w') := by
  induction h generalizing w' with
  | pruned t => rw [HashTree.merge, ← h'.digest_eq]; exact .pruned w'
  | empty => cases h' <;> exact .empty
  | leaf v => cases h' <;> exact .leaf v
  | labeled x p ih =>
    cases h' with
    | pruned => rw [HashTree.merge]; exact .refl _; all_goals simp
    | labeled _ p' => exact .labeled x (ih p')
  | fork pl pr ihl ihr =>
    cases h' with
    | pruned => rw [HashTree.merge]; exact .refl _; all_goals simp
    | fork pl' pr' => exact .fork (ihl pl') (ihr pr')

theorem Prunes.right_merge (h : Prunes w t) (h' : Prunes w' t) : Prunes w' (w.merge w') := by
  induction h generalizing w' with
  | pruned t => rw [HashTree.merge]; exact .refl _
  | empty => cases h' <;> first | exact .empty | exact .pruned .empty
  | leaf v => cases h' <;> first | exact .leaf v | exact .pruned (.leaf v)
  | labeled x p ih =>
    cases h' with
    | pruned => rw [HashTree.merge, ← (Prunes.labeled x p).digest_eq]; exact .pruned _; all_goals simp
    | labeled _ p' => exact .labeled x (ih p')
  | fork pl pr ihl ihr =>
    cases h' with
    | pruned => rw [HashTree.merge, ← (Prunes.fork pl pr).digest_eq]; exact .pruned _; all_goals simp
    | fork pl' pr' => exact .fork (ihl pl') (ihr pr')

/-- What one of two witnesses shows, their join shows as well. -/
theorem Prunes.lookup_merge (h : Prunes w t) (h' : Prunes w' t) (ordered : t.Ordered) {path : List ByteArray} (known : w.lookup path ≠ .unknown) :
    (w.merge w').lookup path = w.lookup path :=
  (((h.left_merge h').lookup ((h.merge h').ordered ordered) path).resolve_left known).symm

theorem Prunes.lookup_merge' (h : Prunes w t) (h' : Prunes w' t) (ordered : t.Ordered) {path : List ByteArray} (known : w'.lookup path ≠ .unknown) :
    (w.merge w').lookup path = w'.lookup path :=
  (((h.right_merge h').lookup ((h.merge h').ordered ordered) path).resolve_left known).symm

end IC.HashTree

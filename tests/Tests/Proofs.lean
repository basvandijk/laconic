/-
What can be proved about certified maps and their witnesses, as somebody would use it who has a canister.
-/
import IC
import IC.CertifiedMap.Sound
import IC.CertifiedMap.Range
import IC.Http.Sound
import IC.Http.Sound.Routes

namespace Tests.Proofs

open IC

abbrev Names := CertifiedMap String String

/-! ## Maps -/

example : ((∅ : Names).insert "a" "1" |>.insert "b" "2" |>.erase "a")["a"]? = none := by simp [CertifiedMap.getElem?_erase]
example : ((∅ : Names).insert "a" "1" |>.insert "b" "2")["a"]? = some "1" := by simp [CertifiedMap.getElem?_insert]

/-- An upgrade saves the entries, and makes the same map of them. So its root hash is the same too. -/
example (m : Names) : CertifiedMap.ofList m.toList = m := m.ofList_toList

/-! ## Witnesses -/

/-- The witness for a key belongs to the certified data. -/
example (m : Names) (k : String) : (m.witness k).rootHash = m.rootHash := congrArg Digest.bytes (m.digest_witness k fun _ => rfl)

/-- It shows what the map has there. -/
example (m : Names) (k : String) : (m.witness k).lookup [toLabel k] = match m[k]? with
    | some v => .found v.toUTF8
    | none => .absent := by
  rw [m.lookup_witness]
  cases m[k]? <;> rfl

/-- The same for maps in maps. -/
example (m : CertifiedMap Principal (CertifiedMap String Nat)) (p : Principal) (s : String) :
    (m.witness p (·.witness s)).lookup [toLabel p, toLabel s] = match m[p]?.bind (·[s]?) with
      | some n => .found (IC.Candid.pushNat n .empty)
      | none => .absent := by
  rw [m.lookup_witness]
  cases m[p]? with
  | none => rfl
  | some inner => simp only [Option.bind_some, inner.lookup_witness]; cases inner[s]? <;> rfl

/-- Two witnesses in one belong to the certified data as well, and say of both keys what the map has there. This is how `certified`
proves an answer about several keys. -/
example (m : Names) (j k : String) :
    let both := (m.witness j).merge (m.witness k)
    both.rootHash = m.rootHash ∧ ∀ key ∈ [j, k], both.lookup [toLabel key] = match m[key]? with | some x => .found x.toUTF8 | none => .absent := by
  have pruned (k : String) := m.prunes_witnessRange k k fun a => .refl (toHashTree a)
  have ordered : m.toHashTree.Ordered := CertifiedMap.ordered_toHashTree fun _ _ => trivial
  have one (k : String) : (m.witness k).lookup [toLabel k] = match m[k]? with | some x => .found x.toUTF8 | none => .absent := by
    rw [m.lookup_witness]; cases m[k]? <;> rfl
  have known (k : String) : (m.witness k).lookup [toLabel k] ≠ .unknown := by rw [one]; cases m[k]? <;> simp
  refine ⟨congrArg Digest.bytes (((pruned j).merge (pruned k)).digest_eq.trans m.digest_toHashTree), ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨((pruned j).lookup_merge (pruned k) ordered (known j)).trans (one j), ((pruned j).lookup_merge' (pruned k) ordered (known k)).trans (one k)⟩

/-- Whoever gets a tree from anybody, and has its root hash from the subnet, can trust what it shows: or two different strings are known
that have the same SHA-256 hash. -/
example (t w : HashTree) (complete : t.Complete) (ordered : t.Ordered) (h : w.digest = t.digest) (path : List ByteArray) (v : ByteArray)
    (found : w.lookup path = .found v) : t.lookup path = .found v ∨ ∃ x ∈ w.inputs, ∃ y ∈ t.inputs, x ≠ y ∧ sha256 x = sha256 y := by
  rcases HashTree.lookup_sound complete ordered h path with h | h | h
  · simp [found] at h
  · exact .inl (h ▸ found)
  · exact .inr h

/-- The same for the tree of a map. -/
example (m : Names) (w : HashTree) (h : w.rootHash = m.rootHash) (k : String) (v : ByteArray) (found : w.lookup [toLabel k] = .found v) :
    m[k]?.map (·.toUTF8) = some v ∨ ∃ x ∈ w.inputs, ∃ y ∈ m.toHashTree.inputs, x ≠ y ∧ sha256 x = sha256 y := by
  rcases m.lookup_sound (fun _ _ => ⟨trivial, trivial⟩) h k [] with h | h | h
  · simp [found] at h
  · rw [found] at h
    cases hk : m[k]? with
    | none => simp [hk] at h
    | some x => rw [hk] at h; cases h; exact .inl rfl
  · exact .inr h

structure Profile where
  name : String
  age : Nat
instance : ToHashTree Profile := .fields fun p => [("name", .of p.name), ("age", .of p.age)]

/-- And for a field of a structure in a map. -/
example (m : CertifiedMap Principal Profile) (w : HashTree) (h : w.rootHash = m.rootHash) (k : Principal) (v : ByteArray)
    (found : w.lookup [toLabel k, "age".toUTF8] = .found v) :
    (∃ p, m[k]? = some p ∧ (toHashTree p).lookup ["age".toUTF8] = .found v) ∨
    ∃ x ∈ w.inputs, ∃ y ∈ m.toHashTree.inputs, x ≠ y ∧ sha256 x = sha256 y := by
  have values (e : Principal × Profile) (_ : e ∈ m.toList) : (toHashTree e.2).Complete ∧ (toHashTree e.2).Ordered :=
    CertifiedMap.complete_ordered_ofList (by simp; exact ⟨⟨trivial, trivial⟩, trivial, trivial⟩)
  rcases m.lookup_sound values h k ["age".toUTF8] with h | h | h
  · rw [found] at h; cases h
  · rw [found] at h
    cases hk : m[k]? with
    | none => simp [hk] at h
    | some p => rw [hk] at h; exact .inl ⟨p, rfl, h.symm⟩
  · exact .inr h

/-! ## Web pages -/

open IC.Http (Path)
open IC.Http.Internal

/-- Whatever a node sends with the tree that the subnet has certified: if the gateway accepts it for a path and a request, it is the response that the canister
has put there. Otherwise two different strings are known that have the same SHA-256 hash. -/
example {t : Routes} (pages : Pages t) (tree : HashTree) (root : tree.digest = (toHashTree pages).digest) (path : Path) (plain : path.Plain)
    (labels : List String) (expression request response : Digest) (accepted : accepts tree path labels expression request response) :
    (∃ answers, pages.site.find path = some (labels, .page expression answers) ∧ answers[request]? = some ⟨response⟩) ∨
      ∃ x ∈ tree.inputs, ∃ y ∈ (toHashTree pages).inputs, x ≠ y ∧ sha256 x = sha256 y :=
  Site.accepted_only pages.made plain root accepted

/-- So what was made for one address is accepted for another one only if the same function gets the same arguments there. -/
example {t : Routes} (pages : Pages t) (path other : Path) (query query' : String) (r : Route) (arguments : List (String × Option String)) (e : Entry)
    (here : t.page? path query = some (r, arguments)) (there : pages.site.find other = some ((t.place r path).labels, e))
    (same : r.coverage.queryText query' = r.coverage.queryText query) : t.page? other query' = some (r, arguments) :=
  Routes.page_of_proof pages.marked here there same

/-- And what the canister has put there, it can prove. -/
example {t : Routes} (pages : Pages t) (path : Path) (labels : List String) (expression request : Digest) (answers : CertifiedMap Digest Answer) (a : Answer)
    (found : pages.site.find path = some (labels, .page expression answers)) (answer : answers[request]? = some a) :
    accepts (pages.site.witness path request) path labels expression request a.response :=
  (Site.accepted pages.site found answer).2

/-! ## What the theorems rest on -/

-- All theorems of the library need no other axioms than these three, which are Lean's own.
open Lean in
/-- info: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in run_cmd
  let env ← getEnv
  let isOurs (name : Name) : Bool := (env.getModuleIdxFor? name).any fun i => (`IC).isPrefixOf env.header.moduleNames[i]!
  let theorems := env.constants.map₁.fold (init := #[]) fun all name info => if info.isTheorem && isOurs name then all.push name else all
  let axioms ← theorems.foldlM (init := NameSet.empty) fun all name => return (← collectAxioms name).foldl (·.insert ·) all
  logInfo m!"{axioms.toArray.qsort Name.lt}"

end Tests.Proofs

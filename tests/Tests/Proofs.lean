/-
What can be proved about hash trees, as somebody would use it who has a canister.
-/
import IC
import IC.HashTree.Sound

namespace Tests.Proofs

open IC

/-- Whoever gets a tree from anybody, and has its root hash from the subnet, can trust what it shows: or two different strings are known
that have the same SHA-256 hash. -/
example (t w : HashTree) (complete : t.Complete) (ordered : t.Ordered) (h : w.digest = t.digest) (path : List ByteArray) (v : ByteArray)
    (found : w.lookup path = .found v) : t.lookup path = .found v ∨ ∃ x ∈ w.inputs, ∃ y ∈ t.inputs, x ≠ y ∧ sha256 x = sha256 y := by
  rcases HashTree.lookup_sound complete ordered h path with h | h | h
  · simp [found] at h
  · exact .inl (h ▸ found)
  · exact .inr h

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

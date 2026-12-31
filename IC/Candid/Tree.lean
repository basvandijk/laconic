import Std.Data.TreeMap.Basic
import Std.Data.DTreeMap.Internal.WF.Lemmas

/-!
Making a tree map of entries that come one after another, such as those of a message.

A map is sent in the order of its keys. Then nothing has to be searched: an entry is put after those that
are there, and each entry becomes a node of the tree once, in the way of Haskell's `Data.Map.fromList`. From
the first entry whose key does not come after all others, they are inserted one by one.

This uses internals of Lean's standard library, which can be others in the next version of Lean. Inserting all
entries, as `Growing.map` does, gives the same map with much more work.
-/

namespace IC.Candid

open Std (TreeMap TransCmp)
open Std.DTreeMap.Internal (Impl)

/-- Entries in ascending order, the last one first. Each has the tree of those that are between it and the
one before it here, and waits for as many after it. `size` is what its tree has then. -/
inductive Spine (κ α : Type) where
  | nil
  | cons (size : Nat) (k : κ) (a : α) (left : Impl κ fun _ => α) (before : Spine κ α)
      (balanced : left.Balanced) (full : size = 2 * left.size + 1)

namespace Spine

variable {κ α : Type}

/-- The entries. Only proofs use this. -/
def toListModel : Spine κ α → List ((_ : κ) × α)
  | nil => []
  | cons _ k a left before _ _ => before.toListModel ++ left.toListModel ++ [⟨k, a⟩]

/-- Adds an entry, and before it those of the tree `left`. -/
def push (size : Nat) (k : κ) (a : α) (left : Impl κ fun _ => α) (balanced : left.Balanced)
    (full : size = 2 * left.size + 1) : Spine κ α → Spine κ α
  | nil => cons size k a left nil balanced full
  | before@(cons size' k' a' left' before' balanced' full') =>
    if h : size' = size then
      -- As many before the entry `k'` as after it, so its tree is complete.
      push (size + size + 1) k a (.inner size k' a' left' left)
        (.inner balanced' balanced (by simp only [Impl.BalancedAtRoot, Std.DTreeMap.Internal.delta]; omega) (by omega)) (by simp only [Impl.size]; omega) before'
    else cons size k a left before balanced full

theorem toListModel_push {size : Nat} {k : κ} {a : α} {left : Impl κ fun _ => α} {balanced full} {s : Spine κ α} :
    (s.push size k a left balanced full).toListModel = s.toListModel ++ left.toListModel ++ [⟨k, a⟩] := by
  induction s generalizing size left with
  | nil => rfl
  | cons size' k' a' left' before' balanced' full' ih =>
    rw [push]; split
    · simp [ih, toListModel]
    · rfl

/-- The tree of the entries, and of those in `right` after them. -/
def toTree (right : Impl κ fun _ => α) (balanced : right.Balanced) : Spine κ α → { t : Impl κ fun _ => α // t.Balanced }
  | nil => ⟨right, balanced⟩
  | cons _ k a left before balanced' _ =>
    let t := Impl.link k a left right balanced' balanced
    before.toTree t.impl t.balanced_impl

theorem toListModel_toTree [Ord κ] {right : Impl κ fun _ => α} {balanced} {s : Spine κ α} :
    (s.toTree right balanced).1.toListModel = s.toListModel ++ right.toListModel := by
  induction s generalizing right with
  | nil => rfl
  | cons _ k a left before _ _ ih => simp [toTree, ih, toListModel]

/-- Does `k` come after the last key? -/
@[inline] def endsBefore (cmp : κ → κ → Ordering) (k : κ) : Spine κ α → Bool
  | nil => true
  | cons _ last .. => (cmp last k).isLT

theorem lt_of_endsBefore {cmp : κ → κ → Ordering} [TransCmp cmp] {k : κ} {s : Spine κ α} (h : s.endsBefore cmp k)
    (ordered : s.toListModel.Pairwise (cmp ·.1 ·.1 = .lt)) : ∀ e ∈ s.toListModel, cmp e.1 k = .lt := by
  cases s with
  | nil => simp [toListModel]
  | cons _ last _ left before =>
    have h : cmp last k = .lt := by simpa [endsBefore] using h
    intro e he
    rcases List.mem_append.1 he with he | he
    · exact TransCmp.lt_trans ((List.pairwise_append.1 ordered).2.2 e he _ (List.mem_singleton_self _)) h
    · simp_all

end Spine

/-- A tree map in the making. -/
inductive Growing (cmp : κ → κ → Ordering) (α : Type) where
  /-- The keys have ascended so far. -/
  | ascending (entries : Spine κ α) (ordered : ∀ [TransCmp cmp], entries.toListModel.Pairwise (cmp ·.1 ·.1 = .lt))
  | map (m : TreeMap κ α cmp)

namespace Growing

variable {κ α : Type} {cmp : κ → κ → Ordering}

/-- A map that is to have `n` entries. If they are few, it is cheaper to insert them. -/
def new (n : Nat) : Growing cmp α := if n < 5 then .map ∅ else .ascending .nil .nil

/-- The map of the entries. -/
def toMap : Growing cmp α → TreeMap κ α cmp
  | ascending entries ordered =>
    let t := entries.toTree .leaf .leaf
    letI : Ord κ := ⟨cmp⟩
    ⟨⟨t.1, .wf t.2 fun {_} => by simpa [Impl.Ordered, t, Spine.toListModel_toTree] using ordered⟩⟩
  | map m => m

/-- Adds an entry. If its key does not come after all others, `insert` does it. -/
@[specialize] def add (insert : TreeMap κ α cmp → κ → α → TreeMap κ α cmp) (m : Growing cmp α) (k : κ) (a : α) : Growing cmp α :=
  match m with
  | ascending entries ordered =>
    if h : entries.endsBefore cmp k then
      ascending (entries.push 1 k a .leaf .leaf rfl) (by
        simpa [Spine.toListModel_push, List.pairwise_append] using ⟨ordered, Spine.lt_of_endsBefore h ordered⟩)
    else map (insert (ascending entries ordered).toMap k a)
  | map m => map (insert m k a)

end Growing

end IC.Candid

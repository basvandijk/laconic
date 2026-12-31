/-
A tree map that is read (IC/Candid/Tree.lean) is the one that its entries give if they are inserted one after another.
That is proved here, for all entries, in any order of the keys.
-/
import IC
import Std.Data.TreeMap.Lemmas
import Std.Data.TreeSet.Lemmas

namespace Tests.Tree

open Std IC.Candid
open Std.DTreeMap.Internal (Impl)
open scoped Std.TreeMap

variable {κ α : Type} {cmp : κ → κ → Ordering}

theorem toList_ascending (s : Spine κ α) (ordered) :
    (Growing.ascending s ordered : Growing cmp α).toMap.toList = s.toListModel.map fun e => (e.1, e.2) := by
  letI : Ord κ := ⟨cmp⟩
  show Impl.Const.toList _ = _
  rw [Impl.Const.toList_eq_toListModel_map]
  simp [Growing.toMap, Spine.toListModel_toTree]

theorem toMap_new (n : Nat) : (Growing.new n : Growing cmp α).toMap ~m ∅ := by
  unfold Growing.new
  split
  · exact .rfl
  · exact .of_toList_perm (.of_eq (toList_ascending .nil .nil))

/-- To add an entry is to insert it into the map. -/
theorem toMap_add [TransCmp cmp] (m : Growing cmp α) (k : κ) (a : α) : (m.add .insert k a).toMap ~m m.toMap.insert k a := by
  cases m with
  | map m => exact .rfl
  | ascending s ordered =>
    unfold Growing.add
    dsimp only
    split
    · rename_i h
      letI : BEq κ := ⟨fun x y => cmp x y == .eq⟩
      haveI : LawfulBEqCmp cmp := ⟨fun {a b} => by show _ ↔ (cmp a b == .eq) = true; simp⟩
      refine .of_toList_perm (.trans ?_ TreeMap.toList_insert_perm.symm)
      rw [toList_ascending, toList_ascending, Spine.toListModel_push, List.filter_eq_self.2]
      · simp only [Impl.toListModel_leaf, List.append_nil, List.map_append, List.map_cons, List.map_nil]
        exact List.perm_append_comm (l₂ := [(k, a)])
      · intro entry found
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 found
        have : cmp k e.1 = .gt := OrientedCmp.gt_of_lt (Spine.lt_of_endsBefore h ordered e he)
        have : (k == e.1) = false := (LawfulBEqCmp.not_compare_eq_iff_beq_eq_false (cmp := cmp)).1 (by simp [this])
        simp [this]
    · exact .rfl

/-- The same for sets, which keep the first of equal elements. -/
theorem toMap_addIfNew [TransCmp cmp] (m : Growing cmp Unit) (k : κ) :
    (m.add .insertIfNew k ()).toMap ~m m.toMap.insertIfNew k () := by
  cases m with
  | map m => exact .rfl
  | ascending s ordered =>
    unfold Growing.add
    dsimp only
    split
    · rename_i h
      letI : BEq κ := ⟨fun x y => cmp x y == .eq⟩
      haveI : LawfulBEqCmp cmp := ⟨fun {a b} => by show _ ↔ (cmp a b == .eq) = true; simp⟩
      have keys (s : Spine κ Unit) (o) : (Growing.ascending s o : Growing cmp Unit).toMap.keys = s.toListModel.map (·.1) := by
        rw [← TreeMap.map_fst_toList_eq_keys, toList_ascending, List.map_map]; rfl
      have absent : ¬ k ∈ (Growing.ascending s ordered : Growing cmp Unit).toMap := by
        intro found
        obtain ⟨x, hx, eq⟩ := List.contains_iff_exists_mem_beq.1 (TreeMap.contains_keys.trans (TreeMap.contains_iff_mem.2 found))
        rw [keys] at hx
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
        have := LawfulBEqCmp.compare_eq_iff_beq (cmp := cmp) |>.2 eq
        simp [OrientedCmp.gt_of_lt (Spine.lt_of_endsBefore h ordered e he)] at this
      refine .of_keys_unit_perm (.trans ?_ TreeMap.keys_insertIfNew_perm.symm)
      rw [ite_eq_right absent, keys, keys, Spine.toListModel_push]
      simp only [Impl.toListModel_leaf, List.append_nil, List.map_append, List.map_cons, List.map_nil]
      exact List.perm_append_comm (l₂ := [k])
    · exact .rfl

/-- The map that is read. `n` is the number of entries that the sender announces. -/
theorem readMap [TransCmp cmp] (n : Nat) (entries : List (κ × α)) :
    (entries.foldl (fun m (k, a) => m.add .insert k a) (Growing.new n : Growing cmp α)).toMap.toList
      = (entries.foldl (fun m (k, a) => m.insert k a) (∅ : TreeMap κ α cmp)).toList := by
  have all (m : Growing cmp α) (t : TreeMap κ α cmp) (h : m.toMap ~m t) :
      (entries.foldl (fun m (k, a) => m.add .insert k a) m).toMap ~m entries.foldl (fun t (k, a) => t.insert k a) t := by
    induction entries generalizing m t with
    | nil => exact h
    | cons e entries ih => exact ih _ _ ((toMap_add m e.1 e.2).trans (h.insert e.1 e.2))
  exact TreeMap.equiv_iff_toList_eq.1 (all _ _ (toMap_new n))

/-- The set that is read. -/
theorem readSet [TransCmp cmp] (n : Nat) (elements : List κ) :
    (⟨(elements.foldl (fun s k => s.add .insertIfNew k ()) (Growing.new n : Growing cmp Unit)).toMap⟩ : TreeSet κ cmp).toList
      = (elements.foldl (·.insert ·) (∅ : TreeSet κ cmp)).toList := by
  have all (m : Growing cmp Unit) (s : TreeSet κ cmp) (h : m.toMap ~m s.inner) :
      (elements.foldl (fun s k => s.add .insertIfNew k ()) m).toMap ~m (elements.foldl (·.insert ·) s).inner := by
    induction elements generalizing m s with
    | nil => exact h
    | cons k elements ih => exact ih _ _ ((toMap_addIfNew m k).trans (h.insertIfNew k ()))
  exact TreeMap.equiv_iff_keys_unit_eq.1 (all _ _ (toMap_new n))

end Tests.Tree

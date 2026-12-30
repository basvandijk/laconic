/-
Which entries a loop over a part of a map comes to, in terms of the keys that a program has. Over `m[a...b]` these are the ones whose
keys are from `a` on and before `b` (`loop_rco`), over `m.under p` those whose keys begin with `p` (`loop_under`), and over
`m.startingWith text` those whose keys begin with this text (`loop_startingWith`). It comes to each of them once, in the order of the
keys (`ascending`), or in the opposite one with `reverse`. For the other ranges this follows from `loop_over` and what
IC/StableKey/Range.lean says about them.

Proofs/Main.lean is about trees, whose keys are bytes. This joins it with the laws of `StableKey` and `OrderedKey`, which say what the
bytes of a key are and in which order they come. The values stay bytes. Loops over the keys alone, `count` and `clear` take the same
steps, but nothing is said about them here.
-/
import Proofs.Main
import IC.StableKey.Range

namespace IC.StableTree

open StableKey (toBytes ofBytes? compare_toBytes ofBytes?_toBytes toBytes_inj)
open scoped Classical

variable {S : Nat} [PageSize S] {s : Mem} {now : Maps} {roots : List Nat} {root : Nat}

/-! ## The code of a loop

The loops of a map are in IC/StableMap.lean, in the monads of a canister. These are the same steps for the model of memory. -/

/-- The range of these keys in the tree `root` (`Slice.begin`). -/
abbrev rangeIn (root : Nat) (range : StableKey.Range κ) (down : Bool) : Range := { root, start := range.start, stop := range.stop, down }

/-- The entries behind a place, but at most `limit` of them (`collectFrom`). There is no result if the bytes of a key are none of the
type `κ`. -/
def collect [StableKey κ] (range : Range) (cursor : Cursor) : (limit : Nat) → Model S (List (κ × Bytes))
  | 0 => pure []
  | limit + 1 => do
    let cursor ← range.next cursor
    if !cursor.isEntry then return []
    match ofBytes? cursor.key with
    | some k => return (k, cursor.value.list) :: (← collect range cursor limit)
    | none => fun _ => none

/-- What a loop over a part of the map with the tree `root` comes to, but at most the first `limit` entries. -/
def loop [StableKey κ] (root : Nat) (range : StableKey.Range κ) (down : Bool) (limit : Nat) : Model S (List (κ × Bytes)) := do
  let range := rangeIn root range down
  collect range (← range.begin) limit

/-! ## Ranges of keys and of bytes -/

/-- The same bytes are in a range of keys and in the part of a tree. -/
theorem has_iff_contains {range : StableKey.Range κ} {down : Bool} {x : ByteArray} : (rangeIn root range down).Has x.list ↔ range.Contains x := by
  simp [Range.Has, Under, StableKey.Range.Contains, compare_list, compare_bytes_lt, Std.LawfulOrderOrd.isLE_compare]

/-- The bytes are ordered as the keys are. -/
theorem toBytes_lt [StableKey κ] [Ord κ] [OrderedKey κ] {a b : κ} : (toBytes a).list < (toBytes b).list ↔ compare a b = .lt := by
  rw [← compare_bytes_lt, ← compare_list, compare_toBytes]

/-- When a loop has come to an entry, those behind it are ahead. -/
private theorem ahead_next {r : Range} {last : Option Bytes} {es rest : List (Bytes × Bytes)} {e : Bytes × Bytes} (hs : Sorted es)
    (h : r.ahead last es = e :: rest) : r.ahead (some e.1) es = rest := by
  have mem : e ∈ r.ahead last es := by simp [h]
  have order : (r.ahead last es).Pairwise fun a b => if r.down then b.1 < a.1 else a.1 < b.1 := by
    have := hs.filter fun e => decide (r.IsAhead last e.1)
    unfold Range.ahead
    cases r.down
    · simpa using this
    · simpa using List.pairwise_reverse.2 this
  have further : r.ahead (some e.1) es = (r.ahead last es).filter fun x => decide (if r.down then x.1 < e.1 else e.1 < x.1) := by
    have ahead : r.IsAhead last e.1 := by unfold Range.ahead at mem; split at mem <;> simp at mem <;> exact mem.2
    have same : (fun x : Bytes × Bytes => decide (r.IsAhead (some e.1) x.1)) =
        fun x => decide (if r.down then x.1 < e.1 else e.1 < x.1) && decide (r.IsAhead last x.1) := funext fun x => by
      rw [← Bool.decide_and]
      refine decide_eq_decide.2 ?_
      simp only [Range.IsAhead] at ahead ⊢
      cases hd : r.down <;> simp only [hd] at ahead ⊢ <;> grind [List.lt_trans]
    unfold Range.ahead
    simp only [same, ← List.filter_filter]
    split <;> simp [*, List.filter_reverse]
  rw [h] at order further
  rw [further, List.filter_cons_of_neg (by cases r.down <;> simp [List.lt_irrefl]), List.filter_eq_self]
  exact fun x hx => decide_eq_true ((List.pairwise_cons.1 order).1 x hx)

/-! ## Loops -/

section
variable [StableKey κ] {es : List (κ × Bytes)}

/-- The entries of a map as its tree has them. -/
def raw (es : List (κ × Bytes)) : List (Bytes × Bytes) := es.map fun e => ((toBytes e.1).list, e.2)

private theorem collect_ok {r : Range} {last : Option Bytes} {c : Cursor} (h : StoreOk S s roots) (hr : r.root ∈ roots)
    (hk : r.valueLimit = none) (hc : r.CursorOk s last c) (he : r.ahead last (entries S s r.root) = raw es) (limit : Nat) :
    Post (collect (S := S) r c limit) s fun found s' => s' = s ∧ found = es.take limit := by
  induction limit generalizing last c es with
  | zero => exact .pure ⟨rfl, rfl⟩
  | succ limit ih =>
    refine .seq (next_ok h hr hc) ?_
    rintro c' _ ⟨rfl, result⟩
    rw [he] at result
    cases es with
    | nil => simp only [raw, List.map_nil] at result; simp only [result.1]; exact .pure ⟨rfl, rfl⟩
    | cons e es =>
      obtain ⟨isEntry, key, value, hc'⟩ := result
      simp only [isEntry, list_inj.1 key, ofBytes?_toBytes, Bool.not_true, Bool.false_eq_true, ite_false]
      refine .seq (ih hc' (ahead_next (h.sorted hr) he)) ?_
      rintro found _ ⟨rfl, rfl⟩
      exact .pure ⟨rfl, by simp [value, hk, firstOf]⟩

/-- The entries that a loop has to come to: those whose keys are wanted, from the first to the last, or from the last to the first. -/
noncomputable def part (es : List (κ × Bytes)) (wanted : κ → Prop) (down : Bool) : List (κ × Bytes) :=
  let part := es.filter fun e => wanted e.1
  if down then part.reverse else part

/-- A loop comes to the entries in its range, and leaves the memory as it is. `Represents` says which entries the trees in this memory have.
It holds of a new store, and after every operation (`every_operation_is_right`). -/
theorem loop_ok (h : Represents S s roots now) (he : now.of root = some (raw es)) (range : StableKey.Range κ) (down : Bool) (limit : Nat) :
    loop (S := S) root range down limit s = some ((part es (fun k => range.Contains (toBytes k)) down).take limit, s) := by
  have there := h.of root
  rw [he] at there
  split at there
  · next hr =>
    have ahead : (rangeIn root range down).ahead none (entries S s root) = raw (part es (fun k => range.Contains (toBytes k)) down) := by
      have same : (fun e : κ × Bytes => decide ((rangeIn root range down).IsAhead none (toBytes e.1).list)) =
          fun e => decide (range.Contains (toBytes e.1)) :=
        funext fun e => decide_eq_decide.2 (by simp [Range.IsAhead, has_iff_contains])
      rw [← Option.some.inj there, raw, Range.ahead, List.filter_map]
      cases down <;> simp [raw, part, Function.comp_def, same, List.map_reverse]
    have ⟨_, _, e, same, found⟩ : Post (loop (S := S) root range down limit) s fun found s' =>
        s' = s ∧ found = (part es (fun k => range.Contains (toBytes k)) down).take limit := by
      refine .seq (begin_ok h.store hr) ?_
      rintro c _ ⟨rfl, hc⟩
      exact collect_ok h.store hr rfl hc ahead limit
    rw [e, same, found]
  · exact nomatch there

section
variable {limit : Nat} (h : Represents S s roots now) (he : now.of root = some (raw es)) (enough : es.length ≤ limit) (down : Bool)
include h he enough

/-- A complete loop over a range, if it is known which keys that has. IC/StableKey/Range.lean says it of all kinds of ranges, and of a
range in a range. -/
theorem loop_over {range : StableKey.Range κ} {wanted : κ → Prop} (hw : ∀ k, range.Contains (toBytes k) ↔ wanted k) :
    loop (S := S) root range down limit s = some (part es wanted down, s) := by
  rw [loop_ok h he, show (fun k => range.Contains (toBytes k)) = wanted from funext fun k => propext (hw k), List.take_of_length_le]
  refine Nat.le_trans ?_ enough
  unfold part
  split <;> simp [List.length_filter_le]

/-- `m.under p`, and `(m.under p).reverse` if it is `down`. -/
theorem loop_under [KeyBeginning π κ] (p : π) : loop (S := S) root (.under p) down limit s =
    some (part es (fun k => KeyBeginning.first k = p) down, s) :=
  loop_over h he enough down (StableKey.Range.contains_under p)

/-- `m[a...b]`, and `m[a...b].reverse` if it is `down`. -/
theorem loop_rco [Ord κ] [OrderedKey κ] (a b : κ) : loop (S := S) root (StableKey.ToRange.toRange (a...b)) down limit s =
    some (part es (fun k => (compare a k).isLE ∧ compare k b = .lt) down, s) :=
  loop_over h he enough down (StableKey.ToRange.contains_rco a b)

end

/-- `m.startingWith text`, and `(m.startingWith text).reverse` if it is `down`. -/
theorem loop_startingWith {es : List (String × Bytes)} (h : Represents S s roots now) (he : now.of root = some (raw es))
    (enough : es.length ≤ limit) (down : Bool) (text : String) : loop (S := S) root (.startingWith text) down limit s =
    some (part es (fun k => text.toList <+: k.toList) down, s) :=
  loop_over h he enough down (StableKey.Range.contains_startingWith text)

omit [PageSize S] in
/-- The entries of a map are in the order of their keys, and no key comes twice. -/
theorem ascending [Ord κ] [OrderedKey κ] (h : Represents S s roots now) (he : now.of root = some (raw es)) :
    es.Pairwise fun a b => compare a.1 b.1 = .lt :=
  (List.pairwise_map.1 (h.sorted he)).imp toBytes_lt.1

/-! ## How a map gets its entries

A new tree has none, which is `raw []`. If a program inserts only keys of the type `κ`, its tree always has the form `raw es`. -/

theorem put_raw [Ord κ] [OrderedKey κ] (k : κ) (value : Bytes) : put (toBytes k).list value (raw es) =
    raw ((es.filter fun e => compare e.1 k = .lt) ++ (k, value) :: es.filter fun e => compare k e.1 = .lt) := by
  simp [put, raw, List.filter_map, Function.comp_def, toBytes_lt]

theorem without_raw (k : κ) : without (toBytes k).list (raw es) = raw (es.filter fun e => e.1 ≠ k) := by
  simp [without, raw, List.filter_map, Function.comp_def, list_inj, toBytes_inj]

end

/-- info: 'IC.StableTree.loop_rco' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms loop_rco
/-- info: 'IC.StableTree.loop_under' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms loop_under

end IC.StableTree

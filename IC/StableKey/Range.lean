import Init.Data.Range.Polymorphic.PRange
import IC.StableKey.Constructors

/-!
Which part of a map: from which bytes on, and up to which.

One kind of range is enough for all of them. The byte string that comes right after `b` is `b` and a byte 0, so
"after `b`" is "from there on", and "up to `b`" is "before it". The keys that begin with some others are those
from their bytes on, up to the first byte string that does not begin with them.
-/

namespace IC

open StableKey

/-- The keys of the type `κ` whose bytes are `start` or come after it, and before `stop` if there is one. -/
structure StableKey.Range (κ : Type) where
  start : ByteArray := .empty
  stop : Option ByteArray := none

namespace StableKey.Range

/-- Are these bytes in the range? -/
def Contains (range : StableKey.Range κ) (bytes : ByteArray) : Prop :=
  (compare range.start bytes).isLE ∧ ∀ stop, range.stop = some stop → compare bytes stop = .lt

/-- The byte string right after `bytes`. -/
def next (bytes : ByteArray) : ByteArray := bytes.push 0

/-- The first byte string after all those that begin with `bytes`, unless there is none: the last byte that is not 255 becomes one more, and
those behind it go. -/
def skip (bytes : ByteArray) : Option ByteArray := go bytes.size (Nat.le_refl _)
where
  go : (i : Nat) → i ≤ bytes.size → Option ByteArray
    | 0, _ => none
    | i + 1, h => if bytes[i] = 255 then go i (Nat.le_of_succ_le h) else some ((bytes.extract 0 i).push (bytes[i] + 1))

/-- All keys whose bytes begin with these. -/
def beginning (bytes : ByteArray) : StableKey.Range κ := { start := bytes, stop := skip bytes }

/-- The keys that are in both ranges: those of one owner from some number on, for example. -/
def inter (a b : StableKey.Range κ) : StableKey.Range κ where
  start := if (compare a.start b.start).isLE then b.start else a.start
  stop := match a.stop, b.stop with
    | none, stop | stop, none => stop
    | some s, some t => some (if (compare s t).isLE then s else t)

instance : Inter (StableKey.Range κ) := ⟨inter⟩

/-! ## Laws -/

theorem contains_inter (a b : StableKey.Range κ) (x : ByteArray) : (a ∩ b).Contains x ↔ a.Contains x ∧ b.Contains x := by
  have total {s t : ByteArray} (h : ¬ (compare s t).isLE) : (compare t s).isLE := by
    rw [Std.OrientedOrd.eq_swap (a := t) (b := s)]
    cases e : compare s t <;> simp_all
  have start : (compare (a ∩ b).start x).isLE ↔ (compare a.start x).isLE ∧ (compare b.start x).isLE := by
    show (compare (if _ then _ else _) x).isLE ↔ _
    split
    · next h => exact ⟨fun h' => ⟨Std.TransOrd.isLE_trans h h', h'⟩, fun h' => h'.2⟩
    · next h => exact ⟨fun h' => ⟨h', Std.TransOrd.isLE_trans (total h) h'⟩, fun h' => h'.1⟩
  have stop : (∀ s, (a ∩ b).stop = some s → compare x s = .lt) ↔
      (∀ s, a.stop = some s → compare x s = .lt) ∧ (∀ s, b.stop = some s → compare x s = .lt) := by
    show (∀ s, (match a.stop, b.stop with | none, stop | stop, none => stop | some s, some t => some _) = some s → _) ↔ _
    cases a.stop <;> cases b.stop <;> simp
    next s t =>
      split
      · next h => exact ⟨fun h' => ⟨h', Std.TransCmp.lt_of_lt_of_isLE h' h⟩, fun h' => h'.1⟩
      · next h => exact ⟨fun h' => ⟨Std.TransCmp.lt_of_lt_of_isLE h' (total h), h'⟩, fun h' => h'.2⟩
  simp only [Contains, start, stop]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨h1, h3⟩, h2, h4⟩
  · rintro ⟨⟨h1, h3⟩, h2, h4⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩

theorem compare_lt_next (a b : List UInt8) : compare a b = .lt ↔ (compare (a ++ [0]) b).isLE := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp
    | cons y b =>
      simp only [List.compare_nil_cons, List.nil_append, List.compare_cons_cons, true_iff]
      rw [compare_uint8]
      rcases Nat.eq_zero_or_pos y.toNat with h | h
      · rw [h, Nat.compare_eq_eq.mpr (by rfl)]; cases b <;> simp
      · rw [Nat.compare_eq_lt.mpr (by exact h)]; rfl
  | cons x a ih =>
    cases b with
    | nil => simp
    | cons y b =>
      simp only [List.cons_append, List.compare_cons_cons]
      cases compare x y <;> simp [Ordering.then, ih]

theorem compare_empty_isLE (x : ByteArray) : (compare ByteArray.empty x).isLE := by
  rw [IC.compare_bytes]; exact List.isLE_compare_nil_left

/-- To be after a key is to be at the byte string right after it, or after that. -/
theorem compare_next_isLE (a b : ByteArray) : (compare (next a) b).isLE ↔ compare a b = .lt := by
  rw [IC.compare_bytes, IC.compare_bytes, compare_lt_next, next, show (a.push 0).data.toList = _ from list_push a 0]

/-- To be a key or before it is to be before the byte string right after it. -/
theorem compare_next (a b : ByteArray) : compare a (next b) = .lt ↔ (compare a b).isLE := by
  have h := compare_next_isLE b a
  rw [Std.OrientedOrd.eq_swap (a := a) (b := b), Std.OrientedOrd.eq_swap (a := a) (b := next b)]
  cases e : compare b a <;> cases e' : compare (next b) a <;> simp_all

/-- The same as `skip`, for a list, from its first byte on. -/
def skipList : List UInt8 → Option (List UInt8)
  | [] => none
  | b :: bs => match skipList bs with
    | some bs => some (b :: bs)
    | none => if b = 255 then none else some [b + 1]

theorem list_skip (bytes : ByteArray) : (skip bytes).map list = skipList (list bytes) := by
  have last (bs : List UInt8) (b : UInt8) : skipList (bs ++ [b]) = if b = 255 then skipList bs else some (bs ++ [b + 1]) := by
    induction bs with
    | nil => simp [skipList]
    | cons c bs ih => simp only [List.cons_append, skipList, ih]; by_cases h : b = 255 <;> simp [h]
  have go (i : Nat) (h : i ≤ bytes.size) : (skip.go bytes i h).map list = skipList ((list bytes).take i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [skip.go, List.take_succ_eq_append_getElem (by rw [length_list]; exact h), last]
      show _ = if bytes[i] = 255 then _ else some (_ ++ [bytes[i] + 1])
      split
      · exact ih _
      · simp [list, List.extract_eq_take_drop]
  rw [skip, go, List.take_of_length_le (by rw [length_list]; exact Nat.le_refl _)]

theorem isPrefix_iff (p x : List UInt8) :
    p <+: x ↔ (compare p x).isLE ∧ ∀ s, skipList p = some s → compare x s = .lt := by
  have self (x : UInt8) : compare x x = .eq := Std.ReflOrd.compare_self
  induction p generalizing x with
  | nil => simp [skipList, List.isLE_compare_nil_left]
  | cons b p ih =>
    cases x with
    | nil => simp
    | cons c x =>
      rw [List.cons_prefix_cons, List.compare_cons_cons, skipList]
      rcases Nat.lt_trichotomy b.toNat c.toNat with h | h | h
      · have ne : b ≠ c := fun e => by rw [e] at h; omega
        have small : b ≠ 255 := fun e => by have := c.toNat_lt; rw [e] at h; simp at h; omega
        have lt : compare b c = .lt := by rw [compare_uint8]; exact Nat.compare_eq_lt.mpr h
        have gt : compare c b = .gt := by rw [compare_uint8]; exact Nat.compare_eq_gt.mpr h
        simp only [ne, lt, false_and, false_iff, not_and, Ordering.then, Ordering.isLE_lt, forall_const]
        intro all
        cases e : skipList p with
        | some s => have := all (b :: s) (by rw [e]); simp [gt] at this
        | none =>
          have := all [b + 1] (by rw [e]; simp [small])
          rw [List.compare_cons_cons, compare_uint8] at this
          have next : (b + 1).toNat = b.toNat + 1 := by
            rw [UInt8.toNat_add]; have := c.toNat_lt; simp only [UInt8.reduceToNat]; omega
          rw [next] at this
          rcases Nat.lt_or_eq_of_le (show b.toNat + 1 ≤ c.toNat from h) with h' | h'
          · rw [Nat.compare_eq_gt.mpr h'] at this; simp at this
          · rw [h', Nat.compare_eq_eq.mpr rfl] at this; cases x <;> simp at this
      · obtain rfl : b = c := UInt8.toNat_inj.mp h
        simp only [self, true_and, Ordering.then, ih x]
        cases e : skipList p with
        | some s => simp
        | none =>
          have small (h : b ≠ 255) : compare b (b + 1) = .lt := by
            have : b.toNat ≠ 255 := fun e => h (UInt8.toNat_inj.mp e)
            have := b.toNat_lt
            rw [compare_uint8, UInt8.toNat_add]
            exact Nat.compare_eq_lt.mpr (by simp only [UInt8.reduceToNat]; omega)
          by_cases h : b = 255 <;> simp [h, small]
      · have ne : b ≠ c := fun e => by rw [e] at h; omega
        have gt : compare b c = .gt := by rw [compare_uint8]; exact Nat.compare_eq_gt.mpr h
        simp [ne, gt]

/-- `beginning` has the keys whose bytes begin with those given, and no others. -/
theorem contains_beginning (p x : ByteArray) : (beginning (κ := κ) p).Contains x ↔ list p <+: list x := by
  simp [isPrefix_iff, ← list_skip, Contains, beginning, IC.compare_bytes]

end StableKey.Range

/-! ## Ranges of keys -/

/-- A range of keys `a...=b`, `a...b`, `a...*`, `*...b` and so on, as Lean writes them. -/
class StableKey.ToRange (ρ : Type) (κ : outParam Type) where
  toRange : ρ → StableKey.Range κ

namespace StableKey.ToRange
variable [StableKey κ]
open StableKey.Range

instance : StableKey.ToRange (Std.Rcc κ) κ := ⟨fun r => { start := toBytes r.lower, stop := some (next (toBytes r.upper)) }⟩
instance : StableKey.ToRange (Std.Rco κ) κ := ⟨fun r => { start := toBytes r.lower, stop := some (toBytes r.upper) }⟩
instance : StableKey.ToRange (Std.Rci κ) κ := ⟨fun r => { start := toBytes r.lower }⟩
instance : StableKey.ToRange (Std.Roc κ) κ := ⟨fun r => { start := next (toBytes r.lower), stop := some (next (toBytes r.upper)) }⟩
instance : StableKey.ToRange (Std.Roo κ) κ := ⟨fun r => { start := next (toBytes r.lower), stop := some (toBytes r.upper) }⟩
instance : StableKey.ToRange (Std.Roi κ) κ := ⟨fun r => { start := next (toBytes r.lower) }⟩
instance : StableKey.ToRange (Std.Ric κ) κ := ⟨fun r => { stop := some (next (toBytes r.upper)) }⟩
instance : StableKey.ToRange (Std.Rio κ) κ := ⟨fun r => { stop := some (toBytes r.upper) }⟩
instance : StableKey.ToRange (Std.Rii κ) κ := ⟨fun _ => {}⟩

/-! Keys that are ordered as their bytes are in `a...=b` if they are neither before `a` nor after `b`, and so on. -/

attribute [local simp] Contains toRange compare_next compare_next_isLE compare_empty_isLE compare_toBytes

theorem contains_rii (k : κ) : (toRange (*...* : Std.Rii κ)).Contains (toBytes k) := by simp

variable [Ord κ] [OrderedKey κ] (a b k : κ)

theorem contains_rcc : (toRange (a...=b)).Contains (toBytes k) ↔ (compare a k).isLE ∧ (compare k b).isLE := by simp
theorem contains_rco : (toRange (a...b)).Contains (toBytes k) ↔ (compare a k).isLE ∧ compare k b = .lt := by simp
theorem contains_rci : (toRange (a...*)).Contains (toBytes k) ↔ (compare a k).isLE := by simp
theorem contains_roc : (toRange (a<...=b)).Contains (toBytes k) ↔ compare a k = .lt ∧ (compare k b).isLE := by simp
theorem contains_roo : (toRange (a<...b)).Contains (toBytes k) ↔ compare a k = .lt ∧ compare k b = .lt := by simp
theorem contains_roi : (toRange (a<...*)).Contains (toBytes k) ↔ compare a k = .lt := by simp
theorem contains_ric : (toRange (*...=b)).Contains (toBytes k) ↔ (compare k b).isLE := by simp
theorem contains_rio : (toRange (*...b)).Contains (toBytes k) ↔ compare k b = .lt := by simp

end StableKey.ToRange

/-! ## The keys with a given beginning -/

/-- `π` is a beginning of the keys `κ`: the first component of a tuple or the first field of a structure, or a tuple
of the first few. -/
class KeyBeginning (π κ : Type) [StableKey κ] where
  push : π → ByteArray → ByteArray
  /-- The beginning of a key. -/
  first : κ → π
  push_eq : ∀ p bs, list (push p bs) = list bs ++ list (push p .empty)
  prefix_iff : ∀ p k, list (push p .empty) <+: last k ↔ first k = p

/-- The keys that begin with `p`. -/
def StableKey.Range.under [StableKey κ] [KeyBeginning π κ] (p : π) : StableKey.Range κ := beginning (KeyBeginning.push κ p .empty)

theorem StableKey.Range.contains_under [StableKey κ] [KeyBeginning π κ] (p : π) (k : κ) :
    (under (κ := κ) p).Contains (toBytes k) ↔ KeyBeginning.first k = p := by
  rw [under, contains_beginning]; exact KeyBeginning.prefix_iff p k

namespace KeyBeginning
variable [StableKey α] [StableKey β]

/-- Keys that end by themselves are not the beginning of each other. -/
theorem prefix_bytes_iff {a b : α} {r s : List UInt8} : bytes a ++ r <+: bytes b ++ s ↔ a = b ∧ r <+: s := by
  constructor
  · rintro ⟨t, h⟩
    have ha := read_bytes a (bs := (bytes a ++ r ++ t).toByteArray) (before := []) (after := r ++ t) (by simp)
    have hb := read_bytes b (bs := (bytes a ++ r ++ t).toByteArray) (before := []) (after := s) (by rw [h]; simp)
    rw [ha] at hb
    obtain ⟨rfl, _⟩ : a = b ∧ _ := by simpa using hb
    exact ⟨rfl, t, by simpa using h⟩
  · rintro ⟨rfl, t, rfl⟩; exact ⟨t, by simp⟩

-- In `m.under 2026` the keys say which type the number has.
@[default_instance 1001] instance : KeyBeginning α (α × β) where
  push := StableKey.push
  first := Prod.fst
  push_eq p bs := list_push_key p bs
  prefix_iff p k := by
    rw [last_pair]
    show bytes p <+: _ ↔ _
    have := prefix_bytes_iff (a := p) (b := k.1) (r := []) (s := last k.2)
    rw [List.append_nil] at this
    rw [this]; simp [eq_comm]

@[default_instance] instance [KeyBeginning π β] : KeyBeginning (α × π) (α × β) where
  push p bs := push β p.2 (StableKey.push p.1 bs)
  first k := (k.1, first k.2)
  push_eq p bs := by rw [push_eq, push_eq p.2 (StableKey.push p.1 .empty), list_push_key, list_push_key p.1]; simp
  prefix_iff p k := by
    rw [last_pair, push_eq, list_push_key, list_empty, List.nil_append, prefix_bytes_iff, prefix_iff]
    simp [Prod.ext_iff, eq_comm]

/-- For a type that has the bytes of `β`. -/
@[reducible] def via [KeyBeginning π β] (repr : α → β)
    (pushLast_eq : ∀ a, pushLast a .empty = pushLast (repr a) .empty := by exact fun _ => rfl) : KeyBeginning π α where
  push := push β
  first a := first (repr a)
  push_eq p bs := KeyBeginning.push_eq (κ := β) p bs
  prefix_iff p k := by rw [last, pushLast_eq]; exact prefix_iff p (repr k)

end KeyBeginning

/-- The strings that begin with a text. -/
def StableKey.Range.startingWith (text : String) : StableKey.Range String := beginning text.toUTF8

theorem StableKey.Range.contains_startingWith (text s : String) : (startingWith text).Contains (toBytes s) ↔ text.toList <+: s.toList := by
  have char (c : Char) : bytes c = String.utf8EncodeChar c := list_pushList ..
  have cons (c : Char) (l : List Char) : list (c :: l).utf8Encode = bytes c ++ list l.utf8Encode := by simp [List.utf8Encode, char]
  have utf8 (l m : List Char) : list l.utf8Encode <+: list m.utf8Encode ↔ l <+: m := by
    induction l generalizing m with
    | nil => simp [list_empty]
    | cons c l ih =>
      cases m with
      | nil => simp [cons, char, list_empty]
      | cons d m => rw [cons, cons, KeyBeginning.prefix_bytes_iff, ih, List.cons_prefix_cons]
  rw [startingWith, contains_beginning, ← utf8, String.utf8Encode_toList, String.utf8Encode_toList]; rfl

end IC

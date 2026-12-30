import IC.Sha256
import IC.StableKey.Class

/-!
The keys that this library knows.
-/

set_option linter.unusedSimpArgs false

namespace IC

open StableKey

namespace StableKey

theorem list_empty : list .empty = [] := rfl

/-! ## Numbers of a fixed size -/

/-- A number of `size` bytes. -/
@[reducible, inline] def ofWord (name : String) (size : Nat) (toWord : α → UInt64) (ofWord : UInt64 → α)
    (small : size ≤ 8) (h : ∀ a, ofWord (toWord a) = a ∧ (toWord a).toNat < 256 ^ size) : StableKey α :=
  .ofList (fun a => pushWord (toWord a) size)
    (fun bytes pos => if pos + size ≤ bytes.size then .ok (ofWord (wordAt bytes pos size)) (pos + size) else .error)
    (.basic name) (fun a => digits (toWord a).toNat size)
    (fun a bs => list_pushWord (toWord a) small bs)
    (fun a {bs before after} hb => by
      have value : wordAt bs before.length size = toWord a :=
        UInt64.toNat_inj.mp ((wordAt_digits _ small hb).trans (Nat.mod_eq_of_lt (h a).2))
      have there := size_of_list hb
      rw [length_digits] at there ⊢
      rw [ite_eq_left there, value, (h a).1])

theorem _root_.IC.OrderedKey.ofWord [Ord α] [StableKey α] (size : Nat) (toWord : α → UInt64) (small : size ≤ 8)
    (h : ∀ a, (toWord a).toNat < 256 ^ size)
    (push_eq : ∀ a : α, push a .empty = pushWord (toWord a) size .empty)
    (pushLast_eq : ∀ a : α, pushLast a .empty = pushWord (toWord a) size .empty)
    (order : ∀ a b, compare a b = compare (toWord a).toNat (toWord b).toNat) : OrderedKey α :=
  .ofList (fun a => digits (toWord a).toNat size)
    (fun a => by rw [push_eq, list_pushWord _ small]; rfl) (fun a => by rw [pushLast_eq, list_pushWord _ small]; rfl)
    (fun a b r s => by rw [compare_digits, Nat.mod_eq_of_lt (h a), Nat.mod_eq_of_lt (h b), order])

instance : StableKey UInt8 := .ofWord "nat8" 1 (·.toUInt64) (·.toUInt8) (by decide) fun n =>
  ⟨by simp, by simpa using n.toNat_lt⟩
instance : StableKey UInt16 := .ofWord "nat16" 2 (·.toUInt64) (·.toUInt16) (by decide) fun n =>
  ⟨by simp, by simpa using n.toNat_lt⟩
instance : StableKey UInt32 := .ofWord "nat32" 4 (·.toUInt64) (·.toUInt32) (by decide) fun n =>
  ⟨by simp, by simpa using n.toNat_lt⟩
instance : StableKey UInt64 := .ofWord "nat64" 8 id id (by decide) fun n =>
  ⟨rfl, by simpa using n.toNat_lt⟩

instance : OrderedKey UInt8 := .ofWord 1 (·.toUInt64) (by decide) (fun n => by simpa using n.toNat_lt)
  (fun _ => rfl) (fun _ => rfl) fun a b => by
    simp [compare, compareOfLessAndEq, UInt8.lt_iff_toNat_lt, ← UInt8.toNat_inj]
instance : OrderedKey UInt16 := .ofWord 2 (·.toUInt64) (by decide) (fun n => by simpa using n.toNat_lt)
  (fun _ => rfl) (fun _ => rfl) fun a b => by
    simp [compare, compareOfLessAndEq, UInt16.lt_iff_toNat_lt, ← UInt16.toNat_inj]
instance : OrderedKey UInt32 := .ofWord 4 (·.toUInt64) (by decide) (fun n => by simpa using n.toNat_lt)
  (fun _ => rfl) (fun _ => rfl) fun a b => by
    simp [compare, compareOfLessAndEq, UInt32.lt_iff_toNat_lt, ← UInt32.toNat_inj]
instance : OrderedKey UInt64 := .ofWord 8 id (by decide) (fun n => by simpa using n.toNat_lt)
  (fun _ => rfl) (fun _ => rfl) fun a b => by
    simp [compare, compareOfLessAndEq, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj]

/-! A signed number is written as the unsigned one that is half of the range larger. -/

theorem compare_signed {a b : Int} {m n : Nat} {half : Int} (ha : (m : Int) = a + half) (hb : (n : Int) = b + half) :
    compare a b = compare m n := by
  simp only [Int.compare_eq_ite_lt, Nat.compare_eq_ite_lt]
  split <;> split <;> (try split) <;> (try split) <;> first | rfl | omega

instance : StableKey Int8 := .ofWord "int8" 1 (fun i => (i.toUInt8 + 0x80).toUInt64) (fun n => (n.toUInt8 + 0x80).toInt8)
  (by decide) fun i => by
    refine ⟨?_, by simpa using (i.toUInt8 + 0x80).toNat_lt⟩
    rw [UInt8.toUInt8_toUInt64, UInt8.add_assoc]; exact congrArg UInt8.toInt8 (UInt8.add_zero _)

theorem toNat_int8 (i : Int8) : ((i.toUInt8 + 0x80).toUInt64.toNat : Int) = i.toInt + 0x80 := by
  have := i.toBitVec.toInt_eq_toNat_cond
  have := i.toUInt8.toNat_lt
  rw [Int8.toInt_toBitVec, Int8.toNat_toBitVec] at *
  rw [UInt8.toNat_toUInt64, UInt8.toNat_add]
  simp only [UInt8.reduceToNat]
  omega

instance : OrderedKey Int8 := .ofWord 1 (fun i => (i.toUInt8 + 0x80).toUInt64) (by decide)
  (fun i => by simpa using (i.toUInt8 + 0x80).toNat_lt) (fun _ => rfl) (fun _ => rfl) fun a b => by
    rw [← compare_signed (toNat_int8 a) (toNat_int8 b)]
    simp [compare, compareOfLessAndEq, Int8.lt_iff_toInt_lt, ← Int8.toInt_inj]

instance : StableKey Int16 := .ofWord "int16" 2 (fun i => (i.toUInt16 + 0x8000).toUInt64) (fun n => (n.toUInt16 + 0x8000).toInt16)
  (by decide) fun i => by
    refine ⟨?_, by simpa using (i.toUInt16 + 0x8000).toNat_lt⟩
    rw [UInt16.toUInt16_toUInt64, UInt16.add_assoc]; exact congrArg UInt16.toInt16 (UInt16.add_zero _)

theorem toNat_int16 (i : Int16) : ((i.toUInt16 + 0x8000).toUInt64.toNat : Int) = i.toInt + 0x8000 := by
  have := i.toBitVec.toInt_eq_toNat_cond
  have := i.toUInt16.toNat_lt
  rw [Int16.toInt_toBitVec, Int16.toNat_toBitVec] at *
  rw [UInt16.toNat_toUInt64, UInt16.toNat_add]
  simp only [UInt16.reduceToNat]
  omega

instance : OrderedKey Int16 := .ofWord 2 (fun i => (i.toUInt16 + 0x8000).toUInt64) (by decide)
  (fun i => by simpa using (i.toUInt16 + 0x8000).toNat_lt) (fun _ => rfl) (fun _ => rfl) fun a b => by
    rw [← compare_signed (toNat_int16 a) (toNat_int16 b)]
    simp [compare, compareOfLessAndEq, Int16.lt_iff_toInt_lt, ← Int16.toInt_inj]

instance : StableKey Int32 := .ofWord "int32" 4 (fun i => (i.toUInt32 + 0x80000000).toUInt64) (fun n => (n.toUInt32 + 0x80000000).toInt32)
  (by decide) fun i => by
    refine ⟨?_, by simpa using (i.toUInt32 + 0x80000000).toNat_lt⟩
    rw [UInt32.toUInt32_toUInt64, UInt32.add_assoc]; exact congrArg UInt32.toInt32 (UInt32.add_zero _)

theorem toNat_int32 (i : Int32) : ((i.toUInt32 + 0x80000000).toUInt64.toNat : Int) = i.toInt + 0x80000000 := by
  have := i.toBitVec.toInt_eq_toNat_cond
  have := i.toUInt32.toNat_lt
  rw [Int32.toInt_toBitVec, Int32.toNat_toBitVec] at *
  rw [UInt32.toNat_toUInt64, UInt32.toNat_add]
  simp only [UInt32.reduceToNat]
  omega

instance : OrderedKey Int32 := .ofWord 4 (fun i => (i.toUInt32 + 0x80000000).toUInt64) (by decide)
  (fun i => by simpa using (i.toUInt32 + 0x80000000).toNat_lt) (fun _ => rfl) (fun _ => rfl) fun a b => by
    rw [← compare_signed (toNat_int32 a) (toNat_int32 b)]
    simp [compare, compareOfLessAndEq, Int32.lt_iff_toInt_lt, ← Int32.toInt_inj]

instance : StableKey Int64 := .ofWord "int64" 8 (fun i => i.toUInt64 + 0x8000000000000000) (fun n => (n + 0x8000000000000000).toInt64)
  (by decide) fun i => by
    refine ⟨?_, by simpa using (i.toUInt64 + 0x8000000000000000).toNat_lt⟩
    rw [UInt64.add_assoc]; exact congrArg UInt64.toInt64 (UInt64.add_zero _)

theorem toNat_int64 (i : Int64) : ((i.toUInt64 + 0x8000000000000000).toNat : Int) = i.toInt + 0x8000000000000000 := by
  have := i.toBitVec.toInt_eq_toNat_cond
  have := i.toUInt64.toNat_lt
  rw [Int64.toInt_toBitVec, Int64.toNat_toBitVec] at *
  rw [UInt64.toNat_add]
  simp only [UInt64.reduceToNat]
  omega

instance : OrderedKey Int64 := .ofWord 8 (fun i => i.toUInt64 + 0x8000000000000000) (by decide)
  (fun i => by simpa using (i.toUInt64 + 0x8000000000000000).toNat_lt) (fun _ => rfl) (fun _ => rfl) fun a b => by
    rw [← compare_signed (toNat_int64 a) (toNat_int64 b)]
    simp [compare, compareOfLessAndEq, Int64.lt_iff_toInt_lt, ← Int64.toInt_inj]

/-! ## Numbers of any size -/

/-- How many bytes `n` has: none if it is 0. -/
def byteCount (n : Nat) : Nat := if n = 0 then 0 else n.log2 / 8 + 1

theorem lt_pow_byteCount (n : Nat) : n < 256 ^ byteCount n := by
  unfold byteCount
  split
  · next h => simp [h]
  · next h =>
    have : 2 ^ (n.log2 + 1) ≤ 2 ^ (8 * (n.log2 / 8 + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_mul] at this
    exact Nat.lt_of_lt_of_le (Nat.lt_log2_self) this

theorem pow_byteCount_le {n : Nat} (h : n ≠ 0) : 256 ^ (byteCount n - 1) ≤ n := by
  rw [byteCount, ite_eq_right h, Nat.add_sub_cancel, show 256 = 2 ^ 8 by rfl, ← Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.log2_self_le h)

theorem lt_of_byteCount_lt {n m : Nat} (h : byteCount n < byteCount m) : n < m := by
  have : m ≠ 0 := by rintro rfl; simp [byteCount] at h
  exact Nat.lt_of_lt_of_le (lt_pow_byteCount n)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (pow_byteCount_le this))

/-- How many bytes the number has, and those bytes. -/
def natBytes (n : Nat) : List UInt8 := count (byteCount n) ++ digits n (byteCount n)

theorem compare_natBytes (n m : Nat) (r s : List UInt8) :
    compare (natBytes n ++ r) (natBytes m ++ s) = (compare n m).then (compare r s) := by
  rw [natBytes, natBytes, List.append_assoc, List.append_assoc, compare_count]
  rcases Nat.lt_trichotomy (byteCount n) (byteCount m) with h | h | h
  · rw [Nat.compare_eq_lt.mpr h, Nat.compare_eq_lt.mpr (lt_of_byteCount_lt h)]; rfl
  · rw [Nat.compare_eq_eq.mpr h, ← h, compare_digits, Nat.mod_eq_of_lt (lt_pow_byteCount n),
      Nat.mod_eq_of_lt (h ▸ lt_pow_byteCount m)]; rfl
  · rw [Nat.compare_eq_gt.mpr h, Nat.compare_eq_gt.mpr (lt_of_byteCount_lt h)]; rfl

/-- The same for a number of 64 bits. -/
def wordCount (n : UInt64) : Nat := if n = 0 then 0 else n.log2.toNat / 8 + 1

theorem wordCount_eq (n : UInt64) : wordCount n = byteCount n.toNat := by
  simp only [wordCount, byteCount, show n.log2.toNat = n.toNat.log2 from rfl, ← UInt64.toNat_inj, UInt64.toNat_zero]

theorem wordCount_le (n : UInt64) : wordCount n ≤ 8 := by
  rw [wordCount_eq, byteCount]
  split
  · decide
  · next h =>
    have := (Nat.log2_lt h).mpr n.toNat_lt
    omega

/-- `n` is borrowed (`@&`), which costs a small number less. The compiler would not do it by itself, because `pushDigits` takes over the
number. -/
def pushNat (n : @& Nat) (bs : ByteArray) : ByteArray :=
  if n < 0x10000000000000000 then
    -- Without a large `Nat`.
    let n := n.toUInt64
    let count := wordCount n
    pushWord n count (bs.push count.toUInt8)
  else
    let count := byteCount n
    pushDigits n count (pushCount count bs)

theorem list_pushNat (n : Nat) (bs : ByteArray) : list (pushNat n bs) = list bs ++ natBytes n := by
  unfold pushNat
  split
  · next h =>
    have value : n.toUInt64.toNat = n := by rw [toNat_toUInt64]; exact Nat.mod_eq_of_lt h
    have small := wordCount_le n.toUInt64
    have size : count (byteCount n) = [(wordCount n.toUInt64).toUInt8] := by
      rw [← value, ← wordCount_eq, value, count, ite_eq_left (by omega)]
    rw [list_pushWord _ small, list_push, value, natBytes, size, wordCount_eq, value, List.append_assoc]
  · rw [list_pushDigits, list_pushCount, List.append_assoc, natBytes]

def readNat (bytes : ByteArray) (pos : Nat) : Step Nat :=
  readCount bytes pos .error fun count pos => readDigits bytes pos count

theorem readNat_natBytes {bytes : ByteArray} {before after : List UInt8} (n : Nat)
    (h : list bytes = before ++ natBytes n ++ after) :
    readNat bytes before.length = .ok n (before.length + (natBytes n).length) := by
  rw [natBytes] at h
  have value := readDigits_digits (before := before ++ count (byteCount n)) n (byteCount n) (by simpa using h)
  rw [List.length_append, Nat.mod_eq_of_lt (lt_pow_byteCount n)] at value
  rw [readNat, readCount_count (byteCount n) (after := digits n (byteCount n) ++ after) _ _ (by simpa using h), value]
  simp only [natBytes, List.length_append, length_digits, Nat.add_assoc]

instance : StableKey Nat :=
  .ofList pushNat readNat (.basic "nat") natBytes list_pushNat fun n _ _ _ h => readNat_natBytes n h

instance : OrderedKey Nat := .ofList natBytes (list_pushNat · _) (list_pushNat · _) compare_natBytes

/-! ## Bytes -/

theorem list_extract_size {bytes : ByteArray} {before bs : List UInt8} (h : list bytes = before ++ bs) :
    bytes.extract before.length bytes.size = bs.toByteArray := by
  rw [← list_extract (bytes := bytes) (before := before) (bs := bs) (after := []) (by simpa using h),
    ← length_list bytes, h, List.length_append]

instance : StableKey ByteArray :=
  .ofLists pushEscaped (fun data bs => bs ++ data) (readEscaped · ·) (fun bytes pos => some (bytes.extract pos bytes.size))
    (.basic "blob") (fun a => escape (list a)) list
    list_pushEscaped (fun a bs => by simp)
    (fun a {bs before after} h => by
      have : ByteArray.empty ++ (list a).toByteArray = a := ext (by simp)
      rw [readEscaped_escape (list a) .empty h, this])
    (fun a {bs before} h => by rw [list_extract_size h]; exact congrArg some (ext (by simp)))

instance : OrderedKey ByteArray :=
  .ofLists (fun a => escape (list a)) list (list_pushEscaped · _) (fun a => by show list (.empty ++ a) = _; simp)
    (fun a b r s => by rw [compare_escape, IC.compare_bytes]) (fun a b => (IC.compare_bytes a b).symm)

/-- Bytes, always `n` of them. They need no end, and nothing in them is written in another way. -/
instance : StableKey { bytes : ByteArray // bytes.size = n } :=
  .ofLists (fun data bs => bs ++ data.val) (fun data bs => bs ++ data.val)
    (fun bytes pos =>
      let data := bytes.extract pos (pos + n)
      if h : data.size = n then .ok ⟨data, h⟩ (pos + n) else .error)
    (fun bytes pos =>
      let data := bytes.extract pos bytes.size
      if h : data.size = n then some ⟨data, h⟩ else none)
    (.bytes n) (fun a => list a.val) (fun a => list a.val) (fun a bs => by simp) (fun a bs => by simp)
    (fun ⟨a, ha⟩ {bs before after} h => by
      have : bs.extract before.length (before.length + n) = a := by
        rw [← ha, ← length_list a, list_extract h]; exact ext (by simp)
      simp only [this, length_list, ha, dite_true])
    (fun ⟨a, ha⟩ {bs before} h => by
      have : bs.extract before.length bs.size = a := by rw [list_extract_size h]; exact ext (by simp)
      simp only [this, ha, dite_true])

/-- Lists of the same length are compared to their ends before what follows them. -/
theorem compare_same_length {a b r s : List UInt8} (h : a.length = b.length) :
    compare (a ++ r) (b ++ s) = (compare a b).then (compare r s) := by
  induction a generalizing b with
  | nil => rw [List.eq_nil_of_length_eq_zero h.symm]; rfl
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b => simp only [List.cons_append, List.compare_cons_cons, ih (by simpa using h), Ordering.then_assoc]

instance : OrderedKey { bytes : ByteArray // bytes.size = n } :=
  have same (a : { bytes : ByteArray // bytes.size = n }) : list (.empty ++ a.val) = list a.val := by simp
  .ofList (fun a => list a.val) same same fun a b r s => by
    rw [compare_same_length (by rw [length_list, length_list, a.2, b.2]), ← IC.compare_bytes]; rfl

/-! ## Characters and strings -/

theorem compare_char (a b : Char) : compare a b = compare a.toNat b.toNat := by
  simp only [compare, compareOfLessAndEq, Char.lt_def, UInt32.lt_iff_toNat_lt, ← Char.toNat_inj]
  rfl

theorem utf8_cases (c : Char) :
    (c.toNat < 128 ∧ String.utf8EncodeChar c = [UInt8.ofNat c.toNat]) ∨
    (128 ≤ c.toNat ∧ c.toNat < 2048 ∧ String.utf8EncodeChar c =
      [UInt8.ofNat (c.toNat / 64 % 32 + 192), UInt8.ofNat (c.toNat % 64 + 128)]) ∨
    (2048 ≤ c.toNat ∧ c.toNat < 65536 ∧ String.utf8EncodeChar c =
      [UInt8.ofNat (c.toNat / 4096 % 16 + 224), UInt8.ofNat (c.toNat / 64 % 64 + 128), UInt8.ofNat (c.toNat % 64 + 128)]) ∨
    (65536 ≤ c.toNat ∧ c.toNat < 0x110000 ∧ String.utf8EncodeChar c =
      [UInt8.ofNat (c.toNat / 262144 % 8 + 240), UInt8.ofNat (c.toNat / 4096 % 64 + 128),
        UInt8.ofNat (c.toNat / 64 % 64 + 128), UInt8.ofNat (c.toNat % 64 + 128)]) := by
  have valid : c.toNat < 0x110000 := by
    have : c.toNat.isValidChar := c.valid
    simp only [Nat.isValidChar] at this
    omega
  have e : String.utf8EncodeChar c =
    if c.toNat ≤ 127 then [UInt8.ofNat c.toNat]
    else if c.toNat ≤ 2047 then [UInt8.ofNat (c.toNat / 64 % 32 + 192), UInt8.ofNat (c.toNat % 64 + 128)]
    else if c.toNat ≤ 65535 then
      [UInt8.ofNat (c.toNat / 4096 % 16 + 224), UInt8.ofNat (c.toNat / 64 % 64 + 128), UInt8.ofNat (c.toNat % 64 + 128)]
    else [UInt8.ofNat (c.toNat / 262144 % 8 + 240), UInt8.ofNat (c.toNat / 4096 % 64 + 128),
        UInt8.ofNat (c.toNat / 64 % 64 + 128), UInt8.ofNat (c.toNat % 64 + 128)] := rfl
  rw [e]
  by_cases h1 : c.toNat ≤ 127
  · exact .inl ⟨by omega, by rw [ite_eq_left h1]⟩
  by_cases h2 : c.toNat ≤ 2047
  · exact .inr (.inl ⟨by omega, by omega, by rw [ite_eq_right h1, ite_eq_left h2]⟩)
  by_cases h3 : c.toNat ≤ 65535
  · exact .inr (.inr (.inl ⟨by omega, by omega, by rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]⟩))
  · exact .inr (.inr (.inr ⟨by omega, valid, by rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]⟩))

/-- UTF-8 keeps the order of the characters. -/
theorem compare_utf8 (a b : Char) (r s : List UInt8) :
    compare (String.utf8EncodeChar a ++ r) (String.utf8EncodeChar b ++ s) = (compare a b).then (compare r s) := by
  have lt {x y m n : Nat} {o o' : Ordering} (h : x < y) (h' : m < n) : (compare x y).then o = (compare m n).then o' := by
    rw [Nat.compare_eq_lt.mpr h, Nat.compare_eq_lt.mpr h']; rfl
  have gt {x y m n : Nat} {o o' : Ordering} (h : y < x) (h' : n < m) : (compare x y).then o = (compare m n).then o' := by
    rw [Nat.compare_eq_gt.mpr h, Nat.compare_eq_gt.mpr h']; rfl
  have step (x y : Nat) (o : Ordering) :
      (compare (x / 64) (y / 64)).then ((compare (x % 64) (y % 64)).then o) = (compare x y).then o := by
    rw [← Ordering.then_assoc, compare_then_compare (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
      show x / 64 * 64 + x % 64 = x by omega, show y / 64 * 64 + y % 64 = y by omega]
  have add (x y c : Nat) : compare (x + c) (y + c) = compare x y := by
    simp only [Nat.compare_eq_ite_lt]
    split <;> split <;> (try split) <;> (try split) <;> first | rfl | omega
  have next (z : Nat) : (z % 64 + 128) % 2 ^ 8 = z % 64 + 128 := by omega
  rw [compare_char]
  rcases utf8_cases a with ⟨ha, ea⟩ | ⟨ha, ha', ea⟩ | ⟨ha, ha', ea⟩ | ⟨ha, ha', ea⟩ <;>
    rcases utf8_cases b with ⟨hb, eb⟩ | ⟨hb, hb', eb⟩ | ⟨hb, hb', eb⟩ | ⟨hb, hb', eb⟩ <;>
    rw [ea, eb] <;>
    simp only [List.cons_append, List.nil_append, List.compare_cons_cons, compare_uint8, UInt8.toNat_ofNat'] <;>
    generalize a.toNat = x at * <;> generalize b.toNat = y at *
  all_goals try first | exact lt (by omega) (by omega) | exact gt (by omega) (by omega)
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · rw [show (x / 64 % 32 + 192) % 2 ^ 8 = x / 64 + 192 by omega, show (y / 64 % 32 + 192) % 2 ^ 8 = y / 64 + 192 by omega,
      next, next, add, add, step]
  · rw [show (x / 4096 % 16 + 224) % 2 ^ 8 = x / 64 / 64 + 224 by omega,
      show (y / 4096 % 16 + 224) % 2 ^ 8 = y / 64 / 64 + 224 by omega, next, next, next, next, add, add, add, step, step]
  · rw [show (x / 262144 % 8 + 240) % 2 ^ 8 = x / 64 / 64 / 64 + 240 by omega,
      show (y / 262144 % 8 + 240) % 2 ^ 8 = y / 64 / 64 / 64 + 240 by omega,
      show x / 4096 = x / 64 / 64 by omega, show y / 4096 = y / 64 / 64 by omega,
      next, next, next, next, next, next, add, add, add, add, step, step, step]

def pushList (l : List UInt8) (bs : ByteArray) : ByteArray := l.foldl ByteArray.push bs

theorem list_pushList (l : List UInt8) (bs : ByteArray) : list (pushList l bs) = list bs ++ l := by
  induction l generalizing bs with
  | nil => simp [pushList]
  | cons b l ih => show list (pushList l (bs.push b)) = _; rw [ih, list_push]; simp

instance : StableKey Char :=
  .ofList (fun c => pushList (String.utf8EncodeChar c))
    (fun bytes pos => match bytes.utf8DecodeChar? pos with
      | some c => .ok c (pos + c.utf8Size)
      | none => .error)
    (.basic "char") String.utf8EncodeChar
    (fun c => list_pushList _)
    (fun c {bs before after} h => by
      have : bs.extract before.length bs.size = (String.utf8EncodeChar c).toByteArray ++ after.toByteArray := by
        rw [list_extract_size (bs := String.utf8EncodeChar c ++ after) (by simpa using h)]; exact ext (by simp)
      rw [ByteArray.utf8DecodeChar?_eq_utf8DecodeChar?_extract, this, ByteArray.utf8DecodeChar?_utf8EncodeChar_append]
      simp)

instance : OrderedKey Char :=
  .ofList String.utf8EncodeChar (fun _ => list_pushList _ _) (fun _ => list_pushList _ _) compare_utf8

theorem compare_utf8Encode (l m : List Char) : compare (list l.utf8Encode) (list m.utf8Encode) = compare l m := by
  have cons (c : Char) (l : List Char) : list (c :: l).utf8Encode = String.utf8EncodeChar c ++ list l.utf8Encode := by
    simp [List.utf8Encode]
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => rfl
    | cons d m =>
      rw [cons]
      rcases utf8_cases d with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] <;> rfl
  | cons c l ih =>
    cases m with
    | nil =>
      rw [cons]
      rcases utf8_cases c with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] <;> rfl
    | cons d m => rw [cons, cons, compare_utf8, ih, List.compare_cons_cons]

theorem compare_string (a b : String) : compare a b = compare a.toList b.toList := by
  have lt (l m : List Char) : compare l m = .lt ↔ l < m := by
    induction l generalizing m with
    | nil => cases m <;> simp
    | cons c l ih =>
      cases m with
      | nil => simp
      | cons d m =>
        rw [List.compare_cons_cons, List.cons_lt_cons_iff, Ordering.then_eq_lt, ih, Std.LawfulEqCmp.compare_eq_iff_eq]
        rw [compare_char, Nat.compare_eq_lt, Char.lt_def, UInt32.lt_iff_toNat_lt]; rfl
  show compareOfLessAndEq a b = _
  unfold compareOfLessAndEq
  split
  · next h => exact ((lt _ _).mpr h).symm
  · next h =>
    split
    · next h' => rw [h']; exact Std.ReflOrd.compare_self.symm
    · next h' =>
      have h1 : compare a.toList b.toList ≠ .lt := fun e => h ((lt _ _).mp e)
      have h2 : compare a.toList b.toList ≠ .eq := fun e =>
        h' (String.toList_inj.mp (Std.LawfulEqOrd.eq_of_compare e))
      cases e : compare a.toList b.toList <;> simp_all

instance : StableKey String :=
  .ofRepr (.basic "text") String.toUTF8 String.fromUTF8? fun s => by
    have : s.toByteArray.IsValidUTF8 := s.isValidUTF8
    simp [String.fromUTF8?, this, String.fromUTF8]

instance : OrderedKey String := .via String.toUTF8 fun a b => by
  rw [compare_string, ← compare_utf8Encode, IC.compare_bytes, String.utf8Encode_toList, String.utf8Encode_toList]; rfl

/-! ## Principals -/

instance : StableKey Principal :=
  .ofRepr (.basic "principal") Principal.bytes Principal.ofBytes? fun p => by simp [Principal.ofBytes?, p.size_le]

instance : OrderedKey Principal := .via Principal.bytes fun _ _ => rfl

/-! ## Bool, Unit and Option -/

instance : StableKey Bool :=
  .ofList (fun b bs => bs.push (if b then 1 else 0))
    (fun bytes pos =>
      if h : pos < bytes.size then
        if bytes[pos] = 0 then .ok false (pos + 1) else if bytes[pos] = 1 then .ok true (pos + 1) else .error
      else .error)
    (.basic "bool") (fun b => [if b then 1 else 0]) (fun b bs => list_push _ _)
    (fun b {bs before after} h => by
      obtain ⟨size, byte⟩ := getElem_of_list (by simpa using h)
      cases b <;> simp [size, byte])

instance : OrderedKey Bool :=
  .ofList (fun b => [if b then 1 else 0]) (fun _ => list_push _ _) (fun _ => list_push _ _) fun a b r s => by
    cases a <;> cases b <;> simp [compare_uint8] <;> rfl

instance : StableKey Unit :=
  .ofList (fun _ bs => bs) (fun _ pos => .ok () pos) (.fields []) (fun _ => []) (fun _ _ => by simp) (fun _ => by simp)

variable [StableKey α] [StableKey β]

/-- 0, or 1 and the value. -/
instance : StableKey (Option α) := .ofLists
  (fun | none, bs => bs.push 0
       | some a, bs => push a (bs.push 1))
  (fun | none, bs => bs.push 0
       | some a, bs => pushLast a (bs.push 1))
  (fun bytes pos =>
    if h : pos < bytes.size then
      if bytes[pos] = 0 then .ok none (pos + 1)
      else if bytes[pos] = 1 then match read bytes (pos + 1) with
        | .ok a pos => .ok (some a) pos
        | .error => .error
      else .error
    else .error)
  (fun bytes pos =>
    if h : pos < bytes.size then
      if bytes[pos] = 0 then if pos + 1 = bytes.size then some none else none
      else if bytes[pos] = 1 then match readLast bytes (pos + 1) with
        | some a => some (some a)
        | none => none
      else none
    else none)
  (.option (format α))
  (fun | none => [0]
       | some a => 1 :: bytes a)
  (fun | none => [0]
       | some a => 1 :: last a)
  (fun | none, _ => list_push _ _
       | some a, bs => by simp [list_push_key, list_push])
  (fun | none, _ => list_push _ _
       | some a, bs => by simp [list_pushLast_key, list_push])
  (by
    intro o bs before after h
    cases o with
    | none =>
      obtain ⟨size, byte⟩ := getElem_of_list (by simpa using h)
      simp [size, byte]
    | some a =>
      obtain ⟨size, byte⟩ := getElem_of_list (after := bytes a ++ after) (by simpa using h)
      have := read_bytes a (before := before ++ [1]) (after := after) (by simpa using h)
      simp only [List.length_append, List.length_singleton] at this
      simp [size, byte, this]; omega)
  (by
    intro o bs before h
    cases o with
    | none =>
      obtain ⟨size, byte⟩ := getElem_of_list h
      have : before.length + 1 = bs.size := by rw [← length_list, h]; simp
      simp [size, byte, this]
    | some a =>
      obtain ⟨size, byte⟩ := getElem_of_list h
      have := read_last a (before := before ++ [1]) (by simpa using h)
      simp only [List.length_append, List.length_singleton] at this
      simp [size, byte, this])

instance [Ord α] [OrderedKey α] : OrderedKey (Option α) := .ofLists
  (fun | none => [0]
       | some a => 1 :: bytes a)
  (fun | none => [0]
       | some a => 1 :: last a)
  (fun | none => rfl
       | some a => by show list (push a (.push .empty 1)) = _; simp [list_push_key, list_push])
  (fun | none => rfl
       | some a => by show list (pushLast a (.push .empty 1)) = _; simp [list_pushLast_key, list_push])
  (fun a b r s => by
    cases a <;> cases b <;> simp [compare_uint8, compare_bytes_key, Std.ReflOrd.compare_self] <;> rfl)
  (fun a b => by
    cases a <;> cases b <;> simp [compare_uint8, compare_last_key, Std.ReflOrd.compare_self] <;> rfl)

/-! ## Pairs, and so longer tuples -/

/-- One after the other. -/
instance : StableKey (α × β) := .ofLists
  (fun p bs => push p.2 (push p.1 bs))
  (fun p bs => pushLast p.2 (push p.1 bs))
  (fun bytes pos => match read bytes pos with
    | .ok a pos => match read bytes pos with
      | .ok b pos => .ok (a, b) pos
      | .error => .error
    | .error => .error)
  (fun bytes pos => match read bytes pos with
    | .ok a pos => match readLast bytes pos with
      | some b => some (a, b)
      | none => none
    | .error => none)
  (.fields [("", format α), ("", format β)])
  (fun p => bytes p.1 ++ bytes p.2)
  (fun p => bytes p.1 ++ last p.2)
  (fun p bs => by simp [list_push_key])
  (fun p bs => by simp [list_push_key, list_pushLast_key])
  (fun p {bs before after} h => by
    have first := read_bytes p.1 (before := before) (after := bytes p.2 ++ after) (by simpa using h)
    have second := read_bytes p.2 (before := before ++ bytes p.1) (after := after) (by simpa using h)
    simp only [List.length_append] at second
    simp [first, second, Nat.add_assoc])
  (fun p {bs before} h => by
    have first := read_bytes p.1 (before := before) (after := last p.2) (by simpa using h)
    have second := read_last p.2 (before := before ++ bytes p.1) (by simpa using h)
    simp only [List.length_append] at second
    simp [first, second])

theorem bytes_pair (p : α × β) : bytes p = bytes p.1 ++ bytes p.2 := by
  show list (push p.2 (push p.1 .empty)) = _; simp [list_push_key]

theorem last_pair (p : α × β) : last p = bytes p.1 ++ last p.2 := by
  show list (pushLast p.2 (push p.1 .empty)) = _; simp [list_push_key, list_pushLast_key]

/-- The order of pairs is `lexOrd`, which Lean has no instance of. -/
instance [Ord α] [OrderedKey α] [Ord β] [OrderedKey β] : letI := lexOrd (α := α) (β := β); OrderedKey (α × β) :=
  letI := lexOrd (α := α) (β := β)
  .ofLists (fun p => bytes p.1 ++ bytes p.2) (fun p => bytes p.1 ++ last p.2) bytes_pair last_pair
    (fun a b r s => by
      rw [List.append_assoc, List.append_assoc, compare_bytes_key, compare_bytes_key, ← Ordering.then_assoc]; rfl)
    (fun a b => by rw [compare_bytes_key, compare_last_key]; rfl)

/-! ## The other way round, and integers -/

/-- The bytes that make the order go the other way round, if none of these keys is the beginning of another. -/
def complement (bs : List UInt8) : List UInt8 := bs.map (~~~ ·)

theorem compare_complement {a b : List UInt8} {o : Ordering}
    (h : ∀ r s, compare (a ++ r) (b ++ s) = o.then (compare r s)) (r s : List UInt8) :
    compare (complement a ++ r) (complement b ++ s) = o.swap.then (compare r s) := by
  have self (x : List UInt8) : compare x x = .eq := Std.ReflOrd.compare_self
  have not (x y : UInt8) : compare (~~~x) (~~~y) = (compare x y).swap := by
    rw [compare_uint8, compare_uint8, Nat.compare_swap, UInt8.toNat_not, UInt8.toNat_not]
    have := x.toNat_lt; have := y.toNat_lt
    simp only [Nat.compare_eq_ite_lt, UInt8.size]
    split <;> split <;> (try split) <;> (try split) <;> first | rfl | omega
  induction a generalizing b with
  | nil =>
    cases b with
    | nil =>
      have : o = .eq := by simpa using (h [] []).symm
      subst this; rfl
    | cons y b =>
      -- The empty list is the beginning of every other.
      have h1 : o = .lt := by simpa using (h [] []).symm
      have h2 := h (y :: b) []
      simp [self, h1] at h2
  | cons x a ih =>
    cases b with
    | nil =>
      have h1 : o = .gt := by simpa using (h [] []).symm
      have h2 := h [] (x :: a)
      simp [self, h1] at h2
    | cons y b =>
      simp only [complement, List.map_cons, List.cons_append, List.compare_cons_cons, not] at h ⊢
      cases e : compare x y with
      | eq => simpa [e, complement] using ih (b := b) (by simpa [e] using h)
      | lt =>
        have : o = .lt := by simpa [e] using (h [] []).symm
        subst this; rfl
      | gt =>
        have : o = .gt := by simpa [e] using (h [] []).symm
        subst this; rfl

def pushComplement (data bs : ByteArray) : ByteArray := data.foldl (fun bs b => bs.push (~~~b)) bs

theorem list_pushComplement (data bs : ByteArray) : list (pushComplement data bs) = list bs ++ complement (list data) := by
  have (l : List UInt8) (bs : ByteArray) : list (l.foldl (fun bs b => bs.push (~~~b)) bs) = list bs ++ complement l := by
    induction l generalizing bs with
    | nil => simp [complement]
    | cons b l ih => rw [List.foldl_cons, ih, list_push]; simp [complement]
  have whole := foldl_of_list (bytes := data) (before := []) (bs := list data) (after := []) (by simp) (fun bs b => bs.push (~~~b)) bs
  rw [← this, ← whole, length_list]; simp [pushComplement]

end StableKey

/-- A key of `α` in the opposite order: the last one comes first. -/
structure Down (α : Type) where
  value : α
  deriving Repr, DecidableEq, Inhabited

namespace StableKey

instance [Ord α] : Ord (Down α) := ⟨fun a b => compare b.value a.value⟩
/-- In a message this is the value itself. -/
instance [CandidType α] : CandidType (Down α) := .via (·.value) (.ok ⟨·⟩)
instance [StableKey α] : StableKey (Down α) := .ofList
  (fun a => pushComplement (push a.value .empty))
  (fun bytes pos => match read (pushComplement (bytes.extract pos bytes.size) .empty) 0 with
    | .ok a size => .ok ⟨a⟩ (pos + size)
    | .error => .error)
  (.down (format α)) (fun a => complement (bytes a.value)) (fun a => list_pushComplement _)
  (fun a {bs before after} h => by
    have := read_bytes a.value (bs := pushComplement (bs.extract before.length bs.size) .empty) (before := []) (after := complement after)
      (by rw [list_pushComplement, list_extract_size (bs := complement (bytes a.value) ++ after) (by simpa using h)]
          simp [complement, Function.comp_def])
    rw [List.length_nil] at this
    simp [this, complement])

instance [Ord α] [StableKey α] [OrderedKey α] : OrderedKey (Down α) :=
  .ofList (fun a => complement (bytes a.value)) (fun a => list_pushComplement _ _) (fun a => list_pushComplement _ _)
    fun a b r s => by
      -- `compare b a` is the opposite of `compare a b`, since it is so for the bytes.
      have : Std.OrientedOrd α := ⟨fun {a b} => by rw [← compare_last_key a b, ← compare_last_key b a]; exact Std.OrientedOrd.eq_swap⟩
      rw [compare_complement (compare_bytes_key a.value b.value), ← Std.OrientedOrd.eq_swap]; rfl

/-- 1 and the number, or 0 and the number before its opposite, in the opposite order: `-1` has that of 0. -/
instance : StableKey Int := .ofList
  (fun | .ofNat n, bs => push n (bs.push 1)
       | .negSucc n, bs => push (Down.mk n) (bs.push 0))
  (fun bytes pos =>
    if h : pos < bytes.size then
      if bytes[pos] = 1 then match read bytes (pos + 1) with
        | .ok n pos => .ok (.ofNat n) pos
        | .error => .error
      else if bytes[pos] = 0 then match read bytes (pos + 1) with
        | .ok n pos => .ok (.negSucc (Down.value n)) pos
        | .error => .error
      else .error
    else .error)
  (.basic "int")
  (fun | .ofNat n => 1 :: bytes n
       | .negSucc n => 0 :: bytes (Down.mk n))
  (fun | .ofNat n, bs => by simp [list_push_key, list_push]
       | .negSucc n, bs => by simp [list_push_key, list_push])
  (by
    intro i bs before after h
    cases i with
    | ofNat n =>
      obtain ⟨size, byte⟩ := getElem_of_list (after := bytes n ++ after) (by simpa using h)
      have := read_bytes n (before := before ++ [1]) (after := after) (by simpa using h)
      simp only [List.length_append, List.length_singleton] at this
      simp [size, byte, this]; omega
    | negSucc n =>
      obtain ⟨size, byte⟩ := getElem_of_list (after := bytes (Down.mk n) ++ after) (by simpa using h)
      have := read_bytes (Down.mk n) (before := before ++ [0]) (after := after) (by simpa using h)
      simp only [List.length_append, List.length_singleton] at this
      simp [size, byte, this]; omega)

instance : OrderedKey Int := .ofList
  (fun | .ofNat n => 1 :: bytes n
       | .negSucc n => 0 :: bytes (Down.mk n))
  (fun | .ofNat n => by show list (push n (.push .empty 1)) = _; simp [list_push_key, list_push]
       | .negSucc n => by show list (push (Down.mk n) (.push .empty 0)) = _; simp [list_push_key, list_push])
  (fun | .ofNat n => by show list (push n (.push .empty 1)) = _; simp [list_push_key, list_push]
       | .negSucc n => by show list (push (Down.mk n) (.push .empty 0)) = _; simp [list_push_key, list_push])
  (fun a b r s => by
    have order (m n : Nat) (x y : Int) (h : (m < n ↔ x < y) ∧ (n < m ↔ y < x)) : compare m n = compare x y := by
      simp only [Int.compare_eq_ite_lt, Nat.compare_eq_ite_lt, h]
    cases a with
    | ofNat m => cases b with
      | ofNat n =>
        rw [← order m n (.ofNat m) (.ofNat n) (by simp only [Int.ofNat_eq_natCast]; omega)]
        simp only [List.cons_append, List.compare_cons_cons, compare_bytes_key]; rfl
      | negSucc n => rw [Int.compare_eq_gt.mpr (by simp only [Int.ofNat_eq_natCast]; omega)]; rfl
    | negSucc m => cases b with
      | ofNat n => rw [Int.compare_eq_lt.mpr (by simp only [Int.ofNat_eq_natCast]; omega)]; rfl
      | negSucc n =>
        rw [← order n m (.negSucc m) (.negSucc n) (by omega)]
        simp only [List.cons_append, List.compare_cons_cons, compare_bytes_key]; rfl)

/-! ## Numbers below a bound -/

instance : StableKey (Fin n) :=
  .via Fin.val (fun i => if h : i < n then some ⟨i, h⟩ else none) s!"less than {n}"

instance : OrderedKey (Fin n) := .via Fin.val fun _ _ => rfl

/-! ## Hashes -/

/-- Its eight words, which are its 32 bytes. -/
instance : StableKey Digest :=
  .ofRepr (.bytes 32) (fun ⟨a, b, c, d, e, f, g, h⟩ => (a, b, c, d, e, f, g, h))
    (fun (a, b, c, d, e, f, g, h) => some ⟨a, b, c, d, e, f, g, h⟩) fun _ => rfl

end StableKey
end IC

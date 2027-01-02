import IC.Principal

/-!
The building blocks of the bytes of a key: numbers and byte strings that end by themselves,
written so that comparing the bytes, one after the other, compares the numbers and strings.

Each of them has three laws: what the writer adds, as a list of bytes; that the reader gives
back what was written, whatever comes before and after it; and that the order of two of these
lists, whatever follows them, is that of the values and then that of what follows. The last
one makes every key that consists of several of them right at once.
-/

set_option linter.unusedSimpArgs false

namespace IC.StableKey

/-! ## Lists of bytes -/

/-- The bytes as a list, which is what the laws are about. -/
abbrev list (bs : ByteArray) : List UInt8 := bs.data.toList

theorem list_push (bs : ByteArray) (b : UInt8) : list (bs.push b) = list bs ++ [b] := by
  show (bs.data.push b).toList = _
  simp

theorem length_list (bs : ByteArray) : (list bs).length = bs.size := Array.length_toList

theorem ext {a b : ByteArray} (h : list a = list b) : a = b := ByteArray.ext (Array.toList_inj.mp h)

/-- The byte that comes after `before`. -/
theorem getElem_of_list {bytes : ByteArray} {before after : List UInt8} {b : UInt8}
    (h : list bytes = before ++ b :: after) : ∃ h : before.length < bytes.size, bytes[before.length] = b := by
  have size : before.length < bytes.size := by rw [← length_list, h]; simp
  refine ⟨size, ?_⟩
  show bytes.data[before.length]'size = b
  rw [← Array.getElem_toList]
  simp [h]

theorem size_of_list {bytes : ByteArray} {before bs after : List UInt8} (h : list bytes = before ++ bs ++ after) :
    before.length + bs.length ≤ bytes.size := by
  rw [← length_list, h]; simp

/-- To go through the bytes between `before` and `after` in the array is to go through their list. -/
theorem foldl_of_list {bytes : ByteArray} {before bs after : List UInt8} (h : list bytes = before ++ bs ++ after)
    (f : β → UInt8 → β) (init : β) : bytes.foldl f init before.length (before.length + bs.length) = bs.foldl f init := by
  have size := size_of_list h
  simp only [ByteArray.foldl, ByteArray.foldlM, size, dite_true, Nat.add_sub_cancel_left]
  generalize hs : before.length + bs.length = stop at size
  induction bs generalizing before init with
  | nil => unfold ByteArray.foldlM.loop; split <;> rfl
  | cons b bs ih =>
    obtain ⟨there, byte⟩ := getElem_of_list (by simpa using h)
    have := ih (before := before ++ [b]) (by simpa using h) (f init b) (by simp at hs ⊢; omega)
    rw [List.length_append, List.length_singleton] at this
    rw [List.length_cons, ByteArray.foldlM.loop, dite_eq_left (by simp at hs; omega)]
    simpa [byte] using this

/-- What reading comes to: a value, and where the next one starts. -/
inductive Step (α : Type) where
  | ok (value : α) (next : Nat)
  | error

/-! ## Digits: a number of a known size -/

/-- The lowest `count` bytes of `n`, the highest of them first. -/
def digits (n : Nat) : (count : Nat) → List UInt8
  | 0 => []
  | k + 1 => (n >>> (8 * k)).toUInt8 :: digits n k

theorem length_digits (n k : Nat) : (digits n k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [digits, ih]

theorem digits_add (n a b : Nat) : digits n (a + b) = digits (n >>> (8 * b)) a ++ digits n b := by
  induction a with
  | zero => simp [digits]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [digits, ih, List.cons_append, List.cons.injEq, and_true]
    rw [← Nat.shiftRight_add]; congr 2; omega

theorem digits_mod (n : Nat) {k j : Nat} (h : k ≤ j) : digits (n % 256 ^ j) k = digits n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [digits, ih (by omega), List.cons.injEq, and_true]
    apply UInt8.toNat_inj.mp
    have : 256 ^ j = 256 ^ k * (256 * 256 ^ (j - k - 1)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
    simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, Nat.pow_mul,
      show 2 ^ 8 = 256 by rfl, this, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

theorem compare_then_compare {a b c d m : Nat} (hc : c < m) (hd : d < m) :
    (compare a b).then (compare c d) = compare (a * m + c) (b * m + d) := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · have : (a + 1) * m ≤ b * m := Nat.mul_le_mul_right m h
    have : a * m + c < b * m + d := by rw [Nat.add_mul] at this; omega
    rw [Nat.compare_eq_lt.mpr h, Nat.compare_eq_lt.mpr this]; rfl
  · subst h
    rw [Nat.compare_eq_eq.mpr rfl]
    show compare c d = _
    simp only [Nat.compare_eq_ite_lt]
    split <;> split <;> (try split) <;> (try split) <;> first | rfl | omega
  · have : (b + 1) * m ≤ a * m := Nat.mul_le_mul_right m h
    have : b * m + d < a * m + c := by rw [Nat.add_mul] at this; omega
    rw [Nat.compare_eq_gt.mpr h, Nat.compare_eq_gt.mpr this]; rfl

theorem compare_uint8 (a b : UInt8) : compare a b = compare a.toNat b.toNat := by
  simp only [compare, compareOfLessAndEq, UInt8.lt_iff_toNat_lt, UInt8.toNat_inj]

theorem mod_pow_succ (n k : Nat) : n % 256 ^ (k + 1) = n / 256 ^ k % 256 * 256 ^ k + n % 256 ^ k := by
  rw [Nat.pow_succ, Nat.mod_mul, Nat.mul_comm, Nat.add_comm]

theorem toNat_digit (n k : Nat) : (n >>> (8 * k)).toUInt8.toNat = n / 256 ^ k % 256 := by
  simp [Nat.shiftRight_eq_div_pow, Nat.pow_mul]

theorem compare_digits (n m k : Nat) (r s : List UInt8) :
    compare (digits n k ++ r) (digits m k ++ s) =
      (compare (n % 256 ^ k) (m % 256 ^ k)).then (compare r s) := by
  induction k with
  | zero => simp [digits, Nat.mod_one]
  | succ k ih =>
    have pos : 0 < 256 ^ k := Nat.pow_pos (by decide)
    simp only [digits, List.cons_append, List.compare_cons_cons, ih, ← Ordering.then_assoc]
    rw [mod_pow_succ n, mod_pow_succ m, ← compare_then_compare (Nat.mod_lt _ pos) (Nat.mod_lt _ pos),
      compare_uint8, toNat_digit, toNat_digit]

/-- Adds the lowest `count` bytes of `n`, the highest of them first. -/
def pushWord (n : UInt64) : (count : Nat) → ByteArray → ByteArray
  | 0, bs => bs
  | k + 1, bs => pushWord n k (bs.push (n >>> (8 * k).toUInt64).toUInt8)

theorem list_pushWord (n : UInt64) {k : Nat} (h : k ≤ 8) (bs : ByteArray) :
    list (pushWord n k bs) = list bs ++ digits n.toNat k := by
  induction k generalizing bs with
  | zero => simp [pushWord, digits]
  | succ k ih =>
    rw [pushWord, ih (by omega), list_push, digits, List.append_assoc]
    congr 1
    show _ :: _ = _
    congr 1
    apply UInt8.toNat_inj.mp
    simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.toUInt64_eq,
      UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (a := 8 * k) (by omega), Nat.mod_eq_of_lt (a := 8 * k) (by omega)]

/-- The number that the `count` bytes at `pos` make. There are at most 8, and they have to be there. -/
def wordAt (bytes : ByteArray) (pos count : Nat) : UInt64 :=
  bytes.foldl (fun (n : UInt64) byte => n <<< 8 ||| byte.toUInt64) 0 pos (pos + count)

theorem foldl_digits (n : Nat) {k : Nat} (acc : UInt64) (small : acc.toNat * 256 ^ k + n % 256 ^ k < 2 ^ 64) :
    ((digits n k).foldl (fun (n : UInt64) byte => n <<< 8 ||| byte.toUInt64) acc).toNat = acc.toNat * 256 ^ k + n % 256 ^ k := by
  induction k generalizing acc with
  | zero => simp [digits, Nat.mod_one]
  | succ k ih =>
    have value : (acc <<< 8 ||| ((n >>> (8 * k)).toUInt8).toUInt64).toNat = acc.toNat * 256 + n / 256 ^ k % 256 := by
      have : acc.toNat * 256 ≤ acc.toNat * 256 ^ (k + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) 256)
      rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, toNat_digit]
      show acc.toNat <<< 8 % 2 ^ 64 ||| _ = _
      rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_eq,
        ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide)), Nat.shiftLeft_eq]
    have total : (acc.toNat * 256 + n / 256 ^ k % 256) * 256 ^ k + n % 256 ^ k =
        acc.toNat * 256 ^ (k + 1) + n % 256 ^ (k + 1) := by
      rw [mod_pow_succ, Nat.pow_succ', Nat.add_mul]; ac_rfl
    rw [digits, List.foldl_cons, ih _ (by rw [value, total]; exact small), value, total]

theorem wordAt_digits {bytes : ByteArray} {before after : List UInt8} (n : Nat) {k : Nat} (small : k ≤ 8)
    (h : list bytes = before ++ digits n k ++ after) : (wordAt bytes before.length k).toNat = n % 256 ^ k := by
  have fits : n % 256 ^ k < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) (Nat.pow_le_pow_right (by decide) small)
  have := foldl_of_list h (fun (n : UInt64) byte => n <<< 8 ||| byte.toUInt64) (0 : UInt64)
  rw [length_digits] at this
  rw [wordAt, this, foldl_digits n 0 (by simpa using fits)]; simp

/-! ## Numbers of any size

A long number is written and read in halves. Word after word would take quadratic time, because each step makes a new number. -/

theorem mod_pow_add (n a b : Nat) : n % 256 ^ (a + b) = n / 256 ^ b % 256 ^ a * 256 ^ b + n % 256 ^ b := by
  rw [Nat.pow_add, Nat.mul_comm, Nat.mod_mul, Nat.mul_comm, Nat.add_comm]

theorem toNat_toUInt64 (n : Nat) : n.toUInt64.toNat = n % 256 ^ 8 := by simp

/-- Adds the lowest `count` bytes of `n`, the highest of them first. -/
def pushDigits (n count : Nat) (bs : ByteArray) : ByteArray :=
  if count ≤ 8 then pushWord n.toUInt64 count bs
  else
    -- Whole words, so that only the first one can be shorter.
    let low := 8 * ((count + 7) / 16)
    let high := n >>> (8 * low)
    -- Only the bytes of the lower half are written, so what is above it could stay. But without that all further steps with a long
    -- number are faster. `%` would take it away, too, but in a canister this takes quadratic time.
    pushDigits (if low ≤ 64 then n else n - high <<< (8 * low)) low (pushDigits high (count - low) bs)
termination_by count

theorem list_pushDigits (n k : Nat) (bs : ByteArray) : list (pushDigits n k bs) = list bs ++ digits n k := by
  fun_induction pushDigits n k bs with
  | case1 n k bs h => rw [list_pushWord _ h, toNat_toUInt64, digits_mod _ h]
  | case2 n k bs h low high ih _ ih' =>
    have : digits (if low ≤ 64 then n else n - high <<< (8 * low)) low = digits n low := by
      split
      · rfl
      · rw [show high = n / 2 ^ (8 * low) from Nat.shiftRight_eq_div_pow n _, Nat.shiftLeft_eq, ← Nat.mod_eq_sub_div_mul, Nat.pow_mul]
        exact digits_mod n (Nat.le_refl low)
    simp only [dite_eq_ite] at ih'
    rw [ih', ih, this, List.append_assoc, ← digits_add, show k - low + low = k by omega]

/-- The number that the `count` bytes at `pos` make. They have to be there. -/
def numberAt (bytes : ByteArray) (pos count : Nat) : Nat :=
  if count ≤ 8 then (wordAt bytes pos count).toNat
  else
    let low := 8 * ((count + 7) / 16)
    numberAt bytes pos (count - low) <<< (8 * low) ||| numberAt bytes (pos + (count - low)) low
termination_by count

theorem numberAt_digits {bytes : ByteArray} {before after : List UInt8} (n k : Nat)
    (h : list bytes = before ++ digits n k ++ after) : numberAt bytes before.length k = n % 256 ^ k := by
  induction k using Nat.strongRecOn generalizing n before after with
  | _ k ih =>
    rw [numberAt]
    split
    · next small => exact wordAt_digits n small h
    · let low := 8 * ((k + 7) / 16)
      have size : k - low + low = k := by omega
      have pow : 2 ^ (8 * low) = 256 ^ low := Nat.pow_mul 2 8 low
      rw [← size, digits_add] at h
      have high := ih (k - low) (by omega) (n >>> (8 * low)) (after := digits n low ++ after) (by simpa using h)
      have rest := ih low (by omega) n (before := before ++ digits (n >>> (8 * low)) (k - low)) (by simpa using h)
      rw [List.length_append, length_digits] at rest
      show numberAt bytes before.length (k - low) <<< (8 * low) ||| numberAt bytes (before.length + (k - low)) low = _
      rw [high, rest, ← Nat.shiftLeft_add_eq_or_of_lt (by rw [pow]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))),
        Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, pow, ← mod_pow_add, size]

/-- Reads a number of `count` bytes. -/
def readDigits (bytes : ByteArray) (pos count : Nat) : Step Nat :=
  if pos + count ≤ bytes.size then .ok (numberAt bytes pos count) (pos + count) else .error

theorem readDigits_digits {bytes : ByteArray} {before after : List UInt8} (n k : Nat)
    (h : list bytes = before ++ digits n k ++ after) :
    readDigits bytes before.length k = .ok (n % 256 ^ k) (before.length + k) := by
  have size := size_of_list h
  rw [length_digits] at size
  rw [readDigits, ite_eq_left size, numberAt_digits n k h]

/-! ## Counts -/

/-- A number that is small most of the time: 255 for each 255 in it, then what is left, which is less. -/
def count (n : Nat) : List UInt8 := if n < 255 then [n.toUInt8] else 255 :: count (n - 255)
termination_by n

theorem compare_count (n m : Nat) (r s : List UInt8) :
    compare (count n ++ r) (count m ++ s) = (compare n m).then (compare r s) := by
  induction n using Nat.strongRecOn generalizing m with
  | _ n ih =>
    rw [count.eq_def n, count.eq_def m]
    split <;> split
    · next h h' =>
      simp only [List.cons_append, List.nil_append, List.compare_cons_cons, compare_uint8]
      simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show n < 2 ^ 8 by omega),
        Nat.mod_eq_of_lt (show m < 2 ^ 8 by omega)]
    · next h h' =>
      simp only [List.cons_append, List.nil_append, List.compare_cons_cons, compare_uint8]
      simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show n < 2 ^ 8 by omega)]
      rw [Nat.compare_eq_lt.mpr (show n < m by omega), Nat.compare_eq_lt.mpr (by exact h)]; rfl
    · next h h' =>
      simp only [List.cons_append, List.nil_append, List.compare_cons_cons, compare_uint8]
      simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show m < 2 ^ 8 by omega)]
      rw [Nat.compare_eq_gt.mpr (show m < n by omega), Nat.compare_eq_gt.mpr (by exact h')]; rfl
    · next h h' =>
      simp only [List.cons_append, List.compare_cons_cons, ih (n - 255) (by omega) (m - 255)]
      have : compare (n - 255) (m - 255) = compare n m := by
        simp only [Nat.compare_eq_ite_lt]
        split <;> split <;> (try split) <;> (try split) <;> first | rfl | omega
      rw [this, show compare (255 : UInt8) 255 = .eq by decide]; rfl

def pushCount (n : Nat) (bs : ByteArray) : ByteArray :=
  if n < 255 then bs.push n.toUInt8 else pushCount (n - 255) (bs.push 255)
termination_by n

theorem list_pushCount (n : Nat) (bs : ByteArray) : list (pushCount n bs) = list bs ++ count n := by
  fun_induction pushCount n bs with
  | case1 n bs h => rw [count.eq_def n, ite_eq_left h, list_push]
  | case2 n bs h ih => rw [ih, count.eq_def n, ite_eq_right h, list_push]; simp

/-- Reads a count, of which `n` was read before, and goes on with it and the position after it. -/
@[specialize] def readCount (bytes : ByteArray) (pos : Nat) (error : β) (go : Nat → Nat → β) (n : Nat := 0) : β :=
  if h : pos < bytes.size then
    if bytes[pos] = 255 then readCount bytes (pos + 1) error go (n + 255) else go (n + bytes[pos].toNat) (pos + 1)
  else error
termination_by bytes.size - pos

theorem readCount_count {bytes : ByteArray} {before after : List UInt8} (n : Nat) (error : β) (go : Nat → Nat → β)
    (h : list bytes = before ++ count n ++ after) :
    readCount bytes before.length error go = go n (before.length + (count n).length) := by
  have further {before : List UInt8} (n acc : Nat) (h : list bytes = before ++ count n ++ after) :
      readCount bytes before.length error go acc = go (acc + n) (before.length + (count n).length) := by
    induction n using Nat.strongRecOn generalizing before acc with
    | _ n ih =>
      rw [count] at h ⊢
      split at h
      · next small =>
        obtain ⟨size, byte⟩ := getElem_of_list (by simpa using h)
        have value : n.toUInt8.toNat = n := by simp; omega
        have : n.toUInt8 ≠ 255 := fun e => by rw [e] at value; simp at value; omega
        rw [readCount, dite_eq_left size, byte, ite_eq_right this, value, ite_eq_left small]; rfl
      · next large =>
        obtain ⟨size, byte⟩ := getElem_of_list (by simpa using h)
        have := ih (n - 255) (by omega) (before := before ++ [255]) (acc + 255) (by simpa using h)
        rw [List.length_append, List.length_singleton] at this
        rw [readCount, dite_eq_left size, byte, ite_eq_left rfl, ite_eq_right large, this,
          show acc + 255 + (n - 255) = acc + n by omega, List.length_cons, Nat.add_assoc, Nat.add_comm 1]
  rw [further n 0 h, Nat.zero_add]

/-! ## Byte strings that end by themselves -/

/-- A byte 0 is the end, so 0 is written as 1, 1 and 1 as 1, 2. -/
def escape : List UInt8 → List UInt8
  | [] => [0]
  | b :: bs => if b ≤ 1 then 1 :: (b + 1) :: escape bs else b :: escape bs

theorem escape_nil : escape [] = [0] := rfl

theorem escape_cons (b : UInt8) (bs : List UInt8) :
    b = 0 ∧ escape (b :: bs) = 1 :: 1 :: escape bs ∨ b = 1 ∧ escape (b :: bs) = 1 :: 2 :: escape bs ∨
      1 < b ∧ escape (b :: bs) = b :: escape bs := by
  by_cases h0 : b = 0
  · subst h0; exact .inl ⟨rfl, rfl⟩
  by_cases h1 : b = 1
  · subst h1; exact .inr (.inl ⟨rfl, rfl⟩)
  have : 1 < b := by
    simp only [UInt8.lt_iff_toNat_lt, ← UInt8.toNat_inj] at *
    simp at *; omega
  exact .inr (.inr ⟨this, by rw [escape, ite_eq_right (UInt8.not_le.mpr this)]⟩)

theorem compare_escape (a b r s : List UInt8) :
    compare (escape a ++ r) (escape b ++ s) = (compare a b).then (compare r s) := by
  have self (x : UInt8) : compare x x = .eq := by rw [compare_uint8]; exact Nat.compare_eq_eq.mpr rfl
  have lt {x y : UInt8} (h : x < y) : compare x y = .lt := by
    rw [compare_uint8]; exact Nat.compare_eq_lt.mpr (UInt8.lt_iff_toNat_lt.mp h)
  have gt {x y : UInt8} (h : y < x) : compare x y = .gt := by
    rw [compare_uint8]; exact Nat.compare_eq_gt.mpr (UInt8.lt_iff_toNat_lt.mp h)
  have pos {x : UInt8} (h : 1 < x) : 0 < x := by
    rw [UInt8.lt_iff_toNat_lt] at *; exact Nat.lt_trans (by decide) h
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [escape_nil, self]
    | cons y b => rcases escape_cons y b with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨hy, h⟩ <;> simp [escape_nil, h, lt, pos, *]
  | cons x a ih =>
    cases b with
    | nil => rcases escape_cons x a with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨hx, h⟩ <;> simp [escape_nil, h, gt, pos, *]
    | cons y b =>
      rcases escape_cons x a with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨hx, h⟩ <;>
        rcases escape_cons y b with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨hy, h'⟩ <;>
        simp [h, h', self, lt, gt, pos, Ordering.then_assoc, *]

/-- The first place from `i` on with a byte that is 0 or 1, or the end. -/
def findSmall (data : ByteArray) (i : Nat) : Nat :=
  if h : i < data.size then if data[i] ≤ 1 then i else findSmall data (i + 1) else i
termination_by data.size - i

theorem le_findSmall (data : ByteArray) (i : Nat) : i ≤ findSmall data i := by
  fun_induction findSmall data i <;> omega

def pushEscaped (data bs : ByteArray) : ByteArray :=
  -- Most texts and many principals have no such byte.
  if findSmall data 0 = data.size then (bs ++ data).push 0 else go 0 bs
where
  go (i : Nat) (bs : ByteArray) : ByteArray :=
    if h : i < data.size then
      let b := data[i]
      go (i + 1) (if b ≤ 1 then (bs.push 1).push (b + 1) else bs.push b)
    else bs.push 0
  termination_by data.size - i

theorem drop_list (bs : ByteArray) (i : Nat) (h : i < bs.size) : (list bs).drop i = bs[i] :: (list bs).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by rw [length_list]; exact h)]; rfl

theorem list_pushEscaped (data bs : ByteArray) : list (pushEscaped data bs) = list bs ++ escape (list data) := by
  have go (i : Nat) (bs : ByteArray) : list (pushEscaped.go data i bs) = list bs ++ escape ((list data).drop i) := by
    fun_induction pushEscaped.go data i bs with
    | case1 i bs h b ih =>
      simp only [dite_eq_ite] at ih
      rw [ih, drop_list data i h, escape]
      show _ = _ ++ if b ≤ 1 then _ else _
      split <;> simp [list_push] <;> rfl
    | case2 i bs h => rw [list_push, List.drop_eq_nil_of_le (by rw [length_list]; omega), escape]
  have plain (i : Nat) (h : findSmall data i = data.size) (le : i ≤ data.size) :
      escape ((list data).drop i) = (list data).drop i ++ [0] := by
    fun_induction findSmall data i with
    | case1 i h' small => omega
    | case2 i h' large ih => rw [drop_list data i h', escape, ite_eq_right large, ih h h']; rfl
    | case3 i h' => rw [List.drop_eq_nil_of_le (by rw [length_list]; omega)]; rfl
  unfold pushEscaped
  split
  · next h =>
    have := plain 0 h (Nat.zero_le _)
    rw [List.drop_zero] at this
    rw [list_push, this, ← List.append_assoc, show list (bs ++ data) = list bs ++ list data from ByteArray.toList_data_append]
  · exact go 0 bs

/-- Reads bytes after those in `data`. -/
def readEscaped (bytes : ByteArray) (pos : Nat) (data : ByteArray := .empty) : Step ByteArray :=
  -- What needs no change is copied at once.
  let stop := findSmall bytes pos
  let data := data ++ bytes.extract pos stop
  if h : stop < bytes.size then
    if bytes[stop] = 0 then .ok data (stop + 1)
    else if h : stop + 1 < bytes.size then
      let b := bytes[stop + 1]
      if b = 1 ∨ b = 2 then readEscaped bytes (stop + 2) (data.push (b - 1)) else .error
    else .error
  else .error
termination_by bytes.size - pos
decreasing_by have := le_findSmall bytes pos; omega

theorem list_extract {bytes : ByteArray} {before bs after : List UInt8} (h : list bytes = before ++ bs ++ after) :
    bytes.extract before.length (before.length + bs.length) = bs.toByteArray := by
  apply ext
  show ((bytes.extract before.length (before.length + bs.length)).data).toList = _
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, show bytes.data.toList = _ from h]
  simp

/-- Up to the first byte that is written in another way, a byte string is written as it is. -/
theorem findSmall_escape {bytes : ByteArray} {before after : List UInt8} (a : List UInt8)
    (h : list bytes = before ++ escape a ++ after) :
    ∃ p q, a = p ++ q ∧ escape a = p ++ escape q ∧ findSmall bytes before.length = before.length + p.length ∧
      (q = [] ∨ ∃ b q', q = b :: q' ∧ b ≤ 1) := by
  induction a generalizing before with
  | nil =>
    obtain ⟨size, byte⟩ := getElem_of_list (by simpa [escape] using h)
    refine ⟨[], [], rfl, rfl, ?_, .inl rfl⟩
    rw [findSmall, dite_eq_left size, byte]; rfl
  | cons b a ih =>
    by_cases small : b ≤ 1
    · refine ⟨[], b :: a, rfl, rfl, ?_, .inr ⟨b, a, rfl, small⟩⟩
      rw [escape, ite_eq_left small] at h
      obtain ⟨size, byte⟩ := getElem_of_list (after := (b + 1) :: (escape a ++ after)) (by simpa using h)
      rw [findSmall, dite_eq_left size, byte]; rfl
    · rw [escape, ite_eq_right small] at h
      obtain ⟨size, byte⟩ := getElem_of_list (after := escape a ++ after) (by simpa using h)
      obtain ⟨p, q, rfl, e, found, rest⟩ := ih (before := before ++ [b]) (by simpa using h)
      refine ⟨b :: p, q, rfl, by rw [escape, ite_eq_right small, e]; rfl, ?_, rest⟩
      rw [List.length_append, List.length_singleton] at found
      rw [findSmall, dite_eq_left size, byte, ite_eq_right small, found, List.length_cons]; omega

theorem readEscaped_escape {bytes : ByteArray} {before after : List UInt8} (a : List UInt8) (data : ByteArray)
    (h : list bytes = before ++ escape a ++ after) :
    readEscaped bytes before.length data = .ok (data ++ a.toByteArray) (before.length + (escape a).length) := by
  induction hn : a.length using Nat.strongRecOn generalizing before data a with
  | _ n ih =>
    obtain ⟨p, q, rfl, e, found, rest⟩ := findSmall_escape a h
    rw [e] at h ⊢
    have plain := list_extract (before := before) (bs := p) (after := escape q ++ after) (by simpa using h)
    rw [readEscaped]
    simp only [found, plain]
    -- The bytes after the one that is written as two.
    have next (b : UInt8) (q' : List UInt8) (hq : q = b :: q') (c : UInt8) (hc : c = 1 ∨ c = 2) (hb : c - 1 = b)
        (e : escape q = 1 :: c :: escape q') : (if h : before.length + p.length < bytes.size then
          if bytes[before.length + p.length] = 0 then Step.ok (data ++ p.toByteArray) (before.length + p.length + 1)
          else if h : before.length + p.length + 1 < bytes.size then
            if bytes[before.length + p.length + 1] = 1 ∨ bytes[before.length + p.length + 1] = 2 then
              readEscaped bytes (before.length + p.length + 2) ((data ++ p.toByteArray).push (bytes[before.length + p.length + 1] - 1))
            else .error
          else .error
        else .error) = .ok (data ++ (p ++ q).toByteArray) (before.length + (p ++ escape q).length) := by
      rw [e] at h ⊢
      obtain ⟨size, byte⟩ := getElem_of_list (before := before ++ p) (after := c :: (escape q' ++ after)) (by simpa using h)
      obtain ⟨size', byte'⟩ := getElem_of_list (before := before ++ p ++ [1]) (after := escape q' ++ after) (by simpa using h)
      have := ih q'.length (by rw [← hn, hq]; simp; omega) (before := before ++ p ++ [1, c]) q' ((data ++ p.toByteArray).push b)
        (by simpa using h) rfl
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, ← Nat.add_assoc] at this size size' byte byte'
      have joined : (data ++ p.toByteArray).push b ++ q'.toByteArray = data ++ (p ++ q).toByteArray := by
        apply ext; simp [list_push, hq]
      simp only [size, size', byte, byte', hc, hb, dite_true, ite_true, show ¬ (1 : UInt8) = 0 by decide, ite_false, this, joined]
      simp only [Step.ok.injEq, true_and, List.length_append, List.length_cons]; omega
    rcases rest with rfl | ⟨b, q', rfl, small⟩
    · obtain ⟨size, byte⟩ := getElem_of_list (before := before ++ p) (after := after) (by simpa [escape] using h)
      simp only [List.length_append] at size byte
      simp [size, byte, escape]; omega
    · rcases escape_cons b q' with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨large, _⟩
      · exact next 0 q' rfl 1 (.inl rfl) rfl e
      · exact next 1 q' rfl 2 (.inr rfl) rfl e
      · exact absurd small (UInt8.not_le.mpr large)

end IC.StableKey

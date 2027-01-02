/-
What reading gives after writing, and what the operations of the model do.
-/
import Proofs.Model

namespace IC.StableTree

/-! ## Arrays as lists -/

@[simp] theorem list_empty : ByteArray.list .empty = [] := rfl
@[simp] theorem list_emptyWithCapacity (n : Nat) : (ByteArray.emptyWithCapacity n).list = [] := rfl
@[simp] theorem list_append (a b : ByteArray) : (a ++ b).list = a.list ++ b.list := by simp [ByteArray.list]
@[simp] theorem list_push (a : ByteArray) (b : UInt8) : (a.push b).list = a.list ++ [b] := by simp [ByteArray.list]
@[simp] theorem list_extract (a : ByteArray) (i j : Nat) : (a.extract i j).list = (a.list.take j).drop i := by
  simp only [ByteArray.list, ByteArray.data_extract, Array.toList_extract, List.take_drop]
  by_cases h : i ≤ j
  · rw [Nat.add_sub_cancel' h]
  · rw [Nat.sub_eq_zero_of_le (by omega), List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by simp; omega)]
@[simp] theorem list_pushShort (a : ByteArray) (n : Nat) : (pushShort a n).list = a.list ++ shortBytes n := by simp [pushShort, shortBytes]
@[simp] theorem list_pushWord (a : ByteArray) (n : Nat) : (pushWord a n).list = a.list ++ wordBytes n := by simp [pushWord, wordBytes]
@[simp] theorem length_shortBytes (n : Nat) : (shortBytes n).length = 2 := rfl
@[simp] theorem length_wordBytes (n : Nat) : (wordBytes n).length = 8 := rfl

/-! ## Reading after writing -/

namespace View

variable {v v' : View} {o o' n i : Nat} {bs : Bytes}

@[simp] theorem length_extract : (v.extract o n).length = n := by simp [extract]
@[simp] theorem getElem_extract (h : i < (v.extract o n).length) : (v.extract o n)[i] = v (o + i) := by simp [extract]

theorem extract_congr (h : ∀ i, o ≤ i → i < o + n → v i = v' i) : v.extract o n = v'.extract o n := by
  simp only [extract]
  exact List.map_congr_left fun i hi => h _ (by omega) (by simp at hi; omega)

theorem patch_of_lt (h : i < o) : v.patch o bs i = v i := by simp [patch, Nat.not_le.2 h]
theorem patch_of_ge (h : o + bs.length ≤ i) : v.patch o bs i = v i := by
  simp only [patch]; split
  · rw [List.getElem?_eq_none (by omega)]; rfl
  · rfl
theorem patch_inside (h : o ≤ i) (h' : i - o < bs.length) : v.patch o bs i = bs[i - o] := by simp [patch, h, h']

/-- What lies apart from what is written stays. -/
theorem extract_patch_apart (h : o + n ≤ o' ∨ o' + bs.length ≤ o) : (v.patch o' bs).extract o n = v.extract o n :=
  extract_congr fun i _ _ => h.elim (fun _ => patch_of_lt (by omega)) fun _ => patch_of_ge (by omega)

/-- What is read inside of what was written. -/
theorem extract_patch_inside (h : o' ≤ o) (h' : o + n ≤ o' + bs.length) : (v.patch o' bs).extract o n = (bs.drop (o - o')).take n := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi _
    simp at hi
    rw [getElem_extract, patch_inside (by omega) (by omega)]
    simp [List.getElem_take, List.getElem_drop]
    congr 1; omega

@[simp] theorem extract_patch : (v.patch o bs).extract o bs.length = bs := by
  rw [extract_patch_inside (by omega) (by omega)]; simp

theorem extract_add : v.extract o (n + i) = v.extract o n ++ v.extract (o + n) i := by
  simp [extract, List.range_add, Nat.add_assoc]

theorem short_congr (h : ∀ i, o ≤ i → i < o + 2 → v i = v' i) : v.short o = v'.short o := by
  simp only [short, h o (by omega) (by omega), h (o + 1) (by omega) (by omega)]

theorem short_patch_apart (h : o + 2 ≤ o' ∨ o' + bs.length ≤ o) : (v.patch o' bs).short o = v.short o :=
  short_congr fun i _ _ => h.elim (fun _ => patch_of_lt (by omega)) fun _ => patch_of_ge (by omega)

theorem short_lt : v.short o < 65536 := by
  have := (v o).toNat_lt; have := (v (o + 1)).toNat_lt
  simp only [short]; omega

@[simp] theorem short_patch_shortBytes (h : n < 65536) : (v.patch o (shortBytes n)).short o = n := by
  simp only [short]
  rw [patch_inside (by omega) (by simp), patch_inside (by omega) (by simp)]
  simp [shortBytes]; omega

theorem word_congr (h : ∀ i, o ≤ i → i < o + 8 → v i = v' i) : v.word o = v'.word o := by
  simp only [word]
  rw [short_congr (v' := v') fun i _ _ => h i (by omega) (by omega), short_congr (v' := v') (o := o + 2) fun i _ _ => h i (by omega) (by omega),
    short_congr (v' := v') (o := o + 4) fun i _ _ => h i (by omega) (by omega), short_congr (v' := v') (o := o + 6) fun i _ _ => h i (by omega) (by omega)]

theorem word_patch_apart (h : o + 8 ≤ o' ∨ o' + bs.length ≤ o) : (v.patch o' bs).word o = v.word o :=
  word_congr fun i _ _ => h.elim (fun _ => patch_of_lt (by omega)) fun _ => patch_of_ge (by omega)

/-- Reading a value on its own is the same as reading it in its page. -/
theorem short_of_extract (h : i + 2 ≤ n) : (View.of (v.extract o n)).short i = v.short (o + i) := by
  simp only [short, of]
  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]
  simp [Nat.add_assoc]

theorem word_of_extract (h : i + 8 ≤ n) : (View.of (v.extract o n)).word i = v.word (o + i) := by
  simp only [word]
  rw [short_of_extract (by omega), short_of_extract (by omega), short_of_extract (by omega), short_of_extract (by omega)]
  simp only [Nat.add_assoc]

/-- The bytes that a number was written as. -/
theorem shortBytes_short : shortBytes (v.short o) = v.extract o 2 := by
  have := (v o).toNat_lt; have := (v (o + 1)).toNat_lt
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp at hi
    match i, hi with
    | 0, _ => simp [shortBytes, short]
    | 1, _ => simp [shortBytes, short]; apply UInt8.toNat_inj.1; simp; omega

theorem word_lt : v.word o < 2 ^ 64 := by
  have h (o : Nat) := v.short_lt (o := o)
  have := h o; have := h (o + 2); have := h (o + 4); have := h (o + 6)
  simp only [word]; omega

theorem patch_append {a b : Bytes} : v.patch o (a ++ b) = (v.patch o a).patch (o + a.length) b := by
  funext i
  simp only [patch]
  by_cases h : o ≤ i <;> by_cases h' : o + a.length ≤ i <;> simp [h, h', List.getElem?_append] <;> grind

@[simp] theorem word_patch_wordBytes (h : n < 2 ^ 64) : (v.patch o (wordBytes n)).word o = n := by
  have h (w : View) (o : Nat) (n : Nat) (o' : Nat) (b : Bytes) (h : o + 2 ≤ o') : ((w.patch o (shortBytes n)).patch o' b).short o = n % 65536 := by
    rw [short_patch_apart (.inl h)]
    have : shortBytes n = shortBytes (n % 65536) := by
      simp only [shortBytes, List.cons.injEq, and_true]
      constructor <;> apply UInt8.toNat_inj.1 <;> simp <;> omega
    rw [this, short_patch_shortBytes (by omega)]
  have h' (w : View) (o : Nat) (n : Nat) : (w.patch o (shortBytes n)).short o = n % 65536 := by
    have := h w o n (o + 2) [] (by omega)
    rwa [short_patch_apart (.inl (by omega))] at this
  simp only [wordBytes, patch_append, word, List.length_append, length_shortBytes]
  rw [show o + 6 = o + (2 + 2 + 2) by omega, h', short_patch_apart (o := o + 4) (.inl (by omega)), show o + 4 = o + (2 + 2) by omega, h',
    short_patch_apart (o := o + 2) (.inl (by omega)), h _ (o + 2) _ _ _ (by omega), short_patch_apart (o := o) (.inl (by omega)),
    short_patch_apart (o := o) (.inl (by omega)), h _ o _ _ _ (by omega)]
  omega

end View

/-! ## The operations of the model -/

/-- The handle is the one of the page with the number `n`, and there is this page. -/
structure At (s : Mem) (p : Page) (n : Nat) : Prop where
  toNat : p.toNat = n
  lt : n < s.size

namespace Mem

variable {s : Mem} {v : View} {n q : Nat}

@[simp] theorem set_size : (s.set n v).size = s.size := rfl
@[simp] theorem set_limit : (s.set n v).limit = s.limit := rfl
@[simp] theorem set_moves : (s.set n v).moves = s.moves := rfl
@[simp] theorem set_page : (s.set n v).page n = v := by simp [set]
theorem set_page_of_ne (h : q ≠ n) : (s.set n v).page q = s.page q := by simp [set, h]
@[simp] theorem set_set {v' : View} : (s.set n v).set n v' = s.set n v' := by
  simp only [set, Mem.mk.injEq, true_and, and_true]; funext q; split <;> rfl

end Mem

section
variable {S : Nat} {α : Type} {s : Mem} {p : Page} {n o k : Nat}

theorem At.set (h : At s p n) (q : Nat) (v : View) : At (s.set q v) p n := ⟨h.toNat, h.lt⟩

theorem within_eq (h : At s p n) (ho : o + k ≤ S) (x : Mem → Option (α × Mem)) : (within p o k x : Model S α) s = x s := by
  simp [within, h.toNat, h.lt, ho]

theorem locate_eq (h : n < s.size) : (Memory.locate n : Model S Page) s = some (n.toUInt64, s) := by simp [Memory.locate, h]

theorem short_eq (h : At s p n) (ho : o + 2 ≤ S) : (Memory.short p o : Model S Nat) s = some ((s.page n).short o, s) := by
  simp only [Memory.short, within_eq h ho, h.toNat]

theorem setShort_eq (h : At s p n) (ho : o + 2 ≤ S) (hk : k < 65536) :
    (Memory.setShort p o k : Model S Unit) s = some ((), s.set n ((s.page n).patch o (shortBytes k))) := by
  simp only [Memory.setShort, within_eq h ho, h.toNat, hk, ite_true]

theorem word_eq (h : At s p n) (ho : o + 8 ≤ S) : (Memory.word p o : Model S Nat) s = some ((s.page n).word o, s) := by
  simp only [Memory.word, within_eq h ho, h.toNat]

theorem setWord_eq (h : At s p n) (ho : o + 8 ≤ S) (hk : k < 2 ^ 64) :
    (Memory.setWord p o k : Model S Unit) s = some ((), s.set n ((s.page n).patch o (wordBytes k))) := by
  simp only [Memory.setWord, within_eq h ho, h.toNat, hk, ite_true]

theorem read_eq (h : At s p n) (ho : o + k ≤ S) : (Memory.read p o k : Model S ByteArray) s = some (((s.page n).extract o k).array, s) := by
  simp only [Memory.read, within_eq h ho, h.toNat]

theorem write_eq {data : ByteArray} {start : Nat} (h : At s p n) (ho : o + k ≤ S) (hd : start + k ≤ data.size) :
    (Memory.write p o data start k : Model S Unit) s = some ((), s.set n ((s.page n).patch o ((data.list.drop start).take k))) := by
  simp only [Memory.write, within_eq h ho, h.toNat, hd, ite_true]

/-- All of an array is written. -/
theorem write_all_eq {data : ByteArray} (h : At s p n) (ho : o + data.size ≤ S) :
    (Memory.write p o data 0 data.size : Model S Unit) s = some ((), s.set n ((s.page n).patch o data.list)) := by
  rw [write_eq h ho (by omega)]; simp [List.take_of_length_le]

theorem move_eq {o' : Nat} (h : At s p n) (ho : o + k ≤ S) (ho' : o' + k ≤ S) :
    (Memory.move p o o' k : Model S Unit) s = some ((), s.set n ((s.page n).patch o' ((s.page n).extract o k))) := by
  simp only [Memory.move, h.toNat]
  exact (within_eq h ho _).trans (within_eq h ho' _)

theorem compareKey_eq {key : ByteArray} {c : Nat} (h : At s p n) (ho : o + 2 ≤ S) (hc : (s.page n).short o = c) (hs : c + 4 + (s.page n).short c ≤ S) :
    (Memory.compareKey p o key : Model S Ordering) s = some (compare ((s.page n).extract (c + 4) ((s.page n).short c)) key.list, s) := by
  subst hc
  simp only [Memory.compareKey, within_eq h ho, h.toNat]
  rw [within_eq h (by omega), within_eq h hs]

theorem size_eq : (Memory.size : Model S Nat) s = some (s.size, s) := rfl

end

end IC.StableTree

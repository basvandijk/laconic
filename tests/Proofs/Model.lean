/-
A model of the memory that search trees are in (IC/StableTree/Memory.lean), for the proofs.

It has pages of `S` bytes. An access outside of a page, or of the pages that there are, gives nothing at all, and so does a
number that does not fit into its bytes. So whoever proves that an operation has a result has proved that it does nothing
of the kind.
-/
import IC.StableTree.Range

namespace IC.StableTree

/-! ## Bytes and their order -/

/-- A key or a value, in statements. -/
abbrev Bytes := List UInt8

/-- The bytes of an array. -/
def _root_.ByteArray.list (b : ByteArray) : Bytes := b.data.toList

/-- An array with these bytes. -/
def Bytes.array (b : Bytes) : ByteArray := ⟨b.toArray⟩

@[simp] theorem list_array (b : Bytes) : b.array.list = b := by simp [Bytes.array, ByteArray.list]
@[simp] theorem array_list (b : ByteArray) : b.list.array = b := by simp [Bytes.array, ByteArray.list]
@[simp] theorem length_list (b : ByteArray) : b.list.length = b.size := by simp [ByteArray.list]
theorem list_inj {a b : ByteArray} : a.list = b.list ↔ a = b := ⟨fun h => by rw [← array_list a, h, array_list], fun h => h ▸ rfl⟩

theorem compare_bytes_lt {a b : Bytes} : compare a b = .lt ↔ a < b := by
  rw [List.compare_eq_compareLex]
  induction a generalizing b with
  | nil => cases b <;> simp [List.compareLex]
  | cons x a ih =>
    cases b with
    | nil => simp [List.compareLex]
    | cons y b =>
      rw [List.compareLex_cons_cons, List.cons_lt_cons_iff, ← ih, Ordering.then_eq_lt, Std.compare_eq_lt, Std.compare_eq_iff_eq]

instance : Std.LawfulOrderOrd Bytes where
  isLE_compare a b := by
    have h := @compare_bytes_lt b a
    rw [Std.OrientedOrd.eq_swap (a := a) (b := b)]
    rw [← List.not_lt, ← h]
    cases compare b a <;> simp
  isGE_compare a b := by
    have h := @compare_bytes_lt a b
    rw [← List.not_lt, ← h]
    cases compare a b <;> simp

/-- The order of arrays of bytes is the one of their lists. -/
theorem compare_list (a b : ByteArray) : compare a b = compare a.list b.list := compare_bytes a b

/-! ## The bytes of a page -/

/-- The byte at each offset of a page. -/
abbrev View := Nat → UInt8

namespace View

/-- `n` bytes from the offset `o` on. -/
def extract (v : View) (o n : Nat) : Bytes := (List.range n).map fun i => v (o + i)

/-- The page after these bytes have been written to the offset `o`. -/
def patch (v : View) (o : Nat) (bs : Bytes) : View := fun i => if o ≤ i then bs[i - o]?.getD (v i) else v i

/-- The number in the two bytes at `o`. -/
def short (v : View) (o : Nat) : Nat := (v o).toNat + 256 * (v (o + 1)).toNat

/-- The number in the eight bytes at `o`. -/
def word (v : View) (o : Nat) : Nat := v.short o + 65536 * (v.short (o + 2) + 65536 * (v.short (o + 4) + 65536 * v.short (o + 6)))

/-- Bytes at the start of a page that has zeros else. So a value can be read like a page. -/
def of (bs : Bytes) : View := fun i => bs[i]?.getD 0

end View

/-- The two bytes of a number. -/
def shortBytes (n : Nat) : Bytes := [n.toUInt8, (n / 256).toUInt8]

/-- The eight bytes of a number. -/
def wordBytes (n : Nat) : Bytes :=
  shortBytes n ++ shortBytes (n / 65536) ++ shortBytes (n / 65536 / 65536) ++ shortBytes (n / 65536 / 65536 / 65536)

/-! ## The model -/

structure Mem where
  /-- How many pages there are. -/
  size : Nat
  /-- There cannot be more of them than this. -/
  limit : Nat
  limit_le : limit ≤ 2 ^ 32
  /-- The bytes of each page. A new page has whatever this says of it. -/
  page : Nat → View
  moves : Nat → Nat

/-- The memory with another content of one page. -/
def Mem.set (s : Mem) (n : Nat) (v : View) : Mem := { s with page := fun q => if q = n then v else s.page q }

/-- What runs in memory with pages of `S` bytes. -/
def Model (_S : Nat) (α : Type) := StateT Mem Option α

variable {S : Nat} {α β : Type}

instance : Monad (Model S) := inferInstanceAs (Monad (StateT Mem Option))

/-- Runs something if there is this page, and `n` bytes at the offset `o` are in it. -/
def within (p : Page) (o n : Nat) (x : Mem → Option (α × Mem)) : Model S α := fun s => if p.toNat < s.size ∧ o + n ≤ S then x s else none

instance : Memory (Model S) where
  pageSize := S
  size := fun s => some (s.size, s)
  grow n := fun s => if s.size + n ≤ s.limit then some (true, { s with size := s.size + n }) else some (false, s)
  locate n := fun s => if n < s.size then some (n.toUInt64, s) else none
  short p o := within p o 2 fun s => some ((s.page p.toNat).short o, s)
  setShort p o n := within p o 2 fun s => if n < 65536 then some ((), s.set p.toNat ((s.page p.toNat).patch o (shortBytes n))) else none
  word p o := within p o 8 fun s => some ((s.page p.toNat).word o, s)
  setWord p o n := within p o 8 fun s => if n < 2 ^ 64 then some ((), s.set p.toNat ((s.page p.toNat).patch o (wordBytes n))) else none
  read p o n := within p o n fun s => some (((s.page p.toNat).extract o n).array, s)
  write p o data start n := within p o n fun s =>
    if start + n ≤ data.size then some ((), s.set p.toNat ((s.page p.toNat).patch o ((data.list.drop start).take n))) else none
  move p source target n := within p source n (within (S := S) p target n fun s =>
    some ((), s.set p.toNat ((s.page p.toNat).patch target ((s.page p.toNat).extract source n))))
  compareKey p slot key := within p slot 2 fun s =>
    let cell := (s.page p.toNat).short slot
    within (S := S) p cell 4 (fun s =>
      let size := (s.page p.toNat).short cell
      within (S := S) p (cell + 4) size (fun s => some (compare ((s.page p.toNat).extract (cell + 4) size) key.list, s)) s) s
  moves root := fun s => some (s.moves root, s)
  -- The canister has 64 numbers for all trees.
  moved root := fun s => some ((), { s with moves := fun r => if r % 64 = root % 64 then s.moves r + 1 else s.moves r })

/-! ## What holds after something has run -/

/-- It has a result, and `Q` holds of that and of the memory then. -/
def Post (x : Model S α) (s : Mem) (Q : α → Mem → Prop) : Prop := ∃ a s', x s = some (a, s') ∧ Q a s'

namespace Post

variable {x : Model S α} {f : α → Model S β} {s s' : Mem} {a : α}

theorem pure {Q : α → Mem → Prop} (h : Q a s) : Post (Pure.pure a : Model S α) s Q := ⟨a, s, rfl, h⟩

theorem bind {Q : β → Mem → Prop} (h : Post x s fun a s' => Post (f a) s' Q) : Post (x >>= f) s Q := by
  have ⟨a, s', e, b, s'', e', q⟩ := h
  refine ⟨b, s'', ?_, q⟩
  show (x s).bind (fun r => f r.1 r.2) = _
  rw [e]; exact e'

/-- The first part of a program has this result. -/
theorem step {Q : β → Mem → Prop} (h : x s = some (a, s')) (h' : Post (f a) s' Q) : Post (x >>= f) s Q := bind ⟨a, s', h, h'⟩

theorem mono {Q Q' : α → Mem → Prop} (h : Post x s Q) (h' : ∀ a s', Q a s' → Q' a s') : Post x s Q' :=
  have ⟨a, s', e, q⟩ := h; ⟨a, s', e, h' a s' q⟩

/-- The first part of a program is known by what holds after it. -/
theorem seq {Q : α → Mem → Prop} {Q' : β → Mem → Prop} (h : Post x s Q) (h' : ∀ a s', Q a s' → Post (f a) s' Q') : Post (x >>= f) s Q' :=
  bind (h.mono h')

/-- The first part of a program is only done in some cases. In the others, its result is `a`. -/
theorem optional {q : Prop} [Decidable q] {R : Mem → Prop} {Q : β → Mem → Prop} (h : q → Post x s fun _ s' => R s') (h' : ¬q → R s)
    (next : ∀ a s', R s' → Post (f a) s' Q) : Post (if q then x >>= f else f a) s Q := by
  split
  · exact (h ‹_›).seq next
  · exact next a s (h' ‹_›)

theorem of_eq {Q : α → Mem → Prop} (h : x s = some (a, s')) (q : Q a s') : Post x s Q := ⟨a, s', h, q⟩

end Post

end IC.StableTree

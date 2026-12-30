import IC.StableKey.Bytes
import IC.StableKey.Format

/-!
`StableKey`: the types of keys of a map in stable memory.

The map only sees bytes. It finds a key by comparing them one after the other, where a
beginning comes before what it is the beginning of, so the bytes also decide in which order
one goes through the map. They are chosen so that this is the order of the keys themselves:

| Keys                        | Bytes                                          | If others follow             |
|-----------------------------|------------------------------------------------|------------------------------|
| `UInt8` … `UInt64`          | 1 … 8, the highest first                       | the same                     |
| `Int8` … `Int64`            | as `UInt8` …, after adding half of the range   | the same                     |
| `Nat`, `Fin n`              | how many bytes it has, then those bytes        | the same                     |
| `Int`                       | 1 and `n`, or 0 and the complement of `-n - 1` | the same                     |
| `Bool`                      | 0 or 1                                         | the same                     |
| `Char`                      | its UTF-8                                      | the same                     |
| `ByteArray`                 | itself                                         | 0 as 1 1, 1 as 1 2, then 0   |
| `String`, `Principal`       | its UTF-8, its bytes                           | as a `ByteArray`             |
| `{ b : ByteArray // b.size = n }`, `Digest` | itself                         | the same                     |
| `Unit`                      | none                                           | the same                     |
| `Option α`                  | 0, or 1 and the value                          | the same                     |
| `Down α`                    | the complement of each byte of the value       | the same                     |
| `α × β × γ`                 | each component                                 | the same                     |
| a structure, `deriving StableKey` | each field                               | the same                     |
| an inductive type, `deriving StableKey` | the constructor's number, then its arguments | the same           |
-/

namespace IC

open StableKey (list Step)

/-- A type whose values can be the keys of a map in stable memory. `deriving StableKey` defines this for
structures and other inductive types, and `StableKey.via` represents a type by another one.

The laws say that a key can be read back, whatever other bytes are around it. So two keys never have the same
bytes, and those of `push` are never the beginning of those of another key. -/
class StableKey (α : Type) where
  /-- Adds the bytes of a key that others follow. They end by themselves. -/
  push : α → ByteArray → ByteArray
  /-- Adds the bytes of a key that nothing follows. -/
  pushLast : α → ByteArray → ByteArray
  /-- Reads what `push` has added at a position. The result has the position after it. -/
  read : (bytes : ByteArray) → (pos : Nat) → Step α
  /-- Reads what `pushLast` has added at a position, which is everything from there on. -/
  readLast : (bytes : ByteArray) → (pos : Nat) → Option α
  /-- What the bytes mean. It is saved with a map, so that a later version does not read them as something else. -/
  format : StableKey.Format
  push_eq : ∀ a bs, push a bs = bs ++ push a .empty
  pushLast_eq : ∀ a bs, pushLast a bs = bs ++ pushLast a .empty
  read_push : ∀ a before after,
    read (before ++ push a .empty ++ after) before.size = .ok a (before ++ push a .empty).size
  readLast_pushLast : ∀ a before, readLast (before ++ pushLast a .empty) before.size = some a

/-- The order of the bytes is that of the type's `Ord` instance. -/
class OrderedKey (α : Type) [Ord α] [StableKey α] : Prop where
  compare_push : ∀ (a b : α) (r s : ByteArray),
    compare (StableKey.push a .empty ++ r) (StableKey.push b .empty ++ s) = (compare a b).then (compare r s)
  compare_pushLast : ∀ a b : α,
    compare (StableKey.pushLast a .empty) (StableKey.pushLast b .empty) = compare a b

namespace StableKey

/-! ## Consequences of the laws -/

section
variable [StableKey α]

/-- The bytes of a key in a map. -/
def toBytes (a : α) : ByteArray := pushLast a (.emptyWithCapacity 64)

/-- The key that has these bytes. -/
def ofBytes? (bytes : ByteArray) : Option α := readLast bytes 0

theorem toBytes_eq (a : α) : toBytes a = pushLast a .empty := rfl

theorem ofBytes?_toBytes (a : α) : ofBytes? (toBytes a) = some a := by
  simpa [ofBytes?, toBytes_eq] using readLast_pushLast a .empty

/-- Different keys have different bytes. -/
theorem toBytes_inj {a b : α} : toBytes a = toBytes b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have := ofBytes?_toBytes a
  rw [h, ofBytes?_toBytes b] at this
  exact (Option.some.inj this).symm

end

/-- Keys come in the order of their bytes. -/
theorem compare_toBytes [Ord α] [StableKey α] [OrderedKey α] (a b : α) : compare (toBytes a) (toBytes b) = compare a b :=
  OrderedKey.compare_pushLast a b

/-! ## Instances from lists of bytes -/

theorem list_append (a b : ByteArray) : list (a ++ b) = list a ++ list b := ByteArray.toList_data_append

/-- An instance whose laws are about lists: `bytes a` is what `push` adds, and `last a` what `pushLast` does. -/
@[reducible, inline] def ofLists (push pushLast : α → ByteArray → ByteArray) (read : ByteArray → Nat → Step α)
    (readLast : ByteArray → Nat → Option α) (format : StableKey.Format) (bytes last : α → List UInt8)
    (list_push : ∀ a bs, list (push a bs) = list bs ++ bytes a)
    (list_pushLast : ∀ a bs, list (pushLast a bs) = list bs ++ last a)
    (read_bytes : ∀ a {bs before after}, list bs = before ++ bytes a ++ after →
      read bs before.length = .ok a (before.length + (bytes a).length))
    (read_last : ∀ a {bs before}, list bs = before ++ last a → readLast bs before.length = some a) : StableKey α where
  push := push
  pushLast := pushLast
  read := read
  readLast := readLast
  format := format
  push_eq a bs := ext (by simp [list_push])
  pushLast_eq a bs := ext (by simp [list_pushLast])
  read_push a before after := by
    have := read_bytes a (bs := before ++ push a .empty ++ after) (before := list before) (after := list after)
      (by simp [list_push])
    rw [length_list] at this
    rw [this, ← length_list, ← length_list, list_append, list_push]; simp
  readLast_pushLast a before := by
    rw [← length_list]
    exact read_last a (by simp [list_pushLast])

/-- An instance for keys whose bytes always end by themselves, also at the end. -/
@[reducible, inline] def ofList (push : α → ByteArray → ByteArray) (read : ByteArray → Nat → Step α)
    (format : StableKey.Format) (bytes : α → List UInt8)
    (list_push : ∀ a bs, list (push a bs) = list bs ++ bytes a)
    (read_bytes : ∀ a {bs before after}, list bs = before ++ bytes a ++ after →
      read bs before.length = .ok a (before.length + (bytes a).length)) : StableKey α :=
  ofLists push push read
    (fun bs pos => match read bs pos with
      | .ok a next => if next = bs.size then some a else none
      | .error => none)
    format bytes bytes list_push list_push read_bytes
    (fun a {bs before} h => by
      have size : bs.size = before.length + (bytes a).length := by rw [← length_list, h]; simp
      rw [read_bytes a (after := []) (by simpa using h)]; simp [size])

/-- The order of such an instance, from that of the lists. -/
theorem _root_.IC.OrderedKey.ofLists [Ord α] [StableKey α] (bytes last : α → List UInt8)
    (list_push : ∀ a : α, list (push a .empty) = bytes a) (list_pushLast : ∀ a : α, list (pushLast a .empty) = last a)
    (compare_bytes : ∀ a b r s, compare (bytes a ++ r) (bytes b ++ s) = (compare a b).then (compare r s))
    (compare_last : ∀ a b, compare (last a) (last b) = compare a b) : OrderedKey α where
  compare_push a b r s := by simp only [IC.compare_bytes, list_append, list_push, compare_bytes]
  compare_pushLast a b := by simp only [IC.compare_bytes, list_pushLast, compare_last]

theorem _root_.IC.OrderedKey.ofList [Ord α] [StableKey α] (bytes : α → List UInt8)
    (list_push : ∀ a : α, list (push a .empty) = bytes a) (list_pushLast : ∀ a : α, list (pushLast a .empty) = bytes a)
    (compare_bytes : ∀ a b r s, compare (bytes a ++ r) (bytes b ++ s) = (compare a b).then (compare r s)) :
    OrderedKey α :=
  .ofLists bytes bytes list_push list_pushLast compare_bytes fun a b => by
    have := compare_bytes a b [] []
    simpa using this

/-! ## The laws of an instance, about lists -/

section
variable [StableKey α]

/-- What `push` adds, as a list. -/
def bytes (a : α) : List UInt8 := list (push a .empty)

/-- What `pushLast` adds, as a list. -/
def last (a : α) : List UInt8 := list (pushLast a .empty)

theorem list_push_key (a : α) (bs : ByteArray) : list (push a bs) = list bs ++ bytes a := by
  rw [push_eq, list_append]; rfl

theorem list_pushLast_key (a : α) (bs : ByteArray) : list (pushLast a bs) = list bs ++ last a := by
  rw [pushLast_eq, list_append]; rfl

/-- The arguments of a constructor, behind its number. -/
theorem bytes_numbered [StableKey β] (i : Nat) (a : α) {b : β} (h : push b .empty = push a (pushCount i .empty)) : bytes b = count i ++ bytes a := by
  rw [bytes, h]; simp [list_push_key, list_pushCount]

theorem last_numbered [StableKey β] (i : Nat) (a : α) {b : β} (h : pushLast b .empty = pushLast a (pushCount i .empty)) : last b = count i ++ last a := by
  rw [last, h]; simp [list_pushLast_key, list_pushCount]

theorem read_bytes (a : α) {bs : ByteArray} {before after : List UInt8} (h : list bs = before ++ bytes a ++ after) :
    read bs before.length = .ok a (before.length + (bytes a).length) := by
  have : bs = before.toByteArray ++ push a .empty ++ after.toByteArray := ext (by rw [h]; simp [bytes])
  have := this ▸ read_push a before.toByteArray after.toByteArray
  simpa [bytes, length_list] using this

theorem read_last (a : α) {bs : ByteArray} {before : List UInt8} (h : list bs = before ++ last a) :
    readLast bs before.length = some a := by
  have : bs = before.toByteArray ++ pushLast a .empty := ext (by rw [h]; simp [last])
  have := this ▸ readLast_pushLast a before.toByteArray
  simpa using this

end

theorem compare_bytes_key [Ord α] [StableKey α] [OrderedKey α] (a b : α) (r s : List UInt8) :
    compare (bytes a ++ r) (bytes b ++ s) = (compare a b).then (compare r s) := by
  have := OrderedKey.compare_push a b r.toByteArray s.toByteArray
  simpa [IC.compare_bytes, bytes, list_append] using this

theorem compare_last_key [Ord α] [StableKey α] [OrderedKey α] (a b : α) : compare (last a) (last b) = compare a b := by
  rw [← OrderedKey.compare_pushLast a b, IC.compare_bytes]; rfl

/-! ## A type represented by another -/

/-- Represents `α` by `β`, whose bytes it gets, and says what they mean. -/
@[reducible, inline] def ofRepr [StableKey β] (format : StableKey.Format) (repr : α → β) (ofRepr : β → Option α)
    (h : ∀ a, ofRepr (repr a) = some a) : StableKey α where
  push a := push (repr a)
  pushLast a := pushLast (repr a)
  read bytes pos := match read bytes pos with
    | .ok b pos => match ofRepr b with
      | some a => .ok a pos
      | none => .error
    | .error => .error
  readLast bytes pos := match readLast bytes pos with
    | some b => ofRepr b
    | none => none
  format := format
  push_eq a := push_eq (repr a)
  pushLast_eq a := pushLast_eq (repr a)
  read_push a before after := by simp only [read_push, h]
  readLast_pushLast a before := by simp only [readLast_pushLast, h]

/-- Represents `α` by `β`, whose bytes it gets. `ofRepr` may refuse a value that stands for none of `α`. It may also make a key of one for which `repr` has
another value, but no map would find such a key. In both cases the `condition` has to say which values there are.

This also keeps the keys of a type whose constructors get other names: `β` is then a type with the old names.

An upgrade cannot see that these functions have become others, and the keys that there are would mean something else then. So with other functions, declare
a new map. -/
@[reducible, inline] def via [StableKey β] (repr : α → β) (ofRepr : β → Option α)
    (condition : Candid.Takes (∀ b, (ofRepr b).map repr = some b) := by unconditional "to refuse some values, or to make the same key of two")
    (h : ∀ a, ofRepr (repr a) = some a := by first | exact fun _ => rfl | (intro a; cases a <;> rfl) | simp) : StableKey α :=
  .ofRepr (match condition with | .all _ => format β | .only condition => .where (condition ()) (format β)) repr ofRepr h

/-- If a type has the bytes of another, and the order too, so do its keys. -/
theorem _root_.IC.OrderedKey.via [Ord α] [StableKey α] [Ord β] [StableKey β] [OrderedKey β] (repr : α → β)
    (order : ∀ a b, compare a b = compare (repr a) (repr b))
    (push_eq : ∀ a, push a .empty = push (repr a) .empty := by exact fun _ => rfl)
    (pushLast_eq : ∀ a, pushLast a .empty = pushLast (repr a) .empty := by exact fun _ => rfl) : OrderedKey α where
  compare_push a b r s := by rw [push_eq, push_eq, order]; exact OrderedKey.compare_push (repr a) (repr b) r s
  compare_pushLast a b := by rw [pushLast_eq, pushLast_eq, order]; exact OrderedKey.compare_pushLast (repr a) (repr b)

end StableKey
end IC

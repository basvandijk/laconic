import IC.StableMap.Directory
import IC.StableKey.Range
import IC.View

/-!
Maps in stable memory, which the command `stable state` declares.

    stable state notes : StableMap (Principal × Nat) Note

    @[query] def notesOf (user : Principal) : Query (Array Note) := do
      return (← (notes.under user).toArray).map (·.2)

An entry is read when it is asked for, and written at once, so a map can be larger than the heap, and an upgrade leaves it where it
is. The entries are sorted by their keys (see `StableKey` for the order).

If a message is undone, so is what it did to a map. This is so for everything in stable memory.
-/

namespace IC

open Stable
open StableTree (Range Cursor)

/-- The types that a `stable state` can have: maps, sets and arrays. -/
class Stable.Container (T : Type) (α : outParam Type) where
  /-- One that has not been found in stable memory yet. -/
  new : BaseIO T
  /-- What the bytes of its keys mean. -/
  key : StableKey.Format
  /-- The type of its values. -/
  [value : CandidType α]
  /-- Finds it in stable memory, where the directory has this entry for it, or makes it. The answer is the entry that it has from now on. -/
  attach : T → (name : String) → (former : List (Candid.Former α)) → Option Entry → Init Entry
  /-- Is there nothing in it? -/
  isEmpty : T → View Bool
  /-- It is not in stable memory any more: `finishFormer` has given its pages back. -/
  forget : T → BaseIO Unit

/-- A map in stable memory, sorted by its keys, which `stable state` declares. Nothing else makes one, but a function can have one as a parameter.
`κ` needs an instance of `StableKey`, and `α` one of `CandidType`. Both belong to the type, so nothing can read or write the map with other instances
than those of its declaration. -/
structure StableMap (κ α : Type) [StableKey κ] [CandidType α] where
  private mk ::
  /-- The first page of its tree, and how its values are read. -/
  private place : IO.Ref (Option (Nat × Candid.Stored α))
  /-- The web pages that have read it. -/
  private readers : View.Watch.Readers

namespace StableMap
variable [StableKey κ] [CandidType α]

instance : Nonempty (StableMap κ α) := ⟨⟨Classical.choice inferInstance, Classical.choice inferInstance⟩⟩

@[noinline] private def notThere : Write Unit :=
  fail "this `stable state` is not there, so nothing can be written to it: a `former stable state` is there only during the upgrade from a version that had it, \
    and outside of a canister, as in a test that calls this function itself, there is none"

@[noinline] private def tooDeep : Write Unit :=
  fail s!"this value is nested too deeply: no more than {Candid.maxLevels} structures, arrays and cases of inductive types may lie in one another, \
    since to read a value takes stack for each of them"

@[noinline] private def unreadable (stored : Candid.Stored α) (what : String) : Read β :=
  fail s!"the `stable state` `{stored.name}` has a {what}"

private def valueOf (stored : Candid.Stored α) (bytes : ByteArray) : Read α := match stored.read bytes with
  | .ok a => return a
  | .error e => unreadable stored s!"value that cannot be read: {e}"

private def keyOf (stored : Candid.Stored α) (bytes : ByteArray) : Read κ := match StableKey.ofBytes? bytes with
  | some k => return k
  | none => unreadable stored "key that cannot be read"

/-- The number of entries. This is known, and not counted. -/
def size (m : StableMap κ α) : View Nat := m.readers.read do
  let some (root, _) ← m.place.get | return 0
  treeSize root

/-- Is there no entry? -/
def isEmpty (m : StableMap κ α) : View Bool := return (← m.size) == 0

/-- Is there an entry with this key? -/
def contains (m : StableMap κ α) (k : κ) : View Bool :=
  let key := StableKey.toBytes k
  m.readers.readEntry (some hash) key do
    let some (root, _) ← m.place.get | return false
    treeContains root key

/-- The value that belongs to a key, if there is one. -/
def get? (m : StableMap κ α) (k : κ) : View (Option α) :=
  let key := StableKey.toBytes k
  m.readers.readEntry (some hash) key do
    let some (root, stored) ← m.place.get | return none
    let some bytes ← treeGet? root key | return none
    return some (← valueOf stored bytes)

/-- The value that belongs to a key, or `default` if there is none. -/
def getD (m : StableMap κ α) (k : κ) (default : α) : View α := return (← m.get? k).getD default

/-- Gives a key this value, also if it has another one. It is an error if the key has more than 8 KiB (in a text or byte array that another
part of the key follows, the bytes 0 and 1 count twice), if more than 1,000 structures, arrays and cases lie in one another in the value, or if
there is not enough stable memory. Then nothing changes.

If the canister does not have the cycles to pay for more stable memory, the message traps. So all that it did is undone, and
`try … catch` does not catch this. -/
def insert (m : StableMap κ α) (k : κ) (a : α) : Write Unit := do
  let some (root, stored) ← m.place.get | notThere
  let bytes := stored.write a
  if stored.isTooDeep bytes then tooDeep
  -- Before the value is there, since each of the two can fail.
  if stored.isFirst then
    noteFirst stored.name
    m.place.set (some (root, { stored with isFirst := false }))
  let key := StableKey.toBytes k
  put root key bytes
  m.readers.changedEntry (some hash) key

/-- Removes the entry with this key, if there is one. -/
def erase (m : StableMap κ α) (k : κ) : Write Unit := do
  let some (root, _) ← m.place.get | return
  let key := StableKey.toBytes k
  if ← treeErase root key then m.readers.changedEntry (some hash) key

/-- Changes the value that belongs to a key, if there is one. This can fail as `insert` can. -/
def modify (m : StableMap κ α) (k : κ) (f : α → α) : Write Unit := do
  if let some a ← m.get? k then m.insert k (f a)

/-- Changes, adds or removes the value that belongs to a key. This can fail as `insert` can. -/
def alter (m : StableMap κ α) (k : κ) (f : Option α → Option α) : Write Unit := do
  let old? ← m.get? k
  match f old? with
  | some a => m.insert k a
  | none => if old?.isSome then m.erase k

/-- Removes all entries. This takes no longer if there are many. -/
def clear (m : StableMap κ α) : Write Unit := do
  let some (root, _) ← m.place.get | return
  treeClear root
  m.readers.changed

/-! ## Parts of a map -/

/-- A part of a map: `m[a...b]`, or another range of keys, `m.under p` or `m.startingWith text`, and all of these in `reverse`.

A loop over a part reads one entry after the other. It may change the map, and wait for other canisters: each step gives the first
entry behind the last one that there is at that moment. So an entry that is removed before the loop comes to it is left out, one that
is added ahead of it is visited, and no key comes twice. -/
structure Slice (κ α : Type) [StableKey κ] [CandidType α] where
  /-- The map that this is a part of. -/
  whole : StableMap κ α
  /-- Which keys it has. -/
  range : StableKey.Range κ := {}
  /-- From the last entry to the first? -/
  down : Bool := false

/-- The entries whose keys begin with `p`: the first component of a tuple, the first field of a structure, or a tuple of the
first few. The types have to be the same, so a `Nat` is no beginning of keys whose first field is a `UInt16`. (But a number that is
written out, as in `m.under 2026`, has the type that the field has.) For the beginning of a text there is `startingWith`. -/
def under (m : StableMap κ α) [KeyBeginning π κ] (p : π) : Slice κ α := { whole := m, range := .under p }

/-- The entries whose keys, which are texts, begin with a text. -/
def startingWith (m : StableMap String α) (text : String) : Slice String α := { whole := m, range := .startingWith text }

/-- The entries from the last to the first. -/
def reverse (m : StableMap κ α) : Slice κ α := { whole := m, down := true }

namespace Slice

/-- The same entries in the other order. -/
def reverse (s : Slice κ α) : Slice κ α := { s with down := !s.down }

/-- The entries of a part that are in a range as well: `(notes.under user)[(user, 7)<...*]` are the notes of a user after the number 7. -/
def within (s : Slice κ α) (range : StableKey.Range κ) : Slice κ α := { s with range := s.range ∩ range }

end Slice

section
open StableKey.ToRange

instance : Std.Rcc.Sliceable (Slice κ α) κ (Slice κ α) := ⟨fun s r => s.within (toRange r)⟩
instance : Std.Rco.Sliceable (Slice κ α) κ (Slice κ α) := ⟨fun s r => s.within (toRange r)⟩
instance : Std.Rci.Sliceable (Slice κ α) κ (Slice κ α) := ⟨fun s r => s.within (toRange r)⟩
instance : Std.Roc.Sliceable (Slice κ α) κ (Slice κ α) := ⟨fun s r => s.within (toRange r)⟩
instance : Std.Roo.Sliceable (Slice κ α) κ (Slice κ α) := ⟨fun s r => s.within (toRange r)⟩
instance : Std.Roi.Sliceable (Slice κ α) κ (Slice κ α) := ⟨fun s r => s.within (toRange r)⟩
instance : Std.Ric.Sliceable (Slice κ α) κ (Slice κ α) := ⟨fun s r => s.within (toRange r)⟩
instance : Std.Rio.Sliceable (Slice κ α) κ (Slice κ α) := ⟨fun s r => s.within (toRange r)⟩
instance : Std.Rii.Sliceable (Slice κ α) κ (Slice κ α) := ⟨fun s _ => s⟩

instance : Std.Rcc.Sliceable (StableMap κ α) κ (Slice κ α) := ⟨fun m r => { whole := m, range := toRange r }⟩
instance : Std.Rco.Sliceable (StableMap κ α) κ (Slice κ α) := ⟨fun m r => { whole := m, range := toRange r }⟩
instance : Std.Rci.Sliceable (StableMap κ α) κ (Slice κ α) := ⟨fun m r => { whole := m, range := toRange r }⟩
instance : Std.Roc.Sliceable (StableMap κ α) κ (Slice κ α) := ⟨fun m r => { whole := m, range := toRange r }⟩
instance : Std.Roo.Sliceable (StableMap κ α) κ (Slice κ α) := ⟨fun m r => { whole := m, range := toRange r }⟩
instance : Std.Roi.Sliceable (StableMap κ α) κ (Slice κ α) := ⟨fun m r => { whole := m, range := toRange r }⟩
instance : Std.Ric.Sliceable (StableMap κ α) κ (Slice κ α) := ⟨fun m r => { whole := m, range := toRange r }⟩
instance : Std.Rio.Sliceable (StableMap κ α) κ (Slice κ α) := ⟨fun m r => { whole := m, range := toRange r }⟩
instance : Std.Rii.Sliceable (StableMap κ α) κ (Slice κ α) := ⟨fun m _ => { whole := m }⟩

end

/-- The keys of a part. A loop over them does not read the values. -/
structure Keys (κ α : Type) [StableKey κ] [CandidType α] where
  /-- The part that has these keys. -/
  part : Slice κ α

/-- The keys of the part, without the values. -/
def Slice.keys (s : Slice κ α) : Keys κ α := ⟨s⟩

/-- All keys, without the values. -/
def keys (m : StableMap κ α) : Keys κ α := ⟨{ whole := m }⟩

/-! ### Loops -/

/-- The range in the tree `root`, and the place before its first entry. -/
private def Slice.begin (s : Slice κ α) (root : Nat) (keysOnly : Bool) : Read (Range × Cursor) := do
  let range : Range := { root, start := s.range.start, stop := s.range.stop, down := s.down, valueLimit := if keysOnly then some 0 else none }
  return (range, ← treeBegin range)

private def entryOf (stored : Candid.Stored α) (cursor : Cursor) : Read (κ × α) := do
  let k ← keyOf stored cursor.key
  return (k, ← valueOf stored cursor.value)

variable [Monad μ] [MonadLiftT View μ] [ForIn μ Lean.Loop Unit]

/-- A loop over the entries of a part, or over what `what` makes of them. -/
@[inline] private def Slice.loop (s : Slice κ α) (keysOnly : Bool) (what : Candid.Stored α → Cursor → Read γ) (init : β)
    (f : γ → β → μ (ForInStep β)) : μ β := do
  let read {δ : Type} (x : Read δ) : View δ := s.whole.readers.read x
  let some (root, stored) ← read s.whole.place.get | return init
  let (range, cursor) ← read (s.begin root keysOnly)
  let (_, b) ← forIn Lean.Loop.mk (cursor, init) fun _ (cursor, b) => do
    let cursor ← read (treeNext range cursor)
    if !cursor.isEntry then return .done (cursor, b)
    match ← f (← read (what stored cursor)) b with
    | .yield b => return .yield (cursor, b)
    | .done b => return .done (cursor, b)
  return b

@[inline] protected def Slice.forIn (s : Slice κ α) (init : β) (f : κ × α → β → μ (ForInStep β)) : μ β := s.loop false entryOf init f

@[inline] protected def Keys.forIn (s : Keys κ α) (init : β) (f : κ → β → μ (ForInStep β)) : μ β :=
  s.part.loop true (fun stored cursor => keyOf stored cursor.key) init f

instance : ForIn μ (Slice κ α) (κ × α) := ⟨Slice.forIn⟩
instance : ForIn μ (StableMap κ α) (κ × α) := ⟨fun m => Slice.forIn { whole := m }⟩
instance : ForIn μ (Keys κ α) κ := ⟨Keys.forIn⟩

omit [Monad μ] [MonadLiftT View μ] [ForIn μ Lean.Loop Unit]

/-! ### What is made of a part

The loops are in functions without instances among their arguments. In a function with some, which those for users have, a `for` takes
stack for each entry, except in the copies that Lean makes for instances that it knows. -/

/-- What `read` makes of the entries behind a place, but of at most `limit` of them. -/
private def collectFrom (range : Range) (cursor : Cursor) (limit : Option Nat) (read : Cursor → Read β) : Read (Array β) := do
  let mut cursor := cursor
  let mut result := #[]
  while limit.all (result.size < ·) do
    cursor ← treeNext range cursor
    if !cursor.isEntry then break
    result := result.push (← read cursor)
  return result

private def countFrom (range : Range) (cursor : Cursor) : Read Nat := do
  let mut cursor := cursor
  let mut n := 0
  repeat
    cursor ← treeNext range cursor
    if !cursor.isEntry then break
    n := n + 1
  return n

private def eraseFrom (range : Range) (cursor : Cursor) : Write Unit := do
  let mut cursor := cursor
  repeat
    cursor ← treeNext range cursor
    if !cursor.isEntry then break
    discard <| treeErase range.root cursor.key

private def Slice.collect (s : Slice κ α) (keysOnly : Bool) (limit : Option Nat) (read : Candid.Stored α → Cursor → Read β) : View (Array β) := s.whole.readers.read do
  let some (root, stored) ← s.whole.place.get | return #[]
  let (range, cursor) ← s.begin root keysOnly
  collectFrom range cursor limit (read stored)

namespace Keys

/-- All keys of the part. -/
def toArray (s : Keys κ α) : View (Array κ) := s.part.collect true none fun stored cursor => keyOf stored cursor.key

/-- At most the first `limit` keys. -/
def take (s : Keys κ α) (limit : Nat) : View (Array κ) := s.part.collect true (some limit) fun stored cursor => keyOf stored cursor.key

/-- The first key, if there is one. -/
def first? (s : Keys κ α) : View (Option κ) := return (← s.take 1)[0]?

/-- The same keys in the other order. -/
def reverse (s : Keys κ α) : Keys κ α := ⟨s.part.reverse⟩

/-- How many keys the part has. They are counted. -/
def count (s : Keys κ α) : View Nat := s.part.whole.readers.read do
  let some (root, _) ← s.part.whole.place.get | return 0
  let (range, cursor) ← s.part.begin root true
  countFrom range cursor

/-- Is there no key in the part? -/
def isEmpty (s : Keys κ α) : View Bool := return (← s.first?).isNone

end Keys

namespace Slice

/-- All entries of the part. -/
def toArray (s : Slice κ α) : View (Array (κ × α)) := s.collect false none entryOf

/-- At most the first `limit` entries. -/
def take (s : Slice κ α) (limit : Nat) : View (Array (κ × α)) := s.collect false (some limit) entryOf

/-- The values alone, and at most `limit` of them. This is for a `StableArray`, whose keys are only the places of its elements. -/
def takeValues (s : Slice κ α) (limit : Option Nat) : View (Array α) := s.collect false limit fun stored cursor => valueOf stored cursor.value

/-- The first entry, if there is one. -/
def first? (s : Slice κ α) : View (Option (κ × α)) := return (← s.take 1)[0]?

/-- How many entries the part has. They are counted, but their values are not read. -/
def count (s : Slice κ α) : View Nat := s.keys.count

/-- Is there no entry in the part? -/
def isEmpty (s : Slice κ α) : View Bool := s.keys.isEmpty

/-- Removes the entries of the part, one after the other. -/
def clear (s : Slice κ α) : Write Unit := do
  let some (root, _) ← s.whole.place.get | return
  let (range, cursor) ← s.begin root true
  eraseFrom range cursor
  s.whole.readers.changed

end Slice

/-- All entries. -/
def toArray (m : StableMap κ α) : View (Array (κ × α)) := Slice.toArray { whole := m }

/-- At most the first `limit` entries. -/
def take (m : StableMap κ α) (limit : Nat) : View (Array (κ × α)) := Slice.take { whole := m } limit

/-- The entry with the first key, if there is one. -/
def minEntry? (m : StableMap κ α) : View (Option (κ × α)) := Slice.first? { whole := m }

/-- The entry with the last key, if there is one. -/
def maxEntry? (m : StableMap κ α) : View (Option (κ × α)) := m.reverse.first?

/-! ## At the start of the program -/

/-- Finds the map in stable memory, or makes it. -/
def attach (m : StableMap κ α) (kind : Kind) (name : String) (former : List (Candid.Former α)) (old? : Option Entry) : Init Entry := do
  let (entry, stored) ← Stable.attach name kind (StableKey.format κ) former old?
  m.place.set (some (entry.root, stored))
  return entry

instance : Stable.Container (StableMap κ α) α where
  new := return ⟨← IO.mkRef none, ← View.Watch.Readers.new⟩
  key := StableKey.format κ
  attach m := m.attach .map
  isEmpty := isEmpty
  forget m := m.place.set none

end StableMap
end IC

import IC.StableTree.Basic

/-!
Entries in the order of their keys.

A loop remembers no more than the key that it is at. Each step gives the first entry behind this key that the tree has at
that moment (or the last one before it, if the loop goes down), as long as it is in the range. So a loop may change the
tree, and wait while others do:

- An entry that is erased before the loop comes to it is left out.
- An entry that is added is visited if its key is still ahead, and not if the loop is past it.
- The value is the one that the entry has when the loop comes to it.
- No key comes twice.

So that a step does not have to search, the loop also knows its place in a leaf, and how often the entries of the tree have
got other places (`IC.StableTree.Memory.moves`): if that has changed, it looks for its key again.
-/

namespace IC.StableTree

open Memory

/-- Entries to go through: those whose keys are not below `start`, but below `stop` if there is one. -/
structure Range where
  /-- The first page of the tree. -/
  root : Nat
  start : ByteArray := .empty
  stop : Option ByteArray := none
  /-- From the last entry to the first? -/
  down : Bool := false
  /-- If so many bytes of each value are enough, the others stay where they are. -/
  valueLimit : Option Nat := none

/-- Where a loop is: at an entry, or before the first one, or at the end. All is in one object of the heap, which the next step
uses again. -/
structure Cursor where
  key : ByteArray := .empty
  value : ByteArray := .empty
  /-- Is there an entry? -/
  isEntry : Bool := false
  /-- Has the loop come to an entry yet? -/
  hasBegun : Bool := false
  /-- The cells of this leaf that come next are those from `first` to before `last`. -/
  page : Page := 0
  first : Nat := 0
  last : Nat := 0
  /-- A key above these cells and not above those that follow in the next leaf, or, if the loop goes down, a key that is not above
  these cells and above those in the leaf before. `none` if the range ends in this leaf. -/
  beside : Option ByteArray := none
  /-- `IC.StableTree.Memory.moves` when that was so. -/
  moves : Nat := 0

section
variable {m : Type → Type} [Monad m] [Memory m]

/-- How many of the cells from the one with the number `first` on have a key below this one, and those before them. -/
@[specialize] def cellsBelow (p : Page) (key : ByteArray) (first : Nat) : m Nat := do
  let count ← short p 2
  let place ← searchFrom p key first count
  return if place.isFound then place.index - 1 else place.index

/-- Goes down to the leaf in which a key is, or would be. The answer also has the key that separates it from the leaf behind it,
if there is one. -/
@[specialize] def leafUp (key : ByteArray) : (level page : Nat) → (beside : Option ByteArray) → m (Page × Option ByteArray)
  | 0, page, beside => do
    let p ← locate page
    return (p, beside)
  | level + 1, page, beside => do
    let p ← locate page
    let count ← short p 2
    let place ← searchFrom p key 1 count
    let beside ← if place.index < count then some <$> keyAt p place.index else pure beside
    let below ← childAt p (place.index - 1)
    leafUp key level below beside

/-- Goes down to the leaf in which the last key before this one is, or would be, or to the last leaf. The answer also has the key
that separates it from the leaf before it, if there is one. -/
@[specialize] def leafDown (key : Option ByteArray) : (level page : Nat) → (beside : Option ByteArray) → m (Page × Option ByteArray)
  | 0, page, beside => do
    let p ← locate page
    return (p, beside)
  | level + 1, page, beside => do
    let p ← locate page
    let n ← match key with
      | some key => cellsBelow p key 1
      | none => short p 2
    let beside ← if 1 < n then some <$> keyAt p (n - 1) else pure beside
    let below ← childAt p (n - 1)
    leafDown key level below beside

namespace Range

/-- Looks for the first entries from a key on, or behind it. They are in the leaf for the key, or in one of the next ones if it has
none. -/
@[specialize] def seekUp (r : Range) (c : Cursor) : (rounds : Nat) → (key : ByteArray) → (behind : Bool) → m Cursor
  | 0, _, _ => return { c with first := 0, last := 0, beside := none }
  | rounds + 1, key, behind => do
    let root ← locate r.root
    let level ← short root 0
    let (page, beside) ← leafUp key level r.root none
    let count ← short page 2
    let place ← searchFrom page key 0 count
    let first := if place.isFound && !behind then place.index - 1 else place.index
    -- Does the range go on behind this leaf?
    let beside := beside.filter fun key => r.stop.all fun stop => compare key stop = .lt
    let last ← match beside, r.stop with
      | none, some stop => cellsBelow page stop 0
      | _, _ => pure count
    let moves ← Memory.moves r.root
    let c := { c with page, first, last, beside, moves }
    if first < last then return c else match beside with
      | none => return c
      | some key => seekUp r c rounds key false

/-- Looks for the last entries before a key, or for the last ones of all. They are in the leaf for the key, or in one of those before
if it has none. -/
@[specialize] def seekDown (r : Range) (c : Cursor) : (rounds : Nat) → (key : Option ByteArray) → m Cursor
  | 0, _ => return { c with first := 0, last := 0, beside := none }
  | rounds + 1, key => do
    let root ← locate r.root
    let level ← short root 0
    let (page, beside) ← leafDown key level r.root none
    let last ← match key with
      | some key => cellsBelow page key 0
      | none => short page 2
    -- Does the range go on before this leaf?
    let beside := beside.filter fun key => compare r.start key = .lt
    let first ← match beside with
      | none => cellsBelow page r.start 0
      | some _ => pure 0
    let moves ← Memory.moves r.root
    let c := { c with page, first, last, beside, moves }
    if first < last then return c else match beside with
      | none => return c
      | some key => seekDown r c rounds (some key)

/-- The place before the first entry. There are no more leaves than pages, so `seekUp` and `seekDown` never need more rounds. -/
@[specialize] def begin (r : Range) : m Cursor := do
  let pages ← Memory.size
  if r.down then seekDown r {} pages r.stop else seekUp r {} pages r.start false

/-- Looks for the next entries, if they are not known. -/
@[specialize] def find (r : Range) (c : Cursor) : m Cursor := do
  let moves ← Memory.moves r.root
  let pages ← Memory.size
  if c.moves = moves then
    if c.first < c.last then return c
    else match c.beside with
      | none => return c
      | some key => if r.down then seekDown r c pages (some key) else seekUp r c pages key false
  else if r.down then seekDown r c pages (if c.hasBegun then some c.key else r.stop)
  else if c.hasBegun then seekUp r c pages c.key true
  else seekUp r c pages r.start false

/-- Goes to the next entry. -/
@[specialize] def next (r : Range) (c : Cursor) : m Cursor := do
  let c ← r.find c
  if c.first < c.last then
    let cell ← slot c.page (if r.down then c.last - 1 else c.first)
    let size ← short c.page cell
    let key ← read c.page (cell + 4) size
    let value ← if r.valueLimit = some 0 then pure .empty else valueAt c.page cell r.valueLimit
    if r.down then return { c with key, value, isEntry := true, hasBegun := true, last := c.last - 1 }
    else return { c with key, value, isEntry := true, hasBegun := true, first := c.first + 1 }
  else return { c with isEntry := false }

end Range

end

end IC.StableTree

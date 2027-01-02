import IC.StableTree.Memory
import IC.Principal

/-!
The pages of a tree.

    0   the level: 0 for a leaf, and else 1 more than the pages below it     (2 bytes)
    2   the number of cells                                                  (2 bytes)
    4   the bytes at the end of the page that cells have taken …             (2 bytes)
    6   … and how many of these no cell needs any more                       (2 bytes)
    8   in the first page of a tree: the number of its entries               (8 bytes)
    16  for each cell, in the order of the keys, where it begins             (2 bytes each)
        free room
        the cells, in any order, up to the end of the page

A cell is

    0   the size of the key                                                  (2 bytes)
    2   the size of the value, or 65535 if it is outside of the tree         (2 bytes)
    4   the key
        the value; or the first and the last of its pages, and its size      (8 bytes each)

In a leaf the cells are the entries. In other pages the value is the number of a page (8 bytes). The keys below that page
are not below the key of the cell, and they are below the key of the next cell. The first key of such a page does not
matter: nobody looks at it.
-/

namespace IC.StableTree

open Memory

section
variable {m : Type → Type} [Monad m] [Memory m]

/-- What cells can take in a page, with the two bytes that say where each of them begins. -/
@[inline] def capacity (m : Type → Type) [Memory m] : Nat := pageSize m - 16

/-- Where the cell with the number `i` begins. -/
@[inline] def slot (p : Page) (i : Nat) : m Nat := short p (16 + 2 * i)

/-- What a value takes in a cell that has `n` as its size. -/
@[inline] def valueBytes (n : Nat) : Nat := if n = 65535 then 24 else n

/-- The size of the cell that begins here. -/
@[inline] def sizeAt (p : Page) (cell : Nat) : m Nat := do
  let key ← short p cell
  let value ← short p (cell + 2)
  return 4 + key + valueBytes value

/-- What the cells of a page take. -/
@[inline] def fill (p : Page) : m Nat := do
  let count ← short p 2
  let used ← short p 4
  let garbage ← short p 6
  return used - garbage + 2 * count

/-! ## Search -/

/-- Where a key is among the cells of a page, or would be. -/
structure Place where
  /-- How many cells have a key that is not above this one. -/
  index : Nat
  /-- Is it the key of the last of these cells? -/
  isFound : Bool

/-- Looks for a key among the cells from `low` to before `high`. -/
@[specialize] def searchFrom (p : Page) (key : ByteArray) (low high : Nat) : m Place :=
  if _h : low < high then do
    let middle := (low + high) / 2
    match ← compareKey p (16 + 2 * middle) key with
    | .lt => searchFrom p key (middle + 1) high
    | .eq => return ⟨middle + 1, true⟩
    | .gt => searchFrom p key low middle
  else return ⟨low, false⟩
termination_by high - low

/-- Looks for a key in a page, among the cells from `first` on. If the page is the last one of its level, the last cell comes
first: entries are often added behind all others. -/
@[specialize] def search (p : Page) (key : ByteArray) (first : Nat) (isLast : Bool) : m Place := do
  let count ← short p 2
  if isLast && first < count then
    match ← compareKey p (16 + 2 * (count - 1)) key with
    | .lt => return ⟨count, false⟩
    | .eq => return ⟨count, true⟩
    | .gt => searchFrom p key first (count - 1)
  else searchFrom p key first count

/-- The page that the cell with the number `i` stands for, above the leaves. -/
@[inline] def childAt (p : Page) (i : Nat) : m Nat := do
  let cell ← slot p i
  let key ← short p cell
  word p (cell + 4 + key)

/-- The key of the cell with the number `i`. -/
@[inline] def keyAt (p : Page) (i : Nat) : m ByteArray := do
  let cell ← slot p i
  let key ← short p cell
  read p (cell + 4) key

/-! ## Cells in the heap -/

/-- A cell with an entry. If the value is outside of the tree, this gets what says where it is. -/
def entryCell (key value : ByteArray) (isOutside : Bool) : ByteArray :=
  pushShort (pushShort (.emptyWithCapacity (4 + key.size + value.size)) key.size) (if isOutside then 65535 else value.size) ++ key ++ value

/-- A cell for a page below. -/
def childCell (key : ByteArray) (child : Nat) : ByteArray := entryCell key (pushWord .empty child) false

/-- The key of a cell. -/
def keyOf (cell : ByteArray) : ByteArray := cell.extract 4 (4 + shortOf cell)

/-- The same cell with another key. -/
def withKey (key cell : ByteArray) : ByteArray :=
  pushShort .empty key.size ++ cell.extract 2 4 ++ key ++ cell.extract (4 + shortOf cell) cell.size

/-! ## Changes in place -/

/-- Adds a cell as the one with the number `i`. There has to be room for it that lies together. -/
@[specialize] def insertCell (p : Page) (i : Nat) (cell : ByteArray) : m Unit := do
  let count ← short p 2
  let used ← short p 4
  let start := pageSize m - used - cell.size
  move p (16 + 2 * i) (18 + 2 * i) (2 * (count - i))
  setShort p (16 + 2 * i) start
  write p start cell 0 cell.size
  setShort p 2 (count + 1)
  setShort p 4 (used + cell.size)

/-- Removes the cell with the number `i`. The answer is its size. -/
@[specialize] def removeCell (p : Page) (i : Nat) : m Nat := do
  let count ← short p 2
  let garbage ← short p 6
  let size ← sizeAt p (← slot p i)
  move p (18 + 2 * i) (16 + 2 * i) (2 * (count - 1 - i))
  setShort p 2 (count - 1)
  setShort p 6 (garbage + size)
  return size

/-- Puts another cell in the place of the one with the number `i`: where that is, or where there is free room. The answer is
`false`, and nothing has changed, if there is not enough of it. -/
@[specialize] def replaceCell (p : Page) (i : Nat) (cell : ByteArray) : m Bool := do
  let old ← slot p i
  let size ← sizeAt p old
  if cell.size = size then
    write p old cell 0 cell.size
    return true
  let garbage ← short p 6
  if cell.size < size then
    write p old cell 0 cell.size
    setShort p 6 (garbage + (size - cell.size))
    return true
  let count ← short p 2
  let used ← short p 4
  if 16 + 2 * count + used + cell.size ≤ pageSize m then
    let start := pageSize m - used - cell.size
    write p start cell 0 cell.size
    setShort p (16 + 2 * i) start
    setShort p 4 (used + cell.size)
    setShort p 6 (garbage + size)
    return true
  return false

/-! ## Changes of whole pages -/

/-- Makes a page without cells. Bytes 8 to 15 stay as they are. -/
@[inline] def makeNode (p : Page) (level : Nat) : m Unit := do
  setShort p 0 level
  setShort p 2 0
  setShort p 4 0
  setShort p 6 0

/-- Reads `n` cells from the one with the number `i` on. -/
@[specialize] def loadFrom (p : Page) : (n i : Nat) → (cells : Array ByteArray) → m (Array ByteArray)
  | 0, _, cells => return cells
  | n + 1, i, cells => do
    let cell ← slot p i
    let size ← sizeAt p cell
    let bytes ← read p cell size
    loadFrom p n (i + 1) (cells.push bytes)

/-- All cells of a page. -/
@[specialize] def load (p : Page) : m (Array ByteArray) := do
  let count ← short p 2
  loadFrom p count 0 (.emptyWithCapacity count)

/-- Writes `n` cells, from the one with the number `i` in the array on, as the cells of a page from the one with the number `count` on. `used` bytes at the
end of the page are taken, and the answer is how many are then. There has to be room that lies together. -/
@[specialize] def append (p : Page) (cells : Array ByteArray) : (n i count used : Nat) → m Nat
  | 0, _, _, used => return used
  | n + 1, i, count, used => do
    let cell := cells[i]!
    let start := pageSize m - used - cell.size
    setShort p (16 + 2 * count) start
    write p start cell 0 cell.size
    append p cells n (i + 1) (count + 1) (used + cell.size)

/-- Makes a page of the cells from the one with the number `first` in the array to before `last`. Bytes 8 to 15 stay as they are. -/
@[specialize] def store (p : Page) (level : Nat) (cells : Array ByteArray) (first last : Nat) : m Unit := do
  let used ← append p cells (last - first) first 0 0
  setShort p 0 level
  setShort p 2 (last - first)
  setShort p 4 used
  setShort p 6 0

/-- Sees to it that the cells of a page can get `room` more bytes that lie together. The page has to have that much. -/
@[specialize] def makeWay (p : Page) (room : Nat) : m Unit := do
  let count ← short p 2
  let used ← short p 4
  if 16 + 2 * count + used + room > pageSize m then
    let cells ← load p
    let level ← short p 0
    store p level cells 0 cells.size

/-- Adds a cell as the one with the number `i`. There has to be room for it, but this need not lie together. -/
@[specialize] def addCell (p : Page) (i : Nat) (cell : ByteArray) : m Unit := do
  makeWay p (cell.size + 2)
  insertCell p i cell

/-- Makes page `q` the same as page `p`. Bytes 8 to 15 stay as they are. -/
@[specialize] def copyNode (p q : Page) : m Unit := do
  let head ← read p 0 8
  let cells ← read p 16 (pageSize m - 16)
  write q 0 head 0 8
  write q 16 cells 0 (pageSize m - 16)

end

end IC.StableTree

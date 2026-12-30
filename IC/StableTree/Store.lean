import IC.StableTree.Node

/-!
A store of pages, in which the trees of a canister live together.

    page 0     0   "LCPG", the version of the layout (1 byte), the bytes in a page (3 bytes)
               8   the first page that has never been used
               16  the first free page, or 0
               24  the number of free pages
               32  the first page of the first tree that is to be taken apart, or 0
    page 1 …   pages of trees, pages with a value or a part of it, and free pages

Page 0 is no page of a tree, so 0 stands for no page.

A value that is too large for a tree is in pages of its own: each begins with the number of the next page (8 bytes, 0 in
the last one), and the rest are bytes of the value. The free pages are such a chain, too. So a value's pages become free
at once, however many they are: only the last one changes.

A tree that is dropped is not looked through at once, since it may have more pages than a message can touch. Its first
page goes on a list, whose links are the bytes 8 to 15, and when pages are needed `reserve` takes as many from it.
-/

namespace IC.StableTree

open Memory

section
variable {m : Type → Type} [Monad m] [Memory m]

/-! ## Free pages -/

/-- Takes a page. There has to be one: see `reserve`. -/
@[specialize] def allocate : m Nat := do
  let store ← locate 0
  let free ← word store 16
  if free = 0 then
    let next ← word store 8
    setWord store 8 (next + 1)
    return next
  else
    let p ← locate free
    let next ← word p 0
    let count ← word store 24
    setWord store 16 next
    setWord store 24 (count - 1)
    return free

/-- Gives back a chain of `n` pages, of which only the first and the last one are needed. -/
@[specialize] def release (first last n : Nat) : m Unit := do
  let store ← locate 0
  let free ← word store 16
  let count ← word store 24
  let p ← locate last
  setWord p 0 free
  setWord store 16 first
  setWord store 24 (count + n)

/-! ## Values outside of the trees -/

/-- How many bytes of a value are in one page. -/
@[inline] def pieceSize (m : Type → Type) [Memory m] : Nat := pageSize m - 8

/-- How many pages a value of this size takes. -/
@[inline] def piecesOf (m : Type → Type) [Memory m] (size : Nat) : Nat := (size + pieceSize m - 1) / pieceSize m

/-- Writes the first `n` pieces of a value to pages of their own. The page with the piece behind them is `next`. The answer is
the first page. -/
@[specialize] def writePieces (value : ByteArray) : (n next : Nat) → m Nat
  | 0, next => return next
  | n + 1, next => do
    let page ← allocate
    let p ← locate page
    setWord p 0 next
    write p 8 value (n * pieceSize m) (min (pieceSize m) (value.size - n * pieceSize m))
    writePieces value n page

/-- Writes a value, which must not be empty, to pages of its own, from the last to the first. The answer is what a cell says
of it: the first page, the last one, and the size. -/
@[specialize] def writeOutside (value : ByteArray) : m ByteArray := do
  let n := piecesOf m value.size - 1
  let last ← allocate
  let p ← locate last
  setWord p 0 0
  write p 8 value (n * pieceSize m) (value.size - n * pieceSize m)
  let first ← writePieces value n last
  return pushWord (pushWord (pushWord .empty first) last) value.size

/-- `n`, or `limit` if there is one that is less. -/
@[inline] def atMost (limit : Option Nat) (n : Nat) : Nat := match limit with
  | none => n
  | some limit => min limit n

/-- Reads `n` pieces of a value, of which `size` bytes are left, from this page on. -/
@[specialize] def readPieces : (n page size : Nat) → (value : ByteArray) → m ByteArray
  | 0, _, _, value => return value
  | n + 1, page, size, value => do
    let p ← locate page
    let piece ← read p 8 (min (pieceSize m) size)
    let next ← word p 0
    readPieces n next (size - pieceSize m) (value ++ piece)

/-- The value whose size and pages are said by the cell that begins here, or its first `limit` bytes. -/
@[specialize] def readOutside (p : Page) (value : Nat) (limit : Option Nat := none) : m ByteArray := do
  let first ← word p value
  let size ← word p (value + 16)
  let size := atMost limit size
  readPieces (piecesOf m size) first size (.emptyWithCapacity size)

/-- Gives back the pages of a value. -/
@[specialize] def releaseOutside (p : Page) (value : Nat) : m Unit := do
  let first ← word p value
  let last ← word p (value + 8)
  let size ← word p (value + 16)
  release first last (piecesOf m size)

/-! ## Trees that are dropped -/

/-- Lets the pages of a tree be taken apart, whose first page this is. It must not be used any more. -/
@[specialize] def abandon (root : Nat) : m Unit := do
  let store ← locate 0
  let next ← word store 32
  let p ← locate root
  setWord p 8 next
  setWord store 32 root

/-- Of the first `n` cells of a leaf, how many there are up to the last one whose value is outside of the tree. -/
@[specialize] def upToOutside (p : Page) : (n : Nat) → m Nat
  | 0 => return 0
  | n + 1 => do
    let cell ← slot p n
    let value ← short p (cell + 2)
    if value = 65535 then return n + 1 else upToOutside p n

/-- Makes at least one page free of the first tree on the list, whose first page has this level. -/
@[specialize] def takeApartFrom : (level : Nat) → m Unit
  | 0 => do
    let store ← locate 0
    let page ← word store 32
    let p ← locate page
    let count ← short p 2
    let n ← upToOutside p count
    if n = 0 then
      let next ← word p 8
      setWord store 32 next
      release page page 1
    else
      -- One value at a time. The cells behind it have nothing to give back.
      let cell ← slot p (n - 1)
      let key ← short p cell
      setShort p 2 (n - 1)
      releaseOutside p (cell + 4 + key)
  | level + 1 => do
    let store ← locate 0
    let page ← word store 32
    let p ← locate page
    let count ← short p 2
    if count = 0 then
      let next ← word p 8
      setWord store 32 next
      release page page 1
    else
      -- The last page below this one is next.
      let below ← childAt p (count - 1)
      setShort p 2 (count - 1)
      abandon below
      takeApartFrom level

/-- Makes at least one page free that belonged to a dropped tree. The answer is `false` if there is none. -/
@[specialize] def takeApart : m Bool := do
  let store ← locate 0
  let page ← word store 32
  if page = 0 then return false
  let p ← locate page
  let level ← short p 0
  takeApartFrom level
  return true

/-- How many pages can be taken. -/
@[specialize] def available : m Nat := do
  let store ← locate 0
  let next ← word store 8
  let free ← word store 24
  let size ← size
  return free + (size - next)

/-- A region of a canister gets at least so many pages at a time. -/
def growth : Nat := 128

/-- Sees to it that `n` pages can be taken, and one more, which is for `clear`: so this always works, also when memory is
full. The answer is `false` if there is not enough memory. Then the trees are as they were. -/
@[specialize] def reserve (n : Nat) : m Bool := go (n + 1)
where
  @[specialize] go : (rounds : Nat) → m Bool
  | 0 => do
    let available ← available
    return n < available
  | rounds + 1 => do
    let available ← available
    if n < available then return true
    if ← takeApart then go rounds
    else
      let missing := n + 1 - available
      if ← grow (max growth missing) then return true
      grow missing

end

end IC.StableTree

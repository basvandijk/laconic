import IC.StableTree.Store

/-!
A sorted map of bytes: a B+ tree in pages.

The entries are in the leaves, and the pages above say where to look. A change is made in place wherever that is possible: a
few bytes of one leaf, and the number of entries in the first page. Only when a page has no room left, or too little in it,
whole pages are read and written.

All larger changes consist of small steps that leave the entries as they are: a page is divided, two pages are joined, the bound
between two leaves is moved, or the tree gets a level more or less. A step changes one page, one or two below it, and nothing else.
That is what the proofs are about (tests/Proofs), and why a page is divided before the entry is added for which it has no room.

Whoever chooses the keys and the sizes of the values must not be able to fill the memory with pages that have little in them. So
two leaves side by side below the same page have more than two thirds of a page together, in whatever order entries come and go. One of
the two can be empty.

The first page of a tree always is the same one, so its number names the tree.
-/

namespace IC.StableTree

open Memory

section
variable {m : Type → Type} [Monad m] [Memory m]

/-! ## Limits -/

/-- The largest key: an eighth of a page. -/
def maxKeySize (m : Type → Type) [Memory m] : Nat := pageSize m / 8

/-- What a cell for a page below takes at most, with its two bytes at the start of the page. -/
def maxChildFill (m : Type → Type) [Memory m] : Nat := pageSize m / 8 + 14

/-- Is an entry too large for a leaf? If it takes more than half a page, its value is outside of the tree, so that a page can
always be divided into two of which one has room for the entry. -/
@[inline] def isTooLarge (m : Type → Type) [Memory m] (keySize valueSize : Nat) : Bool :=
  2 * (6 + keySize + valueSize) > capacity m

/-- The room that a leaf must have for a new cell of `new` bytes before it is made anew. Otherwise the leaf beside it gets the entry, or
it is divided. That is a sixteenth of a page more than the cell takes: with less, a full page in which entries come and go would be made
anew each time. A cell that takes nearly half of a page does not get as much, since a page can only be divided for half of one. -/
def wantedRoom (m : Type → Type) [Memory m] (new : Nat) : Nat := max new (min (new + pageSize m / 16) (capacity m / 2))

/-- An insertion into a tree with this many levels is refused. Even with two cells in each page, such a tree would be larger than any memory. -/
def maxLevel : Nat := 1000

/-! ## Search -/

/-- Goes down to the leaf in which a key is, or would be, from a page with this level. The answer is its number, and whether it
is the last one. -/
@[specialize] def leafFrom (key : ByteArray) : (level page : Nat) → (isLast : Bool) → m (Nat × Bool)
  | 0, page, isLast => return (page, isLast)
  | level + 1, page, isLast => do
    let p ← locate page
    let count ← short p 2
    let place ← search p key 1 isLast
    let below ← childAt p (place.index - 1)
    leafFrom key level below (isLast && place.index = count)

/-- Where the leaf for a key is, and the key in it. -/
@[inline] def find (root : Nat) (key : ByteArray) : m (Page × Place) := do
  let p ← locate root
  let level ← short p 0
  let (leaf, isLast) ← leafFrom key level root true
  let p ← locate leaf
  let place ← search p key 0 isLast
  return (p, place)

/-- The value of the cell that begins here, or its first `limit` bytes. -/
@[inline] def valueAt (p : Page) (cell : Nat) (limit : Option Nat := none) : m ByteArray := do
  let key ← short p cell
  let value ← short p (cell + 2)
  if value = 65535 then readOutside p (cell + 4 + key) limit else read p (cell + 4 + key) (atMost limit value)

/-- The number of entries. -/
@[inline] def size (root : Nat) : m Nat := do
  let p ← locate root
  word p 8

@[specialize] def get? (root : Nat) (key : ByteArray) : m (Option ByteArray) := do
  let (p, place) ← find root key
  if place.isFound then
    let cell ← slot p (place.index - 1)
    let value ← valueAt p cell
    return some value
  else return none

@[specialize] def contains (root : Nat) (key : ByteArray) : m Bool := do
  let (_, place) ← find root key
  return place.isFound

/-! ## Pages are divided -/

/-- The shortest key that is above `a`, and not above `b`, which is above `a`. -/
def separator (a b : ByteArray) : ByteArray := b.extract 0 (common 0 + 1)
where
  /-- How many bytes the two share at the beginning, if they share `i`. -/
  common (i : Nat) : Nat := if i < a.size ∧ i < b.size ∧ a[i]! = b[i]! then common (i + 1) else i
  termination_by a.size - i

/-- What the cells from the one with the number `first` to before `last` take in a page. -/
def fillOf (cells : Array ByteArray) (first last : Nat) : Nat := go (last - first) first 0
where
  go : Nat → Nat → Nat → Nat
  | 0, _, sum => sum
  | n + 1, i, sum => go n (i + 1) (sum + cells[i]!.size + 2)

/-- Before which cell to divide cells that take `size` bytes together, so that both parts get about the same. -/
def middleOf (cells : Array ByteArray) (size : Nat) : Nat := go cells.size 0 0
where
  go : Nat → Nat → Nat → Nat
  | 0, i, _ => i
  | n + 1, i, sum =>
    let next := sum + cells[i]!.size + 2
    if size ≤ sum + next then i else go n (i + 1) next

/-- How a leaf is divided that gets a new cell. -/
structure Division where
  /-- The cells before the one with this number stay. -/
  cut : Nat
  /-- Does the new cell go to the page on the right, with the others? -/
  toRight : Bool

/-- Is a leaf divided well by this, if the new cell comes before the one with the number `i`, and takes `new` bytes? -/
def Division.isGood (d : Division) (cells : Array ByteArray) (i new capacity : Nat) : Bool :=
  if d.toRight then 0 < d.cut && d.cut ≤ i && fillOf cells d.cut cells.size + new ≤ capacity
  else d.cut < cells.size && i ≤ d.cut && fillOf cells 0 d.cut + new ≤ capacity

/-- In which order entries came to the place where another one comes now. -/
inductive Order where
  | ascending
  | descending
  | none

/-- How to divide a leaf, in which the cells before the new one take `before` bytes, and those behind it `behind`. If entries come in
order, the next ones follow the new one. So it stays with those that came before it, and they can fill their page: only what is on the
other side of it goes to another one. If nothing is there, the new cell gets a page of its own, and leaves a full one behind. Without an
order both parts get about the same. -/
def Division.of (cells : Array ByteArray) (i new capacity before behind : Nat) (order : Order) : Division :=
  let wish : Division :=
    match order with
    | .ascending => ⟨i, false⟩
    | .descending => ⟨i, true⟩
    | .none =>
      let middle := middleOf cells (before + behind)
      ⟨middle, middle ≤ i⟩
  if wish.isGood cells i new capacity then wish
  -- Of what is before the new cell and what is behind it, the smaller part has room for it.
  else ⟨i, behind ≤ before⟩

/-- Do the cells before the one with the number `i` lie higher and higher, `n` of them, and the first one above `start`? -/
@[specialize] def risesBefore (p : Page) : (n i start : Nat) → m Bool
  | 0, _, _ => return true
  | _, 0, _ => return false
  | n + 1, i + 1, start => do
    let cell ← slot p i
    if start < cell then risesBefore p n i cell else return false

/-- The same for the cells from the one with the number `i` on, of which there are `left`. -/
@[specialize] def risesFrom (p : Page) (i start : Nat) : (n left : Nat) → m Bool
  | 0, _ => return true
  | _, 0 => return false
  | n + 1, left + 1 => do
    let cell ← slot p i
    if start < cell then risesFrom p (i + 1) cell n left else return false

/-- In which order the last entries came before the cell with the number `i`, or behind it. Each cell takes the room below those that are
there, so it shows which of two came later. If a page is made anew, its cells lie as if they had come in ascending order, so the cell
behind the new one must be older than the one before it. Cells that take less than half of the page do not count: perhaps no more entries
follow them, and their page would keep the rest of its room free. Behind all cells the order is the ascending one, and before all of them
the descending one. -/
@[specialize] def orderAt (p : Page) (i count before behind : Nat) : m Order := do
  if i = count then return .ascending
  if i = 0 then return .descending
  let last ← slot p (i - 1)
  let next ← slot p i
  if last < next && capacity m ≤ 2 * before then
    if ← risesBefore p 6 (i - 1) last then return .ascending
  if capacity m ≤ 2 * behind then
    if ← risesFrom p (i + 1) next 6 (count - i - 1) then return .descending
  return .none

/-- Is there a cell with the number `i` in page `p`, and has the page below it room for `more` bytes? -/
@[specialize] def hasRoom (p : Page) (i more : Nat) : m Bool := do
  if i < (← short p 2) then
    let fill ← fill (← locate (← childAt p i))
    return fill + more ≤ capacity m
  else return false

/-- Gives the cell with the number `i` of page `p` another key, for which there is room. -/
@[specialize] def moveBound (p : Page) (i : Nat) (key : ByteArray) : m Unit := do
  let child ← childAt p i
  let _ ← removeCell p i
  addCell p i (childCell key child)

/-- If a key is behind all others of the leaf below the cell with the number `i` of page `p`, or before all of them, the leaf beside this
one on that side can get it as well: the bound between the two moves. The answer is that leaf, if there is one with room for a new cell of
`new` bytes. -/
@[specialize] def giveAway (p : Page) (i : Nat) (key : ByteArray) (new : Nat) : m (Option Nat) := do
  let l ← locate (← childAt p i)
  let count ← short l 2
  let place ← searchFrom l key 0 count
  if place.index = count then
    if ← hasRoom p (i + 1) new then
      let last ← keyAt l (count - 1)
      moveBound p (i + 1) (separator last key)
      return some (← childAt p (i + 1))
  else if place.index = 0 && 0 < i then
    if ← hasRoom p (i - 1) new then
      let first ← keyAt l 0
      moveBound p i (separator key first)
      return some (← childAt p (i - 1))
  return none

/-- Would a leaf be divided in vain for this order? It would if the next entries had no room beside those before them even then, and if
the new cell went to the other page with so little that this could be joined with the one beside it at once (`isJoinable`). All that
would be done again for the next entries. -/
@[specialize] def isInVain (p : Page) (i new before behind : Nat) (order : Order) : m Bool := do
  match order with
  | .ascending => if capacity m < before + new then hasRoom p (i + 1) (behind + new + capacity m / 4) else return false
  | .descending => if 0 < i && capacity m < behind + new then hasRoom p (i - 1) (before + new + capacity m / 4) else return false
  | .none => return false

/-- Divides the page below the cell with the number `i` of page `p`, which has room for another cell. The answer is the page in which the
key belongs then. If that is a leaf, it has room for a new cell of `new` bytes. A leaf is not divided if the one beside it can get the
key. -/
@[specialize] def divide (p : Page) (i level : Nat) (key : ByteArray) (new : Nat) : m Nat := do
  if level = 0 then
    if let some page ← giveAway p i key new then return page
  let left ← childAt p i
  let l ← locate left
  let cells ← load l
  let right ← allocate
  let r ← locate right
  if level = 0 then
    let place ← searchFrom l key 0 cells.size
    let before := fillOf cells 0 place.index
    let behind := fillOf cells place.index cells.size
    let order ← orderAt l place.index cells.size before behind
    let isInVain ← isInVain p i new before behind order
    let d := Division.of cells place.index new (capacity m) before behind (if isInVain then .none else order)
    let below := if d.cut = place.index && !d.toRight then key else keyOf cells[d.cut - 1]!
    let above := if d.cut = place.index && d.toRight then key else keyOf cells[d.cut]!
    store r 0 cells d.cut cells.size
    if d.cut < cells.size then store l 0 cells 0 d.cut
    addCell p (i + 1) (childCell (separator below above) right)
    return if d.toRight then right else left
  else
    let cut := middleOf cells (fillOf cells 0 cells.size)
    let above := keyOf cells[cut]!
    store r level cells cut cells.size
    store l level cells 0 cut
    addCell p (i + 1) (childCell above right)
    return if compare key above = .lt then left else right

/-- Gives the tree one more level: what its first page has moves to a page below it. -/
@[specialize] def raise (root : Nat) : m Unit := do
  let p ← locate root
  let level ← short p 0
  let below ← allocate
  let q ← locate below
  copyNode p q
  makeNode p (level + 1)
  insertCell p 0 (childCell .empty below)

/-- Goes down to the leaf for a key, and divides each page that has no room: a leaf for a new cell of `new` bytes, and other
pages for the largest cell that they can get. The first page here has this level, and room. The answer is whether one below it had none. -/
@[specialize] def makeRoomFrom (key : ByteArray) (new : Nat) : (level page : Nat) → m Bool
  | 0, _ => return false
  | level + 1, page => do
    let p ← locate page
    let count ← short p 2
    let place ← searchFrom p key 1 count
    let below ← childAt p (place.index - 1)
    let q ← locate below
    let fill ← fill q
    if fill + (if level = 0 then new else maxChildFill m) > capacity m then
      let below ← divide p (place.index - 1) level key new
      let _ ← makeRoomFrom key new level below
      return true
    else makeRoomFrom key new level below

/-- Makes room for a new cell of `new` bytes in the leaf for a key, which the tree does not have. This takes at most one page more
than the tree has levels, and one for each. The answer is whether a page had no room. -/
@[specialize] def makeRoom (root : Nat) (key : ByteArray) (new : Nat) : m Bool := do
  let p ← locate root
  let level ← short p 0
  let fill ← fill p
  if fill + (if level = 0 then new else maxChildFill m) > capacity m then
    raise root
    makeRoomFrom key new (level + 1) root
  else makeRoomFrom key new level root

/-! ## Pages are joined -/

/-- Joins the pages below the cells with the numbers `i` and `i + 1` of page `p`: the cells of the second one move to the
first, and the page is given back. They must have room there. -/
@[specialize] def join (p : Page) (i level : Nat) : m Unit := do
  let left ← childAt p i
  let right ← childAt p (i + 1)
  let l ← locate left
  let r ← locate right
  let cells ← load r
  -- The first key of a page above the leaves did not matter until now.
  let cells ← if level = 0 then pure cells else do
    let key ← keyAt p (i + 1)
    pure (cells.modify 0 (withKey key))
  makeWay l (fillOf cells 0 cells.size)
  let count ← short l 2
  let used ← short l 4
  let used ← append l cells cells.size 0 count used
  setShort l 2 (count + cells.size)
  setShort l 4 used
  let _ ← removeCell p (i + 1)
  release right right 1

/-- Can the pages below the cells with the numbers `i` and `i + 1` of page `p` be joined? They are if they take no more than three
quarters of a page together, so that the page is not divided again soon. So an empty leaf stays beside a full one, for entries that come
and go there. Above the leaves pages are also joined if there is nearly nothing in one of them, since a page that is alone below another
one cannot be joined. -/
@[specialize] def isJoinable (p : Page) (i level : Nat) : m Bool := do
  let left ← childAt p i
  let right ← childAt p (i + 1)
  let l ← locate left
  let r ← locate right
  let a ← fill l
  let b ← fill r
  let sum := a + b + if level = 0 then 0 else maxChildFill m
  return 4 * sum ≤ 3 * capacity m || 0 < level && min a b ≤ maxChildFill m && sum ≤ capacity m

/-- Joins the pages below the cells with the numbers `i` and `i + 1` of page `p`, if there are both and they can be joined. If they are
above the leaves, two of the pages below them have come together by this, and the same is done with those. -/
@[specialize] def joinAt (p : Page) (i level : Nat) : m Unit := do
  if i + 1 < (← short p 2) then
    if ← isJoinable p i level then
      let l ← locate (← childAt p i)
      let count ← short l 2
      join p i level
      match level with
      | 0 => return
      | level + 1 => joinAt l (count - 1) level

/-- Goes down to the leaf for a key, and joins each page on the way with those beside it, if they can be. If pages have just been divided,
the other part of one is beside it, and that may be joined with the next page. -/
@[specialize] def tidyFrom (key : ByteArray) (isDivided : Bool) : (level page : Nat) → m Unit
  | 0, _ => return
  | level + 1, page => do
    let p ← locate page
    let place ← searchFrom p key 1 (← short p 2)
    -- From the right to the left, since the numbers of the cells behind a joined page change. No number is below 0, so at the left end the
    -- first two pages are looked at again.
    if isDivided then joinAt p place.index level
    joinAt p (place.index - 1) level
    joinAt p (place.index - 2) level
    if isDivided then joinAt p (place.index - 3) level
    let place ← searchFrom p key 1 (← short p 2)
    let below ← childAt p (place.index - 1)
    tidyFrom key isDivided level below

/-- As long as there is a single page below the first one of a tree, what that has moves up. -/
@[specialize] def lower (root : Nat) : (level : Nat) → m Unit
  | 0 => return
  | level + 1 => do
    let p ← locate root
    let count ← short p 2
    if count = 1 then
      let below ← childAt p 0
      let q ← locate below
      copyNode q p
      release below below 1
      lower root level

/-- Has a page so much less than before that it can be worthwhile to look at the pages beside it, to join it with them? They cost more
than all the rest, so this is only so when another sixteenth of it is free below three quarters. -/
def isMuchLess (before after capacity : Nat) : Bool :=
  4 * after ≤ 3 * capacity && 16 * after / capacity < 16 * before / capacity

/-- Joins pages around the leaf for a key, if they can be. The tree has fewer levels then if there is a single page below its first one. -/
@[specialize] def joinAround (root : Nat) (key : ByteArray) (isDivided : Bool) : m Unit := do
  let first ← locate root
  let level ← short first 0
  tidyFrom key isDivided level root
  lower root level
  moved root

/-- After the leaf in which a key belongs has got smaller by `less` bytes: joins pages if that is worthwhile. -/
@[specialize] def tidy (root : Nat) (key : ByteArray) (p : Page) (less : Nat) : m Unit := do
  let after ← fill p
  if isMuchLess (after + less) after (capacity m) then joinAround root key false

/-! ## Insertion -/

/-- What an insertion did. -/
inductive Inserted where
  /-- Nothing, since the key is larger than `maxKeySize`. -/
  | keyTooLarge
  /-- Nothing, since there is not enough memory. -/
  | noMemory
  /-- There was no such key. -/
  | new
  /-- The key had another value. -/
  | replaced
  deriving DecidableEq

/-- Adds a number to the number of entries. -/
@[inline] def count (root new gone : Nat) : m Unit := do
  let p ← locate root
  let size ← word p 8
  setWord p 8 (size + new - gone)

/-- Removes the entry with the number `i` from a leaf, and gives back the pages of its value. The answer is the size of its cell. -/
@[specialize] def removeEntry (p : Page) (i : Nat) : m Nat := do
  let cell ← slot p i
  let key ← short p cell
  let value ← short p (cell + 2)
  if value = 65535 then releaseOutside p (cell + 4 + key)
  removeCell p i

/-- An insertion that needs other pages, or the pages of the value that the key had. First it is made certain that there are
enough, since nothing may have changed if there are not. -/
@[specialize] def insertWithPages (root : Nat) (key value : ByteArray) (p : Page) (place : Place) : m Inserted := do
  let first ← locate root
  let level ← short first 0
  let isLarge := isTooLarge m key.size value.size
  if level ≥ maxLevel then return .noMemory
  if ← reserve (level + 2 + if isLarge then piecesOf m value.size else 0) then
    let cell ← if isLarge then do
        let outside ← writeOutside value
        pure (entryCell key outside true)
      else pure (entryCell key value false)
    let old ← if place.isFound then removeEntry p (place.index - 1) else pure 0
    let isDivided ← makeRoom root key (wantedRoom m (cell.size + 2))
    let (p, new) ← find root key
    addCell p new.index cell
    unless place.isFound do count root 1 0
    moved root
    -- A page can have little in it then: a part of one that was divided, or the leaf if its new cell is smaller than the old one.
    if isDivided || cell.size < old then joinAround root key isDivided
    return if place.isFound then .replaced else .new
  else return .noMemory

/-- Gives a key a value. -/
@[specialize] def insert (root : Nat) (key value : ByteArray) : m Inserted := do
  if key.size > maxKeySize m then return .keyTooLarge
  let (p, place) ← find root key
  if isTooLarge m key.size value.size then return ← insertWithPages root key value p place
  if place.isFound then
    let old ← slot p (place.index - 1)
    let size ← short p (old + 2)
    if size = 65535 then return ← insertWithPages root key value p place
    if ← replaceCell p (place.index - 1) (entryCell key value false) then
      -- The entries stay where they are, so loops need not look for their places again, unless pages are joined.
      if value.size < size then tidy root key p (size - value.size)
      return .replaced
    insertWithPages root key value p place
  else
    let cell := entryCell key value false
    let count ← short p 2
    let used ← short p 4
    let garbage ← short p 6
    if 18 + 2 * count + used + cell.size ≤ pageSize m
        || 2 * count + (used - garbage) + wantedRoom m (cell.size + 2) ≤ capacity m then
      addCell p place.index cell
      StableTree.count root 1 0
      moved root
      return .new
    insertWithPages root key value p place

/-! ## Erasure -/

/-- Erases an entry. The answer is whether there was one. This needs no page, so it also works when memory is full. -/
@[specialize] def erase (root : Nat) (key : ByteArray) : m Bool := do
  let (p, place) ← find root key
  if place.isFound then
    let size ← removeEntry p (place.index - 1)
    count root 0 1
    moved root
    tidy root key p (size + 2)
    return true
  else return false

/-! ## Trees come and go -/

/-- Makes a tree without entries, if there is enough memory for it. -/
@[specialize] def create : m (Option Nat) := do
  if ← reserve 1 then
    let root ← allocate
    let p ← locate root
    makeNode p 0
    setWord p 8 0
    return some root
  else return none

/-- Erases all entries, in a time that does not depend on their number: the pages are taken apart later. The first page stays,
so its cells go to another one, for which `reserve` always leaves a page. -/
@[specialize] def clear (root : Nat) : m Unit := do
  let p ← locate root
  let page ← allocate
  let q ← locate page
  copyNode p q
  abandon page
  makeNode p 0
  setWord p 8 0
  moved root
  -- There is one page at least that can be taken again, so this does not need more memory.
  let _ ← reserve 0

/-- Gives back all pages of a tree, in the same way. It must not be used any more. -/
@[specialize] def drop (root : Nat) : m Unit := do
  abandon root
  moved root

/-! ## The store -/

/-- The first page of the tree with the names of the others. -/
def directory : Nat := 1

/-- The first eight bytes of a store. -/
def storeMark (m : Type → Type) [Memory m] : Nat := 0x01_4750434C + pageSize m * 2 ^ 40

/-- Makes a store in memory without pages, or opens the one that is there. The answer is an error if the memory has something
else, and nothing is changed then. -/
@[specialize] def openStore : m (Except String Unit) := do
  let size ← Memory.size
  if size = 0 then
    if ← grow growth then
      let store ← locate 0
      setWord store 0 (storeMark m)
      setWord store 8 1
      setWord store 16 0
      setWord store 24 0
      setWord store 32 0
      let _ ← create (m := m)
      return .ok ()
    else return .error "there is not enough stable memory"
  else
    let store ← locate 0
    let mark ← word store 0
    if mark = storeMark m then return .ok ()
    else if mark % 2 ^ 32 ≠ storeMark m % 2 ^ 32 then return .error "the memory has other contents than pages of trees"
    else return .error s!"the pages have the layout {mark / 2 ^ 32 % 2 ^ 8}, with {mark / 2 ^ 40} bytes each, and this program knows \
      the layout {storeMark m / 2 ^ 32 % 2 ^ 8} with {pageSize m} bytes"

end

end IC.StableTree

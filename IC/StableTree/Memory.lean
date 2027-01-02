/-!
The memory that search trees are in (IC/StableTree), as they see it.

It consists of pages. In a canister a page is a block of 64 KiB of stable memory, since that is what a message pays for:
80,000 instructions for the first byte that it reads in a block, and as many again for the first one that it changes.

The trees know nothing else of the memory. So the same code runs in a canister, where the instance is `BaseIO`'s
(IC/StableMap/Memory.lean), in tests with pages of 256 bytes, and in the proofs, which have a model of the memory.
-/

namespace IC.StableTree

/-- Where a page is, as `Memory.locate` says it. -/
abbrev Page := UInt64

/-- Memory that consists of pages. All numbers in it have their lowest byte first. -/
class Memory (m : Type → Type) where
  /-- The number of bytes in a page: from 256 to 65536. -/
  pageSize : Nat
  /-- The number of pages. -/
  size : m Nat
  /-- Adds pages. The answer is `false`, and nothing has changed, if there is no room for them. -/
  grow (pages : Nat) : m Bool
  /-- Finds the page with a number. All functions below get what this says, so that a page is only looked up once. -/
  locate (number : Nat) : m Page
  /-- Two bytes of a page, as a number. -/
  short (page : Page) (offset : Nat) : m Nat
  setShort (page : Page) (offset n : Nat) : m Unit
  /-- Eight bytes of a page, as a number. -/
  word (page : Page) (offset : Nat) : m Nat
  setWord (page : Page) (offset n : Nat) : m Unit
  read (page : Page) (offset size : Nat) : m ByteArray
  /-- Writes `size` bytes of `data`, from the one with the number `start` on. -/
  write (page : Page) (offset : Nat) (data : ByteArray) (start size : Nat) : m Unit
  /-- Copies bytes to another place in the same page, which may overlap the first one. -/
  move (page : Page) (source target size : Nat) : m Unit
  /-- Compares the key of a cell (IC/StableTree/Node.lean) with another key. The two bytes at `slot` say where the cell begins. There
  the first two bytes are the size of its key, which begins four bytes behind them. -/
  compareKey (page : Page) (slot : Nat) (key : ByteArray) : m Ordering
  /-- How often the entries of the tree with this first page have got other places. A loop over the tree remembers it. This
  is in the heap: it only matters while something runs. -/
  moves (root : Nat) : m Nat
  moved (root : Nat) : m Unit

/-! ## Numbers in arrays of bytes -/

@[inline] def pushShort (bytes : ByteArray) (n : Nat) : ByteArray := (bytes.push n.toUInt8).push (n / 256).toUInt8

def pushWord (bytes : ByteArray) (n : Nat) : ByteArray :=
  pushShort (pushShort (pushShort (pushShort bytes n) (n / 65536)) (n / 65536 / 65536)) (n / 65536 / 65536 / 65536)

/-- The number in the first two bytes. -/
@[inline] def shortOf (bytes : ByteArray) : Nat := bytes[0]!.toNat + 256 * bytes[1]!.toNat

end IC.StableTree

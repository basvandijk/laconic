import IC.Stable
import IC.StableTree.Range

/-!
Stable memory as the memory of search trees (IC/StableTree): region 253, whose blocks of 64 KiB are the pages.

What is known here about the region is in the heap. If stable memory goes back to an earlier state, after a trap or a query, or by a
snapshot, the heap does, too.
-/

namespace IC.Stable

open StableTree (Page Cursor Range Inserted)

/-- Where the region is: its `Region.table`. -/
private initialize table : IO.Ref ByteArray ← IO.mkRef .empty
/-- The number of its pages. -/
private initialize pages : IO.Ref Nat ← IO.mkRef 0
/-- `IC.StableTree.Memory.moves` for all trees. Two of them can have the same number here; then loops look for their places more often. -/
private initialize moves : IO.Ref (Array Nat) ← IO.mkRef (.replicate 64 0)

/-- Learns where the region is, at the start of the program and when the region has grown. -/
def findStore : Read Unit := do
  table.set (← storeRegion.table)
  pages.set ((← storeRegion.size) / pageSize)

/-- A number of two bytes in the table. -/
@[inline] private def entry (table : ByteArray) (i : Nat) : Nat := table[2 * i]!.toNat + 256 * table[2 * i + 1]!.toNat

/-- The address of a page of the region. -/
private def addressOf (table : ByteArray) (page : Nat) : Page :=
  let bucketPages := entry table 0
  (1 + entry table (1 + page / bucketPages) * bucketPages + page % bucketPages).toUInt64 <<< 16

@[extern "lasm_ic0_stable_get16"] private opaque get16 (offset : UInt64) : BaseIO UInt16
@[extern "lasm_ic0_stable_set16"] private opaque set16 (offset : UInt64) (n : UInt16) : BaseIO Unit
@[extern "lasm_ic0_stable_get64"] private opaque get64 (offset : UInt64) : BaseIO UInt64
@[extern "lasm_ic0_stable_set64"] private opaque set64 (offset n : UInt64) : BaseIO Unit
@[extern "lasm_ic0_stable_move"] private opaque move (source target size : UInt64) : BaseIO Unit
@[extern "lasm_ic0_stable_compare_key"] private opaque compareKey (page slot : UInt64) (key : @& ByteArray) : BaseIO Ordering

-- Not a constant, but a function: a constant is made at the start of each program that imports this, and a native one, such as a test, does
-- not have the functions of the system.
instance [Monad BaseIO] : StableTree.Memory BaseIO where
  pageSize := 65536
  size := pages.get
  grow n := do
    let .ok true ← (storeRegion.grow n).toBaseIO | return false
    let .ok () ← findStore.toBaseIO | return false
    return true
  locate number := return addressOf (← table.get) number
  short page offset := return (← get16 (page + offset.toUInt64)).toNat
  setShort page offset n := set16 (page + offset.toUInt64) n.toUInt16
  word page offset := return (← get64 (page + offset.toUInt64)).toNat
  setWord page offset n := set64 (page + offset.toUInt64) n.toUInt64
  read page offset size := System.stableRead (page + offset.toUInt64) size.toUInt64
  write page offset data start size := System.stableWrite (page + offset.toUInt64) data start.toUInt64 size.toUInt64
  move page source target size := move (page + source.toUInt64) (page + target.toUInt64) size.toUInt64
  compareKey page slot key := compareKey page (page + slot.toUInt64) key
  moves root := return (← moves.get)[root % 64]!
  moved root := moves.modify (·.modify (root % 64) (· + 1))

/-! ## The operations of trees, compiled once -/

def treeGet? (root : Nat) (key : ByteArray) : BaseIO (Option ByteArray) := StableTree.get? root key
def treeContains (root : Nat) (key : ByteArray) : BaseIO Bool := StableTree.contains root key
def treeInsert (root : Nat) (key value : ByteArray) : BaseIO Inserted := StableTree.insert root key value
def treeErase (root : Nat) (key : ByteArray) : BaseIO Bool := StableTree.erase root key
def treeSize (root : Nat) : BaseIO Nat := StableTree.size root
def treeClear (root : Nat) : BaseIO Unit := StableTree.clear root
def treeDrop (root : Nat) : BaseIO Unit := StableTree.drop root
def treeCreate : BaseIO (Option Nat) := StableTree.create
def treeBegin (r : Range) : BaseIO Cursor := r.begin
def treeNext (r : Range) (c : Cursor) : BaseIO Cursor := r.next c
def treeOpenStore : BaseIO (Except String Unit) := StableTree.openStore

end IC.Stable

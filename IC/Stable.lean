import IC.Execution

/-!
Stable memory: up to 500 GiB of bytes that stay when the canister is upgraded.

It is divided into regions, which grow independently of each other. The CDK keeps `stable state`
in one of them (`IC.StableMap`), and in another one the canister's `state` during an upgrade
(`IC.State`). The others are the canister's own.

The division is that of the `MemoryManager` of the Rust library `ic-stable-structures`, so a
region is what that calls a memory, and a canister can be upgraded from Rust to Lean and
keep the data in them. (The library's collections in the regions have layouts of their own.)

- Page 0: "MGR", version 1, the number of allocated buckets (2 bytes), the pages of a
  bucket (2 bytes), 32 reserved bytes, the pages of each of 255 regions (8 bytes each),
  and which region has which of 32768 buckets (1 byte each).
- From page 1: the buckets.
-/

namespace IC

/-- A part of stable memory: `region 0` to `region 252`. Two more, 253 and 254, belong to the library. -/
structure Region where
  private mk ::
  private id : UInt8
  deriving DecidableEq

/-- The region with this number. The same number is the same region in every version of the
canister. -/
def region (n : Nat) (_free : n < 253 := by first
  | decide
  | fail "a program has the regions 0 to 252: the library keeps its own data in 253 and 254") : Region := ⟨n.toUInt8⟩

namespace Stable

/-- The region in which the canister's state is during an upgrade. -/
def stateRegion : Region := ⟨254⟩

/-- The region of what is in `stable state`. -/
def storeRegion : Region := ⟨253⟩

def pageSize : Nat := 65536
/-- All pages that the system has for a canister: 500 GiB. -/
private def maxPages : Nat := 500 * 16384
private def regions : Nat := 255
private def bucketNumbers : Nat := 32768
private def sizesAt : Nat := 40
private def bucketsAt : Nat := sizesAt + 8 * regions

/-- Page 0 of stable memory. -/
private structure Layout where
  /-- The number of pages in a bucket. -/
  bucketPages : Nat := 128
  /-- The number of buckets that belong to regions. -/
  allocated : Nat := 0
  /-- The pages of each region. -/
  sizes : Array Nat := .replicate regions 0
  /-- The buckets of each region, by their numbers. -/
  buckets : Array (Array Nat) := .replicate regions #[]

/-- How many parts of size `n` it takes to hold `m`. -/
private def partsFor (m n : Nat) : Nat := (m + n - 1) / n

/-- How many buckets there can be: page 0 has room for so many, and the system does not have more pages. -/
private def Layout.maxBuckets (l : Layout) : Nat := min bucketNumbers ((maxPages - 1) / l.bucketPages)

/-- So many buckets are only for `stateRegion`: 4 GiB, as much as a heap with 32-bit addresses has, but never more than a quarter of all. No region
ever gives a bucket back. So if the others could take all of them, there could come a time when no upgrade can save the `state` any more. -/
private def Layout.bucketsForState (l : Layout) : Nat := min (partsFor 65536 l.bucketPages) (l.maxBuckets / 4)

private def number (bytes : ByteArray) (start size : Nat) : Nat :=
  size.fold (fun i _ n => n + bytes[start + i]!.toNat * 256 ^ i) 0

/-- Adds a number with `size` bytes, the lowest one first. -/
private def numberBytes (n size : Nat) (bytes : ByteArray := .empty) : ByteArray :=
  match size with
  | 0 => bytes
  | size + 1 => numberBytes (n / 256) size (bytes.push n.toUInt8)

private def Layout.read? : BaseIO (Option Layout) := do
  let page ← System.stableRead 0 pageSize.toUInt64
  if page.extract 0 4 != System.regionsMagic then return none
  let allocated := number page 4 2
  let mut buckets : Array (Array Nat) := .replicate regions #[]
  for i in [0:allocated] do
    buckets := buckets.modify page[bucketsAt + i]!.toNat (·.push i)
  return some {
    bucketPages := number page 6 2, allocated, buckets
    sizes := (Array.range regions).map fun i => number page (sizesAt + 8 * i) 8 }

private def write (offset : Nat) (data : ByteArray) : BaseIO Unit :=
  System.stableWrite offset.toUInt64 data 0 data.size.toUInt64

/-- Writes page 0 when there are no regions yet. -/
private def begin (l : Layout) : BaseIO Unit := do
  write 0 (System.regionsMagic ++ numberBytes 0 2 ++ numberBytes l.bucketPages 2)
  write bucketsAt ⟨.replicate bucketNumbers 255⟩

/-- What is known of page 0, which only this module writes. -/
private initialize known : IO.Ref (Option Layout) ← IO.mkRef none

/-- Page 0, or `none` if stable memory has other contents than regions. -/
private def layout? : Read (Option Layout) := do
  if let some l ← known.get then return some l
  -- This is not known for later: the canister may write to stable memory without this module.
  if (← System.stableSize) == 0 then return some {}
  let l? ← Layout.read?
  known.set l?
  return l?

private def otherContents : String := "stable memory has contents that are not divided into regions, so regions cannot be used"

private def layout : Read Layout := do
  let some l ← layout? | fail otherContents
  return l

/-- Can there be regions? Not if page 0 of stable memory has other contents: those of an earlier version of
the canister, or what the canister has written with the functions of `IC.System`. -/
def canHaveRegions : Read Bool := return (← layout?).isSome

end Stable

namespace Region
open Stable

/-- The size of the region in bytes, which is a multiple of 64 KiB. -/
def size (r : Region) : Read Nat := return (← layout).sizes[r.id.toNat]! * pageSize

/-- Makes the region larger by `pages` of 64 KiB. The answer is `false`, and nothing has changed, if
there is not so much stable memory: all regions together can have 252 GiB, and an upgrade has 4 GiB more
for the `state`. (If Rust has made the regions, with buckets of another size than 8 MiB, it can be another
part of the system's 500 GiB.)

The new pages have zeros, unless a version in Rust has used stable memory in another way before it had regions.
Then the regions take the pages that are there already, with what is in them, as the `MemoryManager` does.

If the canister does not have the cycles to pay for it, the message traps. So all that it did is
undone, and `try … catch` does not catch this. -/
def grow (r : Region) (pages : Nat) : Write Bool := do
  let old ← layout
  let id := r.id.toNat
  let size := old.sizes[id]! + pages
  let needed := partsFor size old.bucketPages - old.buckets[id]!.size
  let allocated := old.allocated + needed
  let kept := if r = stateRegion then 0 else old.bucketsForState - old.buckets[stateRegion.id.toNat]!.size
  if needed > 0 && allocated + kept > old.maxBuckets then return false
  let real ← System.stableSize
  let realNeeded := 1 + allocated * old.bucketPages
  if real.toNat < realNeeded then
    if (← System.stableGrowUnchecked (realNeeded.toUInt64 - real)) == 0xFFFFFFFFFFFFFFFF then return false
  if real == 0 then begin old
  if needed > 0 then
    write (bucketsAt + old.allocated) ⟨.replicate needed r.id⟩
    write 4 (numberBytes allocated 2)
  write (sizesAt + 8 * id) (numberBytes size 8)
  known.set <| some { old with
    allocated
    sizes := old.sizes.set! id size
    buckets := old.buckets.modify id (needed.fold (fun i _ bs => bs.push (old.allocated + i))) }
  return true

/-- Where the region is in stable memory: the number of pages in a bucket, and then the numbers of its buckets, with two bytes each.
Who has this need not ask again before each access, as `read` and `write` do. Only `grow` adds others. -/
def table (r : Region) : Read ByteArray := do
  let l ← layout
  return l.buckets[r.id.toNat]!.foldl (fun bytes bucket => numberBytes bucket 2 bytes) (numberBytes l.bucketPages 2)

/-- Runs `f` for the pieces of stable memory that the bytes from `offset` are in, giving it the
address of each, its position in the whole, and its size. -/
private partial def forPieces (l : Layout) (r : Region) (offset size : Nat) (f : (address position size : Nat) → BaseIO Unit) :
    BaseIO Unit := go 0
where
  go (position : Nat) : BaseIO Unit := do
    if position ≥ size then return
    let bucketSize := l.bucketPages * pageSize
    let at_ := offset + position
    let piece := min (size - position) (bucketSize - at_ % bucketSize)
    let bucket := l.buckets[r.id.toNat]![at_ / bucketSize]!
    f (pageSize + bucket * bucketSize + at_ % bucketSize) position piece
    go (position + piece)

/-- Reads `size` bytes from `offset`, or throws if that is not in the region. -/
def read (r : Region) (offset size : Nat) : Read ByteArray := do
  let l ← layout
  if offset + size > l.sizes[r.id.toNat]! * pageSize then
    fail s!"reading {size} bytes at {offset} goes beyond the end of region {r.id}"
  let result ← IO.mkRef ByteArray.empty
  forPieces l r offset size fun address _ size => do
    let piece ← System.stableRead address.toUInt64 size.toUInt64
    result.modify fun bytes => if bytes.isEmpty then piece else bytes ++ piece
  result.get

/-- Writes `data` at `offset`. The region grows if it has to, as with `grow`, and this throws if there
is not enough stable memory. -/
def write (r : Region) (offset : Nat) (data : ByteArray) : Write Unit := do
  let missing := partsFor (offset + data.size) pageSize - (← r.size) / pageSize
  if missing > 0 then
    unless ← r.grow missing do fail s!"there is not enough stable memory for region {r.id}"
  forPieces (← layout) r offset data.size fun address position size =>
    System.stableWrite address.toUInt64 data position.toUInt64 size.toUInt64

end Region

namespace Stable

/-- Sees to it that a region of the library is empty, or begins with `start`. An earlier version of the canister may have something else there,
since in Rust all regions are free for programs. When that is not needed any more, that version cannot make the region empty, since none ever
gets smaller. So it writes `unused` to the start. The pages that the region gets after this have their old bytes, and not zeros. -/
def claim (r : Region) (start : ByteArray) (what : String) : Write Unit := do
  if (← r.size) == 0 then return
  let contents ← r.read 0 16
  if contents.extract 0 start.size == start then return
  unless contents.extract 0 6 == "unused".toUTF8 do
    let name := if r = storeRegion then "storeRegion" else "stateRegion"
    fail s!"Laconic keeps {what} in region {r.id} of stable memory (`IC.Stable.{name}`), which is the memory with the `MemoryId` {r.id} in Rust. It has \
      other contents. Before this upgrade, another version of the canister has to copy them to another region, and then to write the text `unused` \
      to the start of this one"
  let l ← layout
  write (sizesAt + 8 * r.id.toNat) (numberBytes 0 8)
  known.set <| some { l with sizes := l.sizes.set! r.id.toNat 0 }

/-- How the store of the `stable state` begins (`IC.StableTree.Store`). -/
def storeMagic : ByteArray := "LCPG".toUTF8

/-- Has any version had a `stable state`? -/
def hasStore : Read Bool := do
  unless ← canHaveRegions do return false
  return (← storeRegion.size) != 0

/-- Has the version of the canister that runs, or the one before, a `stable state`? Their directory (`IC.StableMap.Directory`) has an entry for
each. It is a tree whose first page is the second one of the store, with the number of the entries in its bytes 8 to 15. -/
def hasStructures : Read Bool := do
  unless ← hasStore do return false
  if (← storeRegion.read 0 4) != storeMagic then return false
  return (← storeRegion.read (pageSize + 8) 8) != ⟨.replicate 8 0⟩

/-- The start of a version without any `stable state`. It does not contain the code to read one. -/
def startWithout : Init Unit := do
  if ← hasStructures then
    fail "the old version has a `stable state`, and the new one has none. Declare `former stable \"name\" state old : T` for each, with the name and \
      the type T that it had. Then a `@[post_upgrade]` function can copy the entries. Without the type they are dropped"

end Stable

end IC

import IC
open IC

/-! A heap that grows to its limit: 4 GiB, or more with 64-bit addresses. -/

/-- Messages, each in an array that has room for 64 MiB. That fills the heap at little cost. -/
transient state chunks : Array ByteArray := #[]

private def message (i : Nat) : ByteArray := encodeCandid s!"this is chunk {i}"

/-- Adds chunks, and says how many there are. -/
@[update] def grow (count : Nat) : Update Nat := do
  for _ in [0:count] do
    chunks.modify fun all => all.push (ByteArray.emptyWithCapacity (64 * 1024 * 1024) ++ message all.size)
  return (← chunks.get).size

/-- Keeps so many arrays that have room for `size` bytes, in the place of all chunks. -/
@[update] def keep (count size : Nat) : Update Unit := do
  chunks.set #[]
  chunks.set <| (Array.range count).map fun i => (ByteArray.emptyWithCapacity size).push i.toUInt8

/-- Does every chunk still have its message? -/
@[query] def areIntact : Read Bool := do
  let all ← chunks.get
  return (Array.range all.size).all fun i => all[i]! == message i

private unsafe def addressUnsafe (bytes : ByteArray) : Nat := (ptrAddrUnsafe bytes).toNat
/-- Where an array is in the heap. -/
@[implemented_by addressUnsafe] private opaque address (bytes : ByteArray) : Nat

/-- The chunk with the highest address, and the address. -/
@[query] def highest : Read (Nat × Nat) := do
  let addresses := (← chunks.get).map address
  let top := addresses.foldl max 0
  return (addresses.idxOf top, top)

/-- So many bytes, which come out of the heap where there is room for them. -/
@[query] def pattern (size : Nat) : Query ByteArray := do
  let mut bytes := "some bytes, again and again ".toUTF8
  while bytes.size < size do bytes := bytes ++ bytes
  return bytes.extract 0 size

/-- Are these the bytes of `pattern`? They come into the heap where there is room for them. -/
@[update] def isPattern (bytes : ByteArray) : Update Bool := return bytes == (← pattern bytes.size)

@[query] def echo (text : String) : Query String := return text

/-- The system reads the message where it is, and sends it to this canister, which sends it back. -/
@[update] def send (i : Nat) : Update Bool := do
  return (← await (Call.raw (← canisterSelf) "echo" (← chunks.get)[i]!)) == message i

/-- The system reads the message where it is, and writes it to where there is room for another 64 MiB. That
address is the result, if the message is there. -/
@[update] def store (i : Nat) : Update (Option Nat) := do
  let chunk := (← chunks.get)[i]!
  discard <| System.stableGrow 1024
  System.stableWrite 0 chunk 0 chunk.size.toUInt64
  let copy ← System.stableRead 0 (64 * 1024 * 1024)
  return if copy.extract 0 chunk.size == message i then some (address copy) else none

open Stable in
/-- Looks for a key in a tree that has only the key "alice". It has `size` bytes: those of "alice", and then zeros. -/
@[update] def findsKey (size : Nat) : Update Bool := do
  unless ← (region 0).grow 1 do fail "no stable memory"
  (region 0).write 0 "alice".toUTF8
  let .ok _ ← treeOpenStore | fail "no store"
  let some tree ← treeCreate | fail "no tree"
  discard <| treeInsert tree "alice".toUTF8 .empty
  treeContains tree (← System.stableRead pageSize.toUInt64 size.toUInt64)

export_canister

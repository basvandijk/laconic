/-
The operations of maps, sets and arrays in stable memory. The canister checks them itself.
-/
import IC.Test
import Tests.Upgrading
open IC IC.Test

import_canister Operations from StableOperations
import_canister None from OwnMemory

/-- The canister traps if one of its comparisons fails. -/
def passes (call : Call Unit) : TestM Unit := do check (← call) == ()

test "all operations" do
  let c ← deploy Operations
  for seed in [1:5] do
    passes (c.ranges seed)
    passes (c.entries seed 400)
  passes c.loops
  passes c.beginnings
  passes c.sets
  passes c.moves
  passes c.arrays
  upgrade c
  passes c.arrays

test "loops that wait while other messages change what they go through" do
  let c ← deploy Operations
  for seed in [1:9] do passes (c.loopsThatWait seed)

test "structures in pages that were there before the regions" do
  -- A program in Rust can leave pages behind its regions. They are taken as they are, so nothing may rely on zeros in a new page. Region 253 begins
  -- with a part that the last version there did not need any more.
  let before ← deploy None
  let memory := repeated ⟨#[255]⟩ (1000 * pageSize)
  setStableMemory before (withPiece (withPiece memory 0 (pageOfRegions 7 [0, 253, 1])) ((1 + 7) * pageSize) "unused".toUTF8)
  let c ← upgradeTo Operations before
  check (← c.lookUp "ann") == args(#[], 0)
  passes (c.entries 1 400)
  passes c.moves
  passes c.arrays
  -- These are values of 200,000 bytes, for which the region has to grow. The second time, the pages of the first ones are used again.
  for _ in [0:2] do discard c.costs
  c.put "ann" 1 5
  upgrade c
  -- With the 100 entries that `moves` has left.
  check (← c.lookUp "ann") == args(#[5], 101)
  passes c.arrays
  let after ← stableMemory c
  check after.size == memory.size
  -- The pages of the regions 0 and 1 are as they were.
  for page in [1, 7, 15, 21] do
    check after.extract (page * pageSize) ((page + 1) * pageSize) == repeated ⟨#[255]⟩ pageSize

test "functions that go through many entries take no stack for each of them" do
  let c ← deploy Operations
  for i in [0:4] do c.fill (30_000 * i) 30_000
  passes (c.large 120_000)
  passes c.clearLarge

test "who needs only the keys does not pay for the values" do
  let c ← deploy Operations
  let (keys, withValue) ← c.costs
  IO.println s!"a key takes {keys} instructions, and with its value of 200,000 bytes {withValue}"
  check keys.all (· < 20_000)
  check withValue > 200_000

test "keys that are much longer than those of a map" do
  let c ← deploy Operations
  passes (c.longKeys 1_000_000)

test "values that are nested too deeply" do
  let c ← deploy Operations
  passes c.deepValues

test "an upgrade without the hook of the old version" do
  let c ← deploy Operations
  c.put "ann" 1 5
  -- There is nothing that it would have to save.
  upgrade c (options := skipping)
  check (← c.lookUp "ann") == args(#[5], 1)

test "a former structure that is not there" do
  let c ← deploy Operations
  expectReject "this `stable state` is not there, so nothing can be written to it: a `former stable state` is there only during the upgrade from a \
    version that had it" c.putToGone

test "a query reads" do
  let c ← deploy Operations
  c.put "ann" 1 5
  c.put "ann" 0 7
  c.put "bob" 0 9
  check (← c.lookUp "ann") == args(#[7, 5], 3)
  check (← c.lookUp "eve") == args(#[], 3)

test "a version without any structure" do
  let c ← deploy Operations
  c.put "ann" 1 5
  -- Neither of them has a `state`, so nothing else can be missing.
  expectReject "the old version has a `stable state`, and the new one has none" do upgradeTo None c
  check (← c.lookUp "ann") == args(#[5], 1)

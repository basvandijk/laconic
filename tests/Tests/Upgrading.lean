/-
What tests of upgrades have in common: skipped hooks, and stable memory that no version of the canister has written.
-/
import IC.Test
open IC IC.Test

/-- An upgrade without the `pre_upgrade` hook of the old version, so that it does not save its `state`. -/
def skipping : Option Management.UpgradeOptions := some { skip_pre_upgrade := some true }

/-! ## Stable memory -/

/-- The size of a page. -/
def pageSize := 65536

/-- So many bytes: these again and again. -/
def repeated (piece : ByteArray) (size : Nat) : ByteArray := Id.run do
  let mut bytes := piece
  while bytes.size < size do bytes := bytes ++ bytes
  return bytes.extract 0 size

/-- `memory` with `piece` at `offset`. -/
def withPiece (memory : ByteArray) (offset : Nat) (piece : ByteArray) : ByteArray := piece.copySlice 0 memory offset piece.size

/-- A number in so many bytes, as it is in the memory of a canister. -/
def littleEndian (size n : Nat) : ByteArray := ⟨(Array.range size).map fun i => (n >>> (8 * i)).toUInt8⟩

/-- Page 0 of stable memory as Rust's `MemoryManager` writes it: whose each bucket is, if they have so many pages. -/
def pageOfRegions (pages : Nat) (buckets : List Nat) : ByteArray :=
  let sizes := (List.range 255).map fun region => littleEndian 8 (pages * buckets.count region)
  let start := "MGR\x01".toUTF8 ++ littleEndian 2 buckets.length ++ littleEndian 2 pages ++ repeated ⟨#[0]⟩ 32 ++ sizes.foldl (· ++ ·) .empty
  withPiece (repeated ⟨#[255]⟩ pageSize) 0 (start ++ ⟨(buckets.map (·.toUInt8)).toArray⟩)

/-- Gives a canister another stable memory in place of the one that it has. -/
def setStableMemory (canister : Principal) (memory : ByteArray) : TestM Unit := do
  let pic ← replica
  let response ← pic.server.request "POST" "/blobstore" memory
  unless response.status == 200 do fail s!"PocketIC does not take this memory: {response.text}"
  -- This is the hash of the memory, with two digits for each byte.
  let digits := response.text.toList.filterMap fun c => "0123456789abcdef".toList.idxOf? c
  let id := (List.range 32).map fun i => (16 * digits[2 * i]! + digits[2 * i + 1]!).toUInt8
  discard <| pic.post "/update/set_stable_memory" (.mkObj
    [("canister_id", Base64.encode canister.bytes), ("blob_id", Base64.encode ⟨id.toArray⟩)])

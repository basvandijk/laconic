/-
What the system calls a canister for besides its methods, what a canister can ask of it, and stable memory.
-/
import IC.Test
import IC.Test.Certified
open IC IC.Test

import_canister System from System
import_canister GlobalTimer from GlobalTimer

def make (settings : Management.CanisterSettings := {}) : TestM System :=
  deploy System ("x", some 5) (settings := settings)

test "the hooks of installation and upgrade run in their order" do
  let c ← make
  let init := #["init x (some 5) for a controller", "second init"]
  check (← c.getLog) == init
  upgrade c (some ("y", none))
  -- canister_init does not run in an upgrade, and post_upgrade has the arguments' first part.
  check (← c.getLog) == init ++ #["pre_upgrade", "post_upgrade y"]

test "heartbeat" do
  let c ← make
  let before ← c.getBeats
  tick 5
  check (← c.getBeats) ≥ before + 4

test "inspect_message decides about messages of users" do
  let c ← make
  check (← c.secret 42) == 42
  expectFailure "CanisterRejectedMessage" (c.secret 41)

test "low memory" do
  let c ← make { wasm_memory_limit := some (100 * 2 ^ 20), wasm_memory_threshold := some (60 * 2 ^ 20) }
  c.fill 10
  tick 2
  check !(← c.getLog).contains "low"
  c.fill 40
  tick 3
  check (← c.getLog).count "low" == 1
  expectFailure "memory" (c.fill 80)
  check (← c.getLog).size == 3

test "what a canister knows of itself and its caller" do
  let c ← make {
    environment_variables := some #[{ name := "ONE", value := "1" }, { name := "EMPTY", value := "" }], controllers := some #[developer, .anonymous, user "1"] }
  let subnets := (← replica).subnets.map (·.id)
  for (info, replicated) in [(← c.queryInfo, false), (← c.updateInfo, true)] do
    check toString info.caller == "2vxsx-fae"
    check info.self == c
    check subnets.contains info.subnet
    check info.isController
    check info.time > 1_600_000_000_000_000_000
    check info.balance > info.liquid && info.liquid > 0
    check info.status == "IC.CanisterStatus.running"
    check info.replicated == replicated
    check info.variables.qsort (·.1 < ·.1) == #[("EMPTY", some ""), ("ONE", some "1")]
    check (info.noVariable, info.deadline) == (none, none)
  check !(← as (user "2") c.queryInfo).isController
  check (← as (user "1") c.queryInfo).isController
  -- A number that grows with each change of the canister.
  let version := (← c.queryInfo).version
  upgrade c (some ("y", none))
  check (← c.queryInfo).version > version

test "what a caller has attached to a message" do
  let c ← make
  let info := hex! "010203"
  check (← c.attached) == args(.managementCanister, .empty)
  check (← as (user "1") c.attached (info := some { signer := c, info })) == args(c, info)

test "the system's timer, without the library's timers" do
  let c ← deploy GlobalTimer
  let now ← time
  let first := (now + seconds 1000).toUInt64
  check (← c.wakeMe first) == 0
  tick 3
  check (← c.getRung) == 0
  check (← c.wakeMe (now + seconds 2000).toUInt64) == first
  wait (seconds 1500) (rounds := 3)
  check (← c.getRung) == 0
  wait (seconds 600) (rounds := 3)
  check (← c.getRung) == 1

test "guards" do
  let c ← make { controllers := some #[developer, .anonymous] }
  for controller in [developer, .anonymous] do check (← as controller c.forController) == "welcome"
  expectFailure "only a controller" (as (user "1") c.forController)
  check (← as (user "1") c.forSigned) == "welcome"
  expectFailure "anonymous" c.forSigned

test "a method with an odd name" do
  let c ← make
  check (← c.«a méthod, "quoted"» 1) == 2

test "certified data" do
  let c ← make
  let data : ByteArray := ⟨.replicate 32 7⟩
  c.certify data
  tick
  let some certificate ← c.certificate | fail "there is no certificate"
  let certificate ← Certificate.verify certificate (← Certificate.publicKey (← c.getRootKey)) c (← time)
  check (← certificate.get ["canister".toUTF8, c.canister.bytes, "certified_data".toUTF8]) == data
  expectFailure "at most 32 bytes" (c.certify ⟨.replicate 33 0⟩)
  check (← c.getRootKey) == (← rootKey)

test "cycles can be burnt" do
  let c ← make
  check (← c.burn (10 ^ 9)) == (10 ^ 9, 10 ^ 9)

test "what is printed is in the log" do
  let c ← make
  c.prints
  check (← logs c) == #["print", "println", "in parts", "eprintln", "stdout", "two\nlines"]

test "what a canister cannot do fails" do
  let c ← make
  let messages ← c.impossible
  check messages.size == 3
  for message in messages do check message.contains "not available to a canister"
  expectFailure "a canister cannot wait" c.sleeps
  expectFailure "exit(0)" c.exits
  check (← c.tasks) == 285

test "recursion" do
  let c ← make
  check (← c.deep 10_000) == 10_000
  expectReject "stack overflow" (c.deep 100_000_000)
  check (← c.deep 1) == 1

test "instructions are counted" do
  let (now, all) ← (← make).instructions
  check now > 1000 && now < 10_000_000 && all ≥ now

/-! ## Stable memory -/

def pageSize := 65536
def bucket := 128 * pageSize
def bytes (n seed : Nat) : ByteArray := ⟨(Array.range n).map fun i => (i * 31 + seed).toUInt8⟩

test "regions of stable memory grow and keep what is in them" do
  let c ← make
  check (← c.regionSize 0) == 0
  expectFailure "beyond the end" (c.readRegion 0 0 1)
  check (← c.readRegion 0 0 0) == .empty
  c.writeRegion 0 10 (bytes 100 1)
  c.writeRegion 1 0 (bytes 100 2)
  check (← c.regionSize 0) == pageSize
  -- Across the end of a bucket, whose successor lies behind the bucket of region 1.
  c.writeRegion 0 (bucket - 50) (bytes 100 3)
  c.writeRegion 253 (3 * bucket - 7) (bytes 1000 4)
  check (← c.growRegion 1 200)
  check (← c.regionSize 1) == 201 * pageSize
  let checkAll : TestM Unit := do
    check (← c.readRegion 0 10 100) == bytes 100 1
    check (← c.readRegion 1 0 100) == bytes 100 2
    check (← c.readRegion 0 (bucket - 50) 100) == bytes 100 3
    check (← c.readRegion 253 (3 * bucket - 7) 1000) == bytes 1000 4
    check (← c.readRegion 1 (201 * pageSize - 5) 5) == ⟨.replicate 5 0⟩
    expectFailure "beyond the end" (c.readRegion 1 (201 * pageSize - 5) 6)
  checkAll
  upgrade c (some ("y", none))
  checkAll

test "a region that ends with its bucket" do
  let c ← make
  check (← c.growRegion 0 128)
  c.writeRegion 0 (bucket - 5) (bytes 5 5)
  check (← c.readRegion 0 (bucket - 5) 5) == bytes 5 5
  check (← c.regionSize 0) == bucket

test "the regions are those of ic-stable-structures" do
  let c ← make
  c.writeRegion 1 0 (bytes 100 5)
  c.writeRegion 0 bucket (bytes 100 6)
  c.writeRegion 1 bucket (bytes 100 7)
  let memory ← stableMemory c
  let read (start size : Nat) := memory.extract start (start + size)
  let number (start size : Nat) := (read start size).data.foldr (fun byte rest => byte.toNat + 256 * rest) 0
  -- As its MemoryManager reads them: header, sizes of the memories in pages, and whose bucket is which.
  check read 0 4 == "MGR\x01".toUTF8
  check (number 4 2, number 6 2) == (5, 128)
  check [0, 1, 2, 254].map (fun i => number (40 + 8 * i) 8) == [129, 129, 0, 1]
  check read (40 + 8 * 255) 6 == hex! "fe01000001ff"
  -- The first bucket is for the canister's `state`. It has had the names of its variables since the installation.
  check read pageSize 8 == "icstate\x02".toUTF8
  for (n, seed) in [(1, 5), (3, 6), (4, 7)] do check read (pageSize + n * bucket) 100 == bytes 100 seed

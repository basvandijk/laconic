/-
The management canister. The canister `Management` calls nearly all of its methods and passes on what they get and give, so these tests see what the system
says, after Lean has read and written it. It is called `Proxy` here, since `Management` is what the library has for the same methods.
-/
import IC.Bls12381
import IC.Ed25519
import IC.Secp256k1
import IC.Secp256r1
import IC.Test
open IC IC.Test

import_canister Proxy from Management
import_canister Timers from Timers
import_canister Talker from System

/-- A Wasm module that does nothing, with a custom section: a 0, its size, the size of its name, the name, and what is in it. -/
def wasm : ByteArray := ("\x00asm\x01\x00\x00\x00" ++ "\x00\x16\x10icp:public hello" ++ "world").toUTF8

/-! ## Canisters -/

test "a canister makes a canister with cycles, and pays for it" do
  let c ← deploy Proxy
  let before ← cycles c
  let child ← c.spawn wasm
  let spent := before - (← cycles c)
  let given ← cycles child
  check given > 990_000_000_000 && given ≤ 1_000_000_000_000
  check (← c.status { canister_id := child }).module_hash == some (sha256 wasm)
  -- A canister costs 500 billion cycles.
  check spent > 1_500_000_000_000 && spent < 1_520_000_000_000

test "settings, and what a canister is told of another" do
  let c ← deploy Proxy
  let id ← c.create (some {
    controllers := some #[c, user "1"], freezing_threshold := some 1000, log_visibility := some (.allowed_viewers #[user "2"])
    environment_variables := some #[{ name := "A", value := "1" }, { name := "B", value := "two" }] }) 2_000_000_000_000
  c.install { mode := .install, canister_id := id, wasm_module := wasm, arg := .empty }
  let status ← c.status { canister_id := id }
  check status.status == .running
  check status.module_hash == some (sha256 wasm)
  check sorted status.settings.controllers == sorted #[c, user "1"]
  check status.settings.freezing_threshold == 1000
  check status.settings.environment_variables == #[{ name := "A", value := "1" }, { name := "B", value := "two" }]
  check status.settings.log_visibility == .allowed_viewers #[user "2"]
  check status.memory_metrics.custom_sections_size > 0

  c.change { canister_id := id, settings := { freezing_threshold := some 2000, environment_variables := some #[] } }
  let { settings, .. } ← c.status { canister_id := id }
  check settings.freezing_threshold == 2000
  check settings.environment_variables == #[]
  check settings.log_visibility == .allowed_viewers #[user "2"]

  let before ← cycles id
  c.deposit { canister_id := id } 5_000_000_000
  c.topUp { canister_id := id, amount := 1_000_000_000 }
  let more := (← cycles id) - before
  check more > 5_900_000_000 && more ≤ 6_000_000_000

  let info ← c.info { canister_id := id, num_requested_changes := some 10 }
  let #[{ details := .creation .., origin := .from_canister maker _, .. }, { details := .code_deployment .install hash _, .. }] := info.recent_changes
    | fail s!"other changes: {repr info.recent_changes}"
  check hash == sha256 wasm
  check info.module_hash == some (sha256 wasm)
  check maker == c

  c.stop { canister_id := id }
  check (← c.status { canister_id := id }).status == .stopped
  c.start { canister_id := id }
  check (← c.status { canister_id := id }).status == .running
  c.uninstall { canister_id := id }
  check (← c.status { canister_id := id }).module_hash == none
  c.stop { canister_id := id }
  c.delete { canister_id := id }
  expectFailure "not found" (c.status { canister_id := id })

test "a program in chunks" do
  let c ← deploy Proxy
  let id ← c.create none 2_000_000_000_000
  let parts := #[wasm.extract 0 20, wasm.extract 20 wasm.size]
  for chunk in parts do check (← c.upload { canister_id := id, chunk }) == { hash := sha256 chunk }
  check sorted ((← c.chunks { canister_id := id }).map (·.hash)) == sorted (parts.map sha256)
  c.installChunks {
    mode := .install, target_canister := id, chunk_hashes_list := parts.map ({ hash := sha256 · }), wasm_module_hash := sha256 wasm, arg := .empty }
  check (← c.status { canister_id := id }).module_hash == some (sha256 wasm)
  c.clearChunks { canister_id := id }
  check (← c.chunks { canister_id := id }) == #[]

test "snapshots" do
  let c ← deploy Proxy
  let id ← c.create none 5_000_000_000_000
  c.install { mode := .install, canister_id := id, wasm_module := wasm, arg := .empty }
  c.stop { canister_id := id }
  let snapshot ← c.takeSnapshot { canister_id := id }
  check (← c.snapshots { canister_id := id }).map (·.id) == #[snapshot.id]
  let read ← c.snapshotMetadata { canister_id := id, snapshot_id := snapshot.id }
  check read.wasm_module_size.toNat == wasm.size
  let { chunk } ← c.snapshotData { canister_id := id, snapshot_id := snapshot.id, kind := .wasm_module 0 read.wasm_module_size }
  check chunk == wasm
  -- The same once more, uploaded.
  let { snapshot_id := copy } ← c.uploadMetadata {
    canister_id := id, wasm_module_size := read.wasm_module_size, globals := read.globals, wasm_memory_size := read.wasm_memory_size
    stable_memory_size := read.stable_memory_size, certified_data := read.certified_data }
  c.uploadData { canister_id := id, snapshot_id := copy, kind := .wasm_module 0, chunk }
  for snapshot_id in [snapshot.id, copy] do
    c.uninstall { canister_id := id }
    c.loadSnapshot { canister_id := id, snapshot_id }
    check (← c.status { canister_id := id }).module_hash == some (sha256 wasm)
    c.deleteSnapshot { canister_id := id, snapshot_id }
  check (← c.snapshots { canister_id := id }) == #[]

test "logs, metadata and metrics" do
  let c ← deploy Proxy
  let other ← deploy Timers
  -- It takes a name and a number, or none, and they do not matter here.
  let talker ← deploy Talker ("talker", none)
  talker.prints
  -- A canister learns nothing of one that it does not control.
  expectFailure "controller" (c.metrics { canister_id := other })
  for id in [other.canister, talker.canister] do as developer do Management.updateSettings { canister_id := id, settings := { controllers := some #[c] } }
  check (← c.metrics { canister_id := other }).cycles_consumed.instructions > 0
  let { value } ← c.metadata { canister_id := other, name := "candid:service" }
  check String.fromUTF8? value == some (Canister.program Timers).did
  check (← c.logs { canister_id := other }).canister_log_records == #[]
  check ((← c.logs { canister_id := talker }).canister_log_records.map (String.fromUTF8? ·.content)).contains (some "println")
  check (← c.statusInQuery { canister_id := other }).settings.controllers == #[c]

/-! ## The subnet -/

test "the subnet, and random bytes" do
  let c ← deploy Proxy
  let some { id, .. } := (← replica).subnets.find? (·.kind == "Application") | fail "there is no application subnet"
  check (← c.subnet { subnet_id := id }).replica_version != ""
  check (← c.subnetNumbers { subnet_id := id }).num_canisters ≥ 1
  -- What the nodes did is written down once a day.
  wait (days 2)
  check (← c.nodeHistory { subnet_id := id, start_at_timestamp_nanos := 0 }).any (·.node_metrics.any (·.num_blocks_proposed_total > 0))
  let first ← c.randomness
  check first.size == 32
  check (← c.randomness) != first

/-! ## Requests over HTTP -/

test "a request over HTTP, whose response a method of the canister transforms" do
  let c ← deploy Proxy
  let call ← submit (c.fetch "https://example.com/")
  let request ← outcall
  check request.url == "https://example.com/"
  check request.maxResponseBytes == some 2000
  -- Each node gets another `date`, which `strip` has to remove.
  request.answer "Hello" (status := 201)
  check (← call.result) == { status := 201, headers := #[], body := "Hello!".toUTF8 }

test "a response to a canister that has been upgraded does no harm" do
  let c ← deploy Proxy
  let old ← submit (c.fetch "https://old.example/")
  let oldRequest ← outcall
  upgrade c
  let other ← submit (c.fetch "https://new.example/")
  let otherRequest ← outcall "https://new.example/"
  oldRequest.answer "old"
  expectFailure "does not know" old.result
  check (← c.getAnswers) == 0
  otherRequest.answer "new"
  check (← other.result).body == "new!".toUTF8
  check (← c.getAnswers) == 1

test "a response to a canister whose state is again that of a snapshot does no harm" do
  let c ← deploy Proxy
  let first ← submit (c.fetch "https://first.example/")
  (← outcall).answer "first"
  discard first.result
  let snapshot ← as developer do Management.takeCanisterSnapshot { canister_id := c }
  let old ← submit (c.fetch "https://old.example/")
  let oldRequest ← outcall
  as developer do Management.loadCanisterSnapshot { canister_id := c, snapshot_id := snapshot.id }
  let other ← submit (c.fetch "https://new.example/")
  let otherRequest ← outcall "https://new.example/"
  oldRequest.answer "old"
  expectFailure "does not know" old.result
  otherRequest.answer "new"
  check (← other.result).body == "new!".toUTF8
  check (← c.getAnswers) == 2

test "what a request costs, and one that cannot be made" do
  let c ← deploy Proxy
  let get (size : UInt64) :=
    c.request { url := "https://example.com/", max_response_bytes := some size, method := .get, headers := #[], pricing_version := some 2 }
  let mut reserved := #[]
  for seconds in [60, 5] do
    let before ← cycles c
    let call ← submit (get 1000 seconds)
    let request ← outcall
    reserved := reserved.push (before - (← cycles c))
    -- With this header all nodes get the same `date`, so the canister needs no `transform`.
    request.answer "x" (headers := #[("date", "now")])
    let (response, cost) ← call.result
    check response matches .ok { status := 200, .. }
    -- What the request could have taken, and did not, came back.
    check cost > 40_000_000 && cost < 60_000_000
  -- The first one could have taken 55 seconds longer, for which each of the 13 nodes would have cost 300 cycles in a millisecond.
  let more := reserved[0]! - reserved[1]!
  check more > 200_000_000 && more < 230_000_000
  let (refused, _) ← get 2_000_001 60
  let .error reason := refused | fail "the request was made"
  check reason.contains "max_response_bytes"

test "a request for which each node gives its own response" do
  let c ← deploy Proxy
  let call ← submit (c.flexible { url := "https://example.com/", max_response_bytes := some 1000, method := .get, headers := #[] })
  let request ← outcall
  check request.replication == .flexible (nodes := 13) (min := 9) (max := 13)
  request.answerEach (s!"node {·}")
  let .ok responses ← call.result | fail "the request failed"
  check responses.map (String.fromUTF8? ·.body) == (Array.range 13).map (some s!"node {·}")

/-! ## Threshold keys -/

open Bls12381 in
/-- Whether a canister got the key for this input. Such a key is a signature, and it comes encrypted for a transport key, here for one with the secret 1. -/
def isKeyFor (input publicKey encrypted : ByteArray) : Bool := Option.isSome do
  guard (encrypted.size == 192)
  let c₁ ← G1.decompress? (encrypted.extract 0 48)
  let c₂ ← G2.decompress? (encrypted.extract 48 144)
  let c₃ ← G1.decompress? (encrypted.extract 144 192)
  let P ← G2.decompress? publicKey
  -- `c₁` and `c₂` have to be the same multiple of the generators.
  guard (pairing [(c₁, G2.generator.lines), (-G1.generator, c₂.lines)] == 1)
  -- The key is `c₃` without `c₁` times the secret.
  let key := c₃ + -c₁
  let hash := hashToG1 (publicKey ++ input) "BLS_SIG_BLS12381G1_XMD:SHA-256_SSWU_RO_AUG_".toUTF8
  guard (pairing [(key, G2.generator.lines), (-hash, P.lines)] == 1)

test "threshold keys" (replica := { ii := true }) do
  -- To use a key costs 26 billion cycles. If a call took ten times as many with it, these would not be enough.
  let c ← deploy Proxy (cycles := 400_000_000_000)
  let (message, other) := ("a message".toUTF8, "another message".toUTF8)
  let (key, signature) ← c.signEcdsa .secp256k1 "key_1" (sha256 message)
  check Secp256k1.verifyEcdsa key (sha256 message) signature
  check !Secp256k1.verifyEcdsa key (sha256 other) signature
  let (key, signature) ← c.signEcdsa .secp256r1 "key_1" (sha256 message)
  check Secp256r1.verifyEcdsa key (sha256 message) signature
  check !Secp256r1.verifyEcdsa key (sha256 other) signature
  let (key, signature) ← c.signSchnorr .bip340secp256k1 "key_1" message
  -- `verifySchnorr` takes shorter ones too.
  check key.size == 33
  check Secp256k1.verifySchnorr key message signature
  check !Secp256k1.verifySchnorr key other signature
  let (key, signature) ← c.signSchnorr .ed25519 "key_1" message
  check Ed25519.verify key message signature
  check !Ed25519.verify key other signature
  expectFailure "no such key" (c.signEcdsa .secp256k1 "no such key" (sha256 message))
  -- The transport key for the secret 1 is the generator of the group.
  let transportKey := hex! "97f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb"
  let (key, encrypted) ← c.deriveKey "key_1" message transportKey
  check isKeyFor message key encrypted
  check !isKeyFor other key encrypted

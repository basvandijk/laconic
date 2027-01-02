/-
Canisters with 64-bit addresses, next to those with 32-bit addresses.
-/
import IC.Test
import Tests.Script
open IC IC.Test

import_canister Large from LargeHeap
import_canister Fetcher from Management

test "the programs have the addresses that their names say" do
  for (program, bits) in [(Large.wasm32, 32), (Large.wasm64, 64), (Fetcher.wasm32, 32), (Fetcher.wasm64, 64)] do
    check (← program.addressBits) == bits

/-! ## How large the heap can be -/

def unlimited : Management.CanisterSettings := { wasm_memory_limit := some 0 }

test "the heap can grow to 4 GiB" do
  let c ← deploy Large (program := Large.wasm32) (settings := unlimited)
  check (← c.grow 50) == 50
  expectReject "out of memory" (c.grow 15)
  check (← c.areIntact)

test "with 64-bit addresses it can grow further" do
  let c ← deploy Large (program := Large.wasm64) (settings := unlimited)
  check (← c.grow 80) == 80
  let (chunk, address) ← c.highest
  check address > 2 ^ 32
  check (← c.send chunk)
  let some copy ← c.store chunk | fail "the message is not there"
  check copy > 2 ^ 32
  -- Below 4 GiB there is no room any more for a message of nearly 2 MB, the most that a user can send.
  let large := (String.join (.replicate 70_000 "some bytes, again and again ")).toUTF8.extract 0 1_900_000
  check (← c.isPattern large)
  check (← c.pattern 1_900_000) == large
  -- The limit is 6 GiB in PocketIC 16.1.0, and 18 in the network.
  expectReject "out of memory" (c.grow 250)
  check (← c.areIntact)

test "without a setting it can grow to 3 GiB, also with 64-bit addresses" do
  for program in [Large.wasm32, Large.wasm64] do
    let c ← deploy Large (program := program)
    check (← c.grow 40) == 40
    expectReject "CanisterWasmMemoryLimitExceeded" (c.grow 10)

/-- Makes a call of a canister that runs in Node, by `in-node.mjs`. -/
def callIn (node : Script) (call : Call α) : TestM α := do
  let answer ← node.ask (.mkObj [("method", call.method), ("argument", Base64.encode call.argument)])
  if let .ok trap := answer.getObjValAs? String "trap" then fail s!"`{call.method}` has trapped: {trap}"
  let .ok reply := answer.getObjValAs? String "reply" | fail s!"this is no answer: {answer.compress}"
  IO.ofExcept ((Base64.decode? reply).elim (.error "the reply is not base64") call.decode)

test "it can use more than PocketIC gives it: 16 GiB in Node" do
  let node ← Script.start "node/in-node.mjs" #[(← Large.wasm64.path).toString]
  let c : Large := ⟨default⟩
  check (← callIn node (c.grow 200)) == 200
  let (_, top) ← callIn node c.highest
  check top > 12 * 2 ^ 30
  check (← callIn node c.areIntact)
  -- Node itself could be out of memory too.
  expectFailure "`grow` has trapped: INTERNAL PANIC: out of memory" (callIn node (c.grow 300))

test "a key of more than 4 GiB is not taken for one that has its first bytes" do
  let node ← Script.start "node/in-node.mjs" #[(← Large.wasm64.path).toString]
  let c : Large := ⟨default⟩
  check (← callIn node (c.findsKey 5))
  check !(← callIn node (c.findsKey (2 ^ 32 + 5)))

/-! ## How well the heap is used -/

/-- Keeps 200 MB in arrays of so many bytes each, and then as much in others in their place. Gives the size of the heap, in percent of that. -/
def heapWith (program : Program) (sizes : List Nat) : TestM Nat := do
  let c ← deploy Large (program := program)
  let total := 200_000_000
  for size in sizes do c.keep ((total + size / 2) / size) size
  let status ← as developer (Management.canisterStatus { canister_id := c })
  -- This gives the memory back. All these heaps together could be too large for the computer.
  as developer do Management.uninstallCode { canister_id := c }
  return status.memory_metrics.wasm_memory_size * 100 / total

/-- The heap must have the size of the arrays, and less than 1.5 times that: an array takes up to 1.37 times its own, and the last of the pieces
in which the heap grows is not full. -/
def isWellUsed (program : Program) (cases : List (List Nat)) : TestM Unit := do
  let heaps ← cases.mapM fun sizes => return (sizes, ← heapWith program sizes)
  check heaps.filter (fun (_, percent) => percent < 100 || percent ≥ 150) == []

def sizes := [1000, 8000, 8200, 9000, 12_300, 16_400, 24_600, 32_800, 50_000, 65_536, 100_000, 131_072, 200_000, 262_144, 350_000,
  500_000, 524_288, 600_000, 1_000_000, 1_048_576, 2_097_152].map ([·])
def pairs := [[1000, 500_000], [500_000, 1000], [9000, 1_000_000], [50_000, 200_000], [200_000, 9000]]

test "arrays take about their own size of a heap with 32-bit addresses" do isWellUsed Large.wasm32 sizes
test "arrays take about their own size of a heap with 64-bit addresses" do isWellUsed Large.wasm64 sizes
test "what is freed is used for arrays of other sizes, with 32-bit addresses" do isWellUsed Large.wasm32 pairs
test "what is freed is used for arrays of other sizes, with 64-bit addresses" do isWellUsed Large.wasm64 pairs

/-! ## Upgrades from one to the other -/

/-- A call that waits for a web server, and the request that the server gets. -/
def fetch (c : Fetcher) (url : String) : TestM (Sent Fetcher.HttpRequestResult × PocketIC.Outcall) :=
  return (← submit (c.fetch url), ← outcall url)

def upgradeBetween (before after : Program) : TestM Unit := do
  let c ← deploy Fetcher (program := before)
  let (first, request) ← fetch c "https://first.example/"
  request.answer "first"
  discard first.result
  let (old, oldRequest) ← fetch c "https://old.example/"
  let c ← upgradeTo Fetcher c (program := after)
  check (← c.getAnswers) == 1
  oldRequest.answer "old"
  expectReject "does not know" old.result
  let (next, nextRequest) ← fetch c "https://next.example/"
  nextRequest.answer "next"
  check String.fromUTF8? (← next.result).body == some "next!"
  check (← c.getAnswers) == 2

test "an upgrade to 64-bit addresses keeps the state, and a response to an earlier call does no harm" do
  upgradeBetween Fetcher.wasm32 Fetcher.wasm64
test "an upgrade to 32-bit addresses keeps the state, and a response to an earlier call does no harm" do
  upgradeBetween Fetcher.wasm64 Fetcher.wasm32

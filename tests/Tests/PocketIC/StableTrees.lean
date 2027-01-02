/-
Trees and structures in stable memory over many messages: with traps, upgrades, other regions, and full memory. The environment can say how much:
`SEEDS="3 20" MESSAGES=100 ROUNDS=300 lake test -- --limit 1000 "random changes"`.
-/
import IC.Test
import Tests.Random
import Tests.Upgrading
open IC IC.Test
open Tests (below setting seedsFor)

import_canister Trees from StableTrees
import_canister None from OwnMemory

def settings : Management.CanisterSettings := { wasm_memory_limit := some 0, reserved_cycles_limit := some (10 ^ 30) }

/-- Of 100 changes, so many add something. So the trees grow, and later become smaller. -/
def growth (message : Nat) : Nat := if message % 20 < 12 then 60 else 35

/-- Messages with random changes, some of which fail, with upgrades between them, and with parts of another region between those of the store. The answer is
how many insertions were refused, since there was no memory. -/
def change (c : Trees) (seed messages : Nat) (growing : Option Nat := none) (large := seed % 2 == 0) (parts := true) : TestM Nat := do
  let generator ← IO.mkRef (mkStdGen seed)
  let random (n : Nat) : BaseIO Nat := (below n).from generator
  let rounds ← setting "ROUNDS" 300
  let mut taken := 0
  let mut refused := 0
  for i in [0:messages] do
    let ending ← if (← random 12) < 4 then (· + 1) <$> random 3 else pure 0
    let call := c.mixed (seed * 100_000 + i) rounds large true (growing.getD (growth i)) ending
    match ending with
    | 0 => refused := refused + (← call)
    | 1 => expectReject "in vain" call
    | 2 => expectReject "failed" call
    | _ => expectReject "refused, and kept" call
    if (← random 4) == 0 then upgrade c
    if parts && (← random 6) == 0 then
      taken := taken + 1 + (← random 200)
      check (← c.take taken)
    if i % 4 == 3 || i == messages - 1 then
      let wrong ← c.verify
      unless wrong == "" do IO.println s!"after message {i} of seed {seed}"
      check wrong == ""
  return refused

/-- What is in the trees and in the store. -/
def summary (c : Trees) : TestM String := do
  let args(sizes, pages, free, _) ← c.shape
  return s!"{sizes} entries, {pages} pages, {free} of them free"

def randomChanges (program : Program) : TestM Unit := do
  for seed in ← seedsFor 0 1 (usual := 2) do step s!"seed {seed}" do
    let c ← deploy Trees (settings := settings) (program := program)
    c.setUp 3
    discard <| change c seed (← setting "MESSAGES" 25)
    IO.println s!"seed {seed}: {← summary c}"

test "random changes, traps and upgrades, with 32-bit addresses" do randomChanges Trees.wasm32
test "random changes, traps and upgrades, with 64-bit addresses" do randomChanges Trees.wasm64

test "upgrades from 32-bit to 64-bit addresses, and back" do
  let c ← deploy Trees (settings := settings) (program := Trees.wasm32)
  c.setUp 3
  for (seed, program) in [(50, Trees.wasm64), (51, Trees.wasm32), (52, Trees.wasm64)] do
    discard <| change c seed 4
    discard <| upgradeTo Trees c (program := program)
    check (← c.verify) == ""
  discard <| change c 53 4

test "a native program leaves the same bytes in all pages" do
  let native ← IO.Process.run { cmd := ".lake/build/bin/stable-tree-test", args := #["digest", "5", "6", "300"] }
  for program in [Trees.wasm32, Trees.wasm64] do
    let c ← deploy Trees (settings := settings) (program := program)
    c.setUp 3
    for i in [0:6] do discard <| c.mixed (500_000 + i) 300 true false (growth i) 0
    check toString (← c.digestOfPages) == native.trimAscii.toString

test "numbers and other bytes in a page" do
  for program in [Trees.wasm32, Trees.wasm64] do
    let c ← deploy Trees (settings := settings) (program := program)
    check (← c.pageFunctions) == #[]

/-! ## Where the pages are -/

/-- A canister whose stable memory has these regions already. -/
def behind (pages : Nat) (buckets : List Nat) : TestM Trees := do
  let before ← deploy None (settings := settings)
  before.put (pageOfRegions pages buckets)
  let c ← upgradeTo Trees before
  c.setUp 2
  return c

def regionsWith (pages : Nat) : TestM Unit := do
  -- With parts of 100 pages or more, the whole store is behind the first 4 GiB.
  let c ← behind pages (.replicate 700 5)
  -- Another region gets the next part, so the store is not in one piece.
  check (← c.take 1)
  discard <| change c (seed := pages) (messages := 8) (large := true)
  let args(sizes, _) ← c.shape
  check sizes.size == 2
  check (← c.misplaced) == #[]
  -- That was a query, so nothing is left of what it has written to all of these pages.
  check (← c.verify) == ""

test "regions with parts of 1 page" do regionsWith 1
test "regions with parts of 100 pages" do regionsWith 100
test "regions with parts of 1000 pages" do regionsWith 1000

test "a store behind 300 parts of another region" do
  let c ← behind 1 (.replicate 300 0)
  discard <| change c (seed := 1) (messages := 2) (parts := false)
  -- The numbers of its parts take two bytes. With only one of them, the trees would be in the other region.
  let isUntouched := (← stableMemory c).extract pageSize (301 * pageSize) == repeated ⟨#[0]⟩ (300 * pageSize)
  check isUntouched

/-! ## Loops, and full pages -/

test "a loop that waits while others change the map" do
  let c ← deploy Trees (settings := settings)
  for down in [false, true] do
    c.nudge 1 300
    let loop ← submit (c.slowLoop down)
    for i in [0:12] do
      -- The loop has not come to its end yet.
      check (← loop.result?) == none
      c.nudge (100 + i) 20
      tick 10
    check (← loop.result) > 50
    check (← c.verify) == ""

test "full memory" do
  let c ← deploy Trees (settings := settings)
  c.setUp 3
  -- Stable memory has 32,768 parts of 128 pages. The store has one, 512 are only for upgrades, and another region gets all the others.
  check (← c.take ((32768 - 1 - 512) * 128))
  let mut refused := 0
  for (seed, growing) in [(1, 80), (2, 60), (3, 40), (4, 80)] do
    refused := refused + (← change c seed 6 (growing := some growing) (large := true) (parts := false))
  IO.println s!"{refused} insertions refused, {← summary c}"
  check refused > 50

test "names in an order that is bad for a full page" do
  for program in [Trees.wasm32, Trees.wasm64] do
    let c ← deploy Trees (settings := settings) (program := program)
    -- The answer is how many pages these 200 names take.
    check (← c.nearerAndNearer 200) ≤ 1
    check (← c.verify) == ""

test "an array whose last number comes and goes beside a full page" do
  for program in [Trees.wasm32, Trees.wasm64] do
    let c ← deploy Trees (settings := settings) (program := program)
    -- So many instructions it takes to pop a number and to push it again.
    check (← c.lastComesAndGoes 100) < 100_000
    check (← c.verify) == ""

test "keys that are too long" do
  let c ← deploy Trees (settings := settings)
  -- A text and a number behind it: its bytes, one to end it, and one for the number 0.
  check (← c.tooLarge 8190) == "accepted"
  for size in [8191, 65536, 70000] do
    check mentions (← c.tooLarge size) s!"a key of {size + 2} bytes is too large: 8192 are possible"

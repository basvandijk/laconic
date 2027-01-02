/-
Variables in upgrades: that they stay, that new versions read them with their own types, and that nothing gets lost unnoticed.
-/
import IC.Test
import Tests.Upgrading
open IC IC.Test

import_canister First from Upgrade1
import_canister Second from Upgrade2
import_canister Wrong from UpgradeWrong
import_canister Loss from UpgradeLoss
import_canister Order from UpgradeOrder
import_canister Missing from UpgradeMissing
import_canister Without from UpgradeWithout
import_canister Never from UpgradeNever
import_canister OwnMemory from OwnMemory

/-- The first version, with two entries. -/
def make : TestM First := do
  let c ← deploy First
  c.add (user "1") 10
  c.add (user "2") 20
  return c

test "the state stays in an upgrade to the same version, but for what is transient" do
  let c ← make
  check (← c.get) == (2, "first", 2, 2)
  for _ in [0:3] do upgrade c
  check (← c.get) == (2, "first", 0, 2)
  c.add (user "3") 30
  check (← c.get) == (3, "first", 1, 3)

test "a new version reads the state with its own types" do
  let c ← upgradeTo Second (← make)
  check (← c.get) == args(2, "first", 100, 35, 42)
  check (← c.getEntries) == #[{ owner := user "1", amount := 10, comment := none }, { owner := user "2", amount := 20, comment := none }]
  check (← c.getHistory) == #["post_upgrade, removed: (some 35), others: 7, (some 8)"]
  -- The first version made this key with `toText`. The same function here would make the same mistakes.
  check (← c.look (Candid.principalText (user "2").bytes.data.toList)) == some 20
  -- What the first version had and this one dropped is gone by the next upgrade.
  upgrade c
  check (← c.getHistory) == #["post_upgrade, removed: (some 35), others: 7, (some 8)", "post_upgrade, removed: none, others: 7, none"]
  check (← c.get) == args(2, "first", 100, 35, 42)

test "a version that cannot read the state does not replace the old one" do
  let c ← make
  let refused (reason : String) (act : TestM Unit) : TestM Unit := do
    expectReject reason act
    check (← c.get) == (2, "first", 2, 2)
  refused "the saved value of the variable `name` cannot be read" do upgradeTo Wrong c
  refused "the saved value of the variable `name` cannot be read: …expected nat, got text" do upgradeTo Loss c
  refused "the saved value of the variable `index` cannot be read: …of its 2 entries only 1 would be left" do upgradeTo Order c
  refused "the old version has a variable `Ledger.entries`, and the new one does not. If it has another name now, `former \"Ledger.entries\" state old : T`" do
    upgradeTo Missing c
  let c ← upgradeTo Second c
  check (← c.get) == args(2, "first", 100, 35, 42)
  check (← c.countUnits) == 0
  check (← c.getEntries).size == 2

/-- The error of a version that says nothing of these variables, whose values have not been saved, or that wants to read them. The last `'` is from the
system, which puts the text between two of them. So nothing comes after what is here. -/
def lost (names : List String) : String :=
  let declarations := names.mapIdx fun i name =>
    if name.all fun c => c.isAlpha || c == '.' then s!"`former state {name}`" else s!"`former \"{name}\" state old{i + 1}`"
  s!"the old version did not save its state, so its `pre_upgrade` hook must have been skipped. …For this it has to declare {", ".intercalate declarations}. \
    (If something else has the name now, or if it is a word of Lean, it is `former \"{names.head!}\" state old`. \
    A clause `from state` for one of them has to go.)'"

test "an error in pre_upgrade stops the upgrade" do
  let c ← make
  c.trapNextTime true
  expectReject "not now" do upgradeTo Second c
  check (← c.get) == (2, "first", 2, 2)
  -- Without the hook the state is not saved. The new version notices, rather than begin with old values, or with the initial ones if no version has
  -- saved anything yet.
  let names := ["Ledger.entries", "count", "name", "removed", "dropped", "index", "units", "гривня", "Ledger.2fa"]
  expectReject (lost names) do upgradeTo First c (options := skipping)
  -- This version drops only one of them.
  expectReject (lost (names.filter (· != "dropped"))) do upgradeTo Second c (options := skipping)
  -- And this one has `count`, and says nothing about the others.
  expectReject (lost names) do upgradeTo Missing c (options := skipping)
  c.trapNextTime false
  upgrade c
  expectReject (lost names) do upgradeTo First c (options := skipping)
  check (← c.get) == (2, "first", 0, 2)
  -- The same goes for a state that came with an upgrade.
  let other ← upgradeTo Missing (← deploy OwnMemory)
  expectReject (lost ["count"]) do upgrade other (options := skipping)

test "a state that can never be saved" do
  let c ← make
  c.trapNextTime true
  expectReject "not now" do upgrade c
  -- A version that needs nothing of it can do without it. So a canister with other data in stable memory is not lost.
  let without ← upgradeTo Without c (options := skipping)
  check (← logs without).back?.any (mentions · "the old version did not save its state, and this one drops all of it: \
    Ledger.entries, count, name, removed, dropped, index, units, гривня, Ledger.2fa")
  check (← (← upgradeTo First without).get) == (0, "first", 0, 0)

test "a version that could never save its state" do
  -- It fails before it could replace another one, and not in its own hook, when it would be too late.
  expectReject "there is no such type" do deploy Never
  let c ← deploy Without
  expectReject "there is no such type" do upgradeTo Never c
  check (← (← upgradeTo First c).get) == (0, "first", 0, 0)

test "a version without a state has nothing to save" do
  let c ← upgradeTo Without (← make)
  -- So nothing is missing if its hook is skipped, however often.
  for _ in [0:2] do upgrade c (options := skipping)
  -- The next version has a state again.
  let c ← upgradeTo Missing c (options := skipping)
  for _ in [0:2] do
    expectReject "did not save its state" do upgrade c (options := skipping)
    upgrade c

test "stable memory that the canister uses in its own way" do
  let c ← deploy OwnMemory
  -- In page 0 of the regions, the ninth of these bytes would say that a version with an earlier library had a `state`.
  let data := repeated ⟨#[1]⟩ 14
  for _ in [0:2] do c.put data
  -- Without variables there is nothing to save and nothing to read.
  for _ in [0:2] do upgrade c
  check (← c.look 14) == data
  -- A version with variables could not save them in the next upgrade, so this one fails already.
  expectReject "stable memory has contents that are not divided into regions" do upgradeTo Missing c
  check (← c.look 14) == data
  -- A canister with variables has regions from its installation on. When one of them grows, it takes the pages behind it. So the canister cannot
  -- have one for itself there.
  expectReject "stable memory is divided into regions, … So a canister with a `state`…cannot use `stableGrow`" do (← make).takePage

test "stable memory that was there before the regions" do
  -- In Rust a program can keep its data in stable memory from page 0 on at first, and use a `MemoryManager` later. That does not give pages back, and
  -- takes those behind its parts of 128 pages when a region grows. Region 254 has no part, or one that its last version did not need any more.
  for owners in [[], [0, 1, 0], [0, 1, 254]] do
    let mut memory := withPiece (repeated "old data ".toUTF8 (2000 * pageSize)) 0 (pageOfRegions 128 owners)
    if owners.contains 254 then memory := withPiece memory ((1 + 2 * 128) * pageSize) "unused".toUTF8
    let c ← deploy OwnMemory
    setStableMemory c memory
    let c ← upgradeTo First c
    -- These do not fit into one part.
    c.addMany 900_000
    upgrade c
    check (← c.get) == (0, "first", 0, 900_000)
    -- The regions have taken pages that were there.
    check (← stableMemory c).size == memory.size

/-- A canister whose last version was built with the library as it was before versions wrote the names of their variables. In page 0 it said in the
first byte that nobody uses whether it had a `state`. After an upgrade, what the version before it had saved was still there, but 0 took the place of
the mark. `saved?` are the mark and the name of a variable, whose value was 7. -/
def fromEarlierLibrary (saved? : Option (UInt8 × String)) (hasState := true) : TestM OwnMemory := do
  let page := withPiece (pageOfRegions 128 (if saved?.isSome then [254] else [])) 8 ⟨#[if hasState then 1 else 0]⟩
  let saved := saved?.elim .empty fun (mark, name) =>
    let value := message "(nat)" [.nat 7]
    "icstate".toUTF8 ++ ⟨#[mark]⟩ ++ littleEndian 8 1 ++ littleEndian 8 name.utf8ByteSize ++ littleEndian 8 value.size ++ name.toUTF8 ++ value
  let c ← deploy OwnMemory
  setStableMemory c (withPiece (repeated ⟨#[0]⟩ ((if saved?.isSome then 129 else 1) * pageSize)) 0 (page ++ saved))
  return c

test "a state of a version with an earlier library" do
  -- That has saved it, or not.
  check (← (← upgradeTo First (← fromEarlierLibrary (some (1, "count")))).get) == (7, "first", 0, 0)
  let other ← fromEarlierLibrary (some (1, "other"))
  expectReject "the old version has a variable `other`, and the new one does not" do upgradeTo First other
  let notSaved := "the old version did not save its state, …Upgrade without skipping it"
  -- What is there after an upgrade is too old, and the names are not those of the version that was running. Before the first upgrade there is nothing.
  for saved? in [some (0, "count"), none] do
    let c ← fromEarlierLibrary saved?
    expectReject notSaved do upgradeTo Missing c (options := skipping)
    expectReject notSaved do upgradeTo Without c (options := skipping)
  discard <| upgradeTo Missing (← fromEarlierLibrary none (hasState := false)) (options := skipping)

test "a state with more values without bytes than a message may have" do
  let c ← make
  c.addUnits 1_000_000
  upgrade c
  let c ← upgradeTo Second c
  check (← c.countUnits) == 1_000_000

test "a large state" do
  let c ← make
  c.addMany 200_000
  let before ← cycles c
  upgrade c
  IO.println s!"an upgrade with 200,000 entries costs {before - (← cycles c)} cycles"
  check (← c.get) == (2, "first", 0, 200_002)

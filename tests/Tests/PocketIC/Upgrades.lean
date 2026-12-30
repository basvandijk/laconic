/-
Variables in upgrades: that they stay, that new versions read them with their own types, and that nothing gets lost unnoticed.
-/
import IC.Test
open IC IC.Test

import_canister First from Upgrade1
import_canister Second from Upgrade2
import_canister Wrong from UpgradeWrong
import_canister Loss from UpgradeLoss
import_canister Order from UpgradeOrder
import_canister Missing from UpgradeMissing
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
  check (← c.getHistory) == #["post_upgrade, removed: (some 35)"]
  -- The first version made this key with `toText`. The same function here would make the same mistakes.
  check (← c.look (Candid.principalText (user "2").bytes.data.toList)) == some 20
  -- What the first version had and this one dropped is gone by the next upgrade.
  upgrade c
  check (← c.getHistory) == #["post_upgrade, removed: (some 35)", "post_upgrade, removed: none"]
  check (← c.get) == args(2, "first", 100, 35, 42)

test "a version that cannot read the state does not replace the old one" do
  let c ← make
  let refused (reason : String) (act : TestM Unit) : TestM Unit := do
    expectReject reason act
    check (← c.get) == (2, "first", 2, 2)
  refused "the saved value of the variable `name` cannot be read" do upgradeTo Wrong c
  refused "the saved value of the variable `name` cannot be read: …expected nat, got text" do upgradeTo Loss c
  refused "the saved value of the variable `index` cannot be read: …of its 2 entries only 1 would be left" do upgradeTo Order c
  refused "the old version has a variable `…`, and the new one does not…former state" do upgradeTo Missing c
  let c ← upgradeTo Second c
  check (← c.get) == args(2, "first", 100, 35, 42)
  check (← c.countUnits) == 0
  check (← c.getEntries).size == 2

/-- Without the hook the state is not saved. -/
def skipping : Option Management.UpgradeOptions := some { skip_pre_upgrade := some true }

test "an error in pre_upgrade stops the upgrade" do
  let c ← make
  c.trapNextTime true
  expectReject "not now" do upgradeTo Second c
  check (← c.get) == (2, "first", 2, 2)
  -- The new version notices that the state is not saved, rather than begin with old values, or with the initial ones if no
  -- version has saved anything yet.
  expectReject "did not save its state" do upgradeTo Second c (options := skipping)
  c.trapNextTime false
  upgrade c
  expectReject "did not save its state" do upgradeTo Second c (options := skipping)
  check (← c.get) == (2, "first", 0, 2)
  -- The same goes for a state that came with an upgrade.
  let other ← upgradeTo Missing (← deploy OwnMemory)
  expectReject "did not save its state" do upgrade other (options := skipping)

test "stable memory that the canister uses in its own way" do
  let c ← deploy OwnMemory
  let data := "something else".toUTF8
  c.put data
  -- Without variables there is nothing to save and nothing to read.
  for _ in [0:2] do upgrade c
  check (← c.look 14) == data
  -- A version with variables could not save them in the next upgrade, so this one fails already.
  expectReject "stable memory has contents that are not divided into regions" do upgradeTo Missing c
  check (← c.look 14) == data
  -- A canister with variables has page 0 from its installation on. Saving them must not overwrite a page behind it that
  -- the canister has taken for itself.
  let other ← make
  other.takePage
  expectReject "stable memory has contents that are not divided into regions" do upgrade other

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

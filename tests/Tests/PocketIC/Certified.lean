/-
Answers of queries with a proof, checked by `IC.Agent.Certificate`. `Client.lean` checks such answers with DFINITY's library as well.
-/
import IC.Test
import IC.Test.Certified
open IC IC.Test

import_canister Certified from Certified
import_canister CertifiedByHand from CertifiedByHand
import_canister NotCertified from NotCertified
import_canister CertifiedOnly from CertifiedOnly
import_canister CertifiedTrap from CertifiedTrap
import_canister CertificateClient from CertificateClient

/-- One subnet has the keys of the network, and the certificates of the other have a delegation to it. -/
def two : PocketIC.Config := { applicationSubnets := 2 }
def ada := user "ada"
def alan := user "alan"
def nobody := user "nobody"

/-- The label of a number. In these tests the labels of users and of numbers are bytes: `toLabel` is what the canisters use, so with it a test would not
notice that other clients look for something else. -/
def label (n : UInt32) : ByteArray := ⟨#[(n >>> 24).toUInt8, (n >>> 16).toUInt8, (n >>> 8).toUInt8, n.toUInt8]⟩

/-- What an answer proves about a user's name, which has to be what it says. -/
def nameIn (canister who : Principal) (value : Option String) (certificate witness : ByteArray) : TestM (Option String) := do
  let tree ← verify canister certificate witness
  let name ← tree.text? ["names", who.bytes]
  check value == name
  return name

def Certified.provedName (c : Certified) (who : Principal) : TestM (Option String) := do
  let answer ← c.nameOf who
  nameIn c.canister who answer.value answer.certificate answer.witness

def CertifiedByHand.provedName (c : CertifiedByHand) (who : Principal) : TestM (Option String) := do
  let answer ← c.nameOf who
  nameIn c.canister who answer.value answer.certificate answer.witness

def changed (bytes : ByteArray) (i : Nat) : ByteArray := bytes.set! i (bytes[i]! ^^^ 1)
def indexOf (part bytes : ByteArray) : Nat := ((List.range bytes.size).find? fun i => bytes.extract i (i + part.size) == part).getD 0

test "a client refuses what is not proved" (replica := two) do
  let c ← deploy Certified
  let other ← deploy Certified
  as ada do c.setName "Ada"
  let old ← c.nameOf ada
  let oldAbsence ← c.nameOf alan
  advanceTime (minutes 6)
  tick
  as alan do c.setName "Alan"
  as ada do other.setName "Eve"
  let answer ← c.nameOf ada
  let others ← other.nameOf ada
  let alans ← c.nameOf alan
  let place := indexOf "Ada".toUTF8 answer.witness
  let name (certificate witness : ByteArray) := nameIn c.canister ada (some "Ada") certificate witness
  expectFailure "seconds old" do name old.certificate old.witness
  expectFailure "does not belong" do name answer.certificate oldAbsence.witness
  expectFailure "does not belong" do name answer.certificate (changed answer.witness place)
  expectFailure "does not show" do name others.certificate others.witness
  expectFailure "does not prove" do name alans.certificate alans.witness
  expectFailure "signature" do name (changed answer.certificate (answer.certificate.size - 3)) answer.witness
  let key ← rootKey
  expectFailure "public key" (Certificate.publicKey (changed key (key.size - 1)))
  check (← name answer.certificate answer.witness) == some "Ada"
  check key == (← c.getRootKey)
  -- The certificates of the other subnet have a delegation, whose last bytes are the signature of the root subnet.
  let far ← deploy Certified (subnet := 1)
  check key == (← far.getRootKey)
  let fars ← far.nameOf ada
  expectFailure "responsible" do name fars.certificate fars.witness
  expectFailure "signature" do verify far.canister (changed fars.certificate (fars.certificate.size - 3)) fars.witness

test "a canister can be the client too" (replica := two) do
  let client ← deploy CertificateClient
  for subnet in [0, 1] do
    let c ← deploy Certified (subnet := subnet)
    as ada do c.setName "Ada"
    as alan do c.setName "Alan"
    let answer ← c.nameOf ada
    let nameOf (who : Principal) (certificate : ByteArray) := client.nameIn c.canister who certificate answer.witness
    check (← nameOf ada answer.certificate) == .ok (some "Ada")
    check (← nameOf alan answer.certificate) == .error "the answer does not prove anything about this path"
    check (← nameOf ada (changed answer.certificate (answer.certificate.size - 3))) == .error "the signature of the certificate is wrong"

/-- The same for a canister that certifies itself, and one that does it by hand. -/
def answersAreProved [Canister C] [Installation C Unit] (subnet : Nat) (setName : C → String → Call Unit) (provedName : C → Principal → TestM (Option String)) : TestM Unit := do
  let c ← deploy C (subnet := subnet)
  check (← provedName c ada) == none
  as ada do setName c "Ada"
  as alan do setName c "Alan Turing"
  as ada do setName c "Ada Lovelace"
  check (← provedName c ada) == some "Ada Lovelace"
  check (← provedName c alan) == some "Alan Turing"
  check (← provedName c nobody) == none
  upgrade c
  check (← provedName c ada) == some "Ada Lovelace"
  check (← provedName c nobody) == none

test "answers are proved, by Certified on subnet 0" (replica := two) do answersAreProved 0 Certified.setName Certified.provedName
test "answers are proved, by Certified on subnet 1" (replica := two) do answersAreProved 1 Certified.setName Certified.provedName
test "answers are proved, by CertifiedByHand on subnet 0" (replica := two) do answersAreProved 0 CertifiedByHand.setName CertifiedByHand.provedName
test "answers are proved, by CertifiedByHand on subnet 1" (replica := two) do answersAreProved 1 CertifiedByHand.setName CertifiedByHand.provedName

test "a `state` becomes a `certified state` in an upgrade, and the other way round" do
  let c ← deploy NotCertified
  as ada do c.setName "Ada"
  let c ← upgradeTo Certified c
  check (← c.provedName ada) == some "Ada"
  check (← c.provedName nobody) == none
  let answer ← c.nameOf ada
  let c ← upgradeTo NotCertified c
  -- Nothing is certified any more. Otherwise a node could go on to prove the old name.
  let some certificate ← c.certificate | fail "no certificate"
  expectFailure "does not belong" do verify c.canister certificate answer.witness

def scores : List (UInt32 × Nat) := [(7, 300), (1, 0), (256, 12), (70_000, 2 ^ 70)]

test "entries that go away, maps in maps, and ranges" do
  let c ← deploy Certified
  as ada do c.setName "Ada"
  as alan do c.setName "Alan"
  as ada do c.removeName
  check (← c.provedName ada) == none
  check (← c.provedName alan) == some "Alan"
  as alan do c.removeName
  check (← c.provedName alan) == none
  for (player, score) in scores do c.setScore "chess" player score
  c.setScore "go" 7 1
  let scoreOf (game : String) (player : UInt32) : TestM (Option Nat) := do
    let answer ← c.scoreOf game player
    let score ← (← verify c.canister answer.certificate answer.witness).nat? ["games", game, label player]
    check answer.value == score
    return score
  check (← scoreOf "chess" 7) == some 300
  check (← scoreOf "chess" 70_000) == some (2 ^ 70)
  check (← scoreOf "go" 7) == some 1
  for (game, player) in [("chess", 8), ("go", 1), ("poker", 7)] do check (← scoreOf game player) == none
  let players (game : String) (first last : UInt32) (whyNotMore : String := "") : TestM (List UInt32) := do
    let answer ← c.players game first last
    let tree ← verify c.canister answer.certificate answer.witness
    let entries (first last : UInt32) := do (← tree.entries ["games", game] (label first) (label last)).mapM fun (label, leaf) => return (label, ← leaf.nat? [])
    check (← entries first last) == answer.value.toList.map fun (player, score) => (label player, some score)
    -- For a question about more players the answer does not do, whether they come before, after or on both sides.
    unless answer.value.isEmpty do
      for (first, last) in [(0, last), (first, 0xffffffff), (0, 0xffffffff)] do expectFailure whyNotMore (entries first last)
    return answer.value.toList.map (·.1)
  check (← players "chess" 2 300 "does not prove") == [7, 256]
  check (← players "chess" 7 7 "something is left out") == [7]
  check (← players "chess" 8 9) == []
  check (← players "poker" 0 9) == []
  check (← players "chess" 9 2) == []

test "a part of a value, in a map as well" do
  let c ← deploy Certified
  as ada do c.setProfile { name := "Ada", age := 36 }
  let profile ← c.profileOf ada
  let profile ← verify c.canister profile.certificate profile.witness
  check (← profile.text? ["profiles", ada.bytes, "name"]) == some "Ada"
  check (← profile.nat? ["profiles", ada.bytes, "age"]) == some 36
  let name ← c.nameInProfile ada
  let name ← verify c.canister name.certificate name.witness
  check (← name.text? ["profiles", ada.bytes, "name"]) == some "Ada"
  expectFailure "does not prove" (name.nat? ["profiles", ada.bytes, "age"])
  let nobodys ← c.nameInProfile alan
  check (← (← verify c.canister nobodys.certificate nobodys.witness).text? ["profiles", alan.bytes, "name"]) == none
  for (token, who, amount) in [("go", ada, 5), ("go", alan, 7), ("chess", ada, 9)] do c.mintIn token who amount
  let balance (token : String) (who : Principal) : TestM (Option Nat) := do
    let answer ← c.balanceIn token who
    let tree ← verify c.canister answer.certificate answer.witness
    let proved ← tree.nat? ["ledgers", token, who.bytes]
    check answer.value == proved
    -- One balance only.
    let other := if who == ada then alan else ada
    if token == "go" then expectFailure "does not prove" (tree.nat? ["ledgers", token, other.bytes])
    return proved
  check (← balance "go" ada) == some 5
  check (← balance "go" alan) == some 7
  check (← balance "chess" alan) == none
  check (← balance "poker" ada) == none

test "the label of a variable is its name, without the marks that Lean needs around a space" do
  let c ← deploy Certified
  let rules : TestM (Option String) := do
    let answer ← c.rules
    let rules ← (← verify c.canister answer.certificate answer.witness).text? ["house rules"]
    check some answer.value == rules
    return rules
  check (← rules) == some "be kind"
  c.setRules "be brief"
  check (← rules) == some "be brief"
  upgrade c
  check (← rules) == some "be brief"

test "a loop that reads certified variables can have any number of rounds" do
  let c ← deploy Certified
  c.setScore "chess" 7 1
  let answer ← c.rounds 200_000
  check answer.value == 200

test "one proof for all that an answer depends on" do
  let c ← deploy Certified
  as ada do c.setName "Ada"
  c.setScore "go" 7 1
  c.setScore "chess" 7 2
  let together (who : Principal) : TestM (Option String × Option Nat × Option ByteArray) := do
    let answer ← c.together who "go" 7
    let tree ← verify c.canister answer.certificate answer.witness
    let proved := (← tree.text? ["names", who.bytes], ← tree.nat? ["games", "go", label 7], ← tree.get? ["last_block_hash"])
    check answer.value == proved
    expectFailure "does not prove" (tree.nat? ["games", "chess", label 7])
    return proved
  let hash := sha256 ⟨#[1, 2, 3]⟩
  check (← together ada) == (some "Ada", some 1, none)
  c.setLastHash ⟨#[1, 2, 3]⟩
  check (← together alan) == (none, some 1, some hash)
  let some tip ← c.tip | fail "no tip"
  check (← (← verify c.canister tip.certificate tip.hash_tree).get? ["last_block_hash"]) == some hash
  -- An answer that comes from a failure: the witness has what led to it.
  let nobodys ← c.nameOrNot nobody
  check nobodys.value == "nobody"
  check (← (← verify c.canister nobodys.certificate nobodys.witness).text? ["names", nobody.bytes]) == none
  expectFailure "no such game" do c.together ada "poker" 7
  -- A part of a state with an invariant.
  c.mint ada 5
  c.mint ada 7
  for (who, balance) in [(ada, some 12), (alan, none)] do
    let answer ← c.balanceOf who
    check (← (← verify c.canister answer.certificate answer.witness).nat? ["ledger", who.bytes]) == balance
    check answer.value == balance
  expectFailure "another root hash" do c.revealWrong
  let after ← c.nameAfterWrong ada
  check after.value == some "Ada"
  check (← (← verify c.canister after.certificate after.witness).text? ["names", ada.bytes]) == some "Ada"
  -- The new version begins without a hash.
  upgrade c
  check (← together ada) == (some "Ada", some 1, none)
  -- A canister's own tree, and two witnesses in one.
  let hand ← deploy CertifiedByHand
  as ada do hand.setName "Ada"
  for (player, score) in scores do hand.setScore "chess" player score
  let both ← hand.nameAndScore ada "chess" 7
  let both ← verify hand.canister both.certificate both.witness
  check (← both.text? ["names", ada.bytes]) == some "Ada"
  check (← both.nat? ["scores", "chess", label 7]) == some 300
  expectFailure "does not prove" (both.nat? ["scores", "chess", label 1])

test "without a certificate there is no proof" do
  let c ← deploy Certified
  expectFailure "there is no certificate" do (c.nameOf ada).asUpdate
  check (← c.tip.asUpdate) matches none

/-- The two parts of a proof, whatever the value is. -/
def Certified.trapsLaterAs (c : Certified) (who : Principal) (name : String) (changes : Nat := 1) (ringsAfter : Option Nat := none) : TestM Unit :=
  expectFailure "later" do as who do c.trapsLater name changes ringsAfter

test "after a trap `finally` certifies a moment later, and no timer is lost" do
  let c ← deploy Certified
  c.ringAfter (seconds 100)
  c.trapsLaterAs ada "Ada"
  -- Until then queries prove what was certified before.
  check (← c.provedName ada) == none
  tick 2
  check (← c.provedName ada) == some "Ada"
  -- Another timer that the same part sets comes first.
  c.trapsLaterAs alan "Alan" (ringsAfter := some (seconds 50))
  -- So does a change of another variable, which certifies both.
  c.setLastHash ⟨#[1]⟩
  check (← c.provedName alan) == some "Alan"
  tick 2
  check (← c.getRings) == #[]
  wait (seconds 60) (rounds := 3)
  check (← c.getRings) == #[seconds 50]
  wait (seconds 60) (rounds := 3)
  check (← c.getRings) == #[seconds 50, seconds 100]
  check (← c.provedName alan) == some "Alan"
  -- An upgrade in that moment.
  c.trapsLaterAs ada "Ada Lovelace"
  upgrade c
  check (← c.provedName ada) == some "Ada Lovelace"
  -- However many changes there are, they need no stack, and only one hash of each variable.
  c.setPage ⟨.replicate 1_000_000 0⟩
  c.trapsLaterAs ada "Ada" (changes := 50_000)
  tick 2
  check (← c.provedName ada) == some "Ada"

def takeSnapshot (id : Principal) : TestM ByteArray := as developer do return (← Management.takeCanisterSnapshot { canister_id := id }).id
def loadSnapshot (id : Principal) (snapshot : ByteArray) : TestM Unit := as developer do
  Management.stopCanister { canister_id := id }
  Management.loadCanisterSnapshot { canister_id := id, snapshot_id := snapshot }
  Management.startCanister { canister_id := id }

test "a snapshot that was taken while something waited" do
  let c ← deploy Certified
  c.trapsLaterAs ada "Ada"
  as developer do Management.stopCanister { canister_id := c.canister }
  let snapshot ← takeSnapshot c.canister
  as developer do Management.startCanister { canister_id := c.canister }
  tick 2
  check (← c.provedName ada) == some "Ada"
  loadSnapshot c.canister snapshot
  tick 2
  -- The system has not called again. The next change makes it do that, in `finally` as well.
  check (← c.provedName ada) == none
  c.trapsLaterAs alan "Alan"
  tick 2
  check (← c.provedName ada) == some "Ada"
  check (← c.provedName alan) == some "Alan"

test "calls that trap in every round do not keep timers from running" do
  let c ← deploy Certified
  for n in [10, 20] do c.ringAfter (seconds n)
  let mut calls := #[]
  for _ in [0:30] do
    calls := calls.push (← submit (c.trapsLater "Eve" 1 none))
    -- `advanceTime` of `IC.Test` would first make a round for the call.
    (← replica).advanceTime (seconds 1); tick
  check (← c.getRings) == #[seconds 10, seconds 20]
  for call in calls do expectFailure "later" call.result

test "after a trap `finally` certifies a moment later, by hand as well" do
  let c ← deploy CertifiedByHand
  expectFailure "later" do as ada do c.trapsLater "Ada" 50_000
  expectFailure "does not belong" do c.provedName ada
  tick 2
  check (← c.provedName ada) == some "Ada"
  -- A heartbeat certifies, in the round in which the timer does that as well.
  c.setBeating true
  let mut calls := #[]
  for i in [0:5] do
    calls := calls.push (← as ada do submit (c.trapsLater s!"Ada {i}" 1))
    tick
  tick 3
  for call in calls do expectFailure "later" call.result
  check (← c.provedName ada) == some "Ada 4"
  c.setBeating false
  -- An ordinary change comes before or after the trap, or in the same round. What waits must not undo it.
  for rounds in [1, 2, 3] do
    let name := s!"after {rounds} rounds"
    let trap ← as ada do submit (c.trapsLater name 1)
    tick rounds
    as alan do submit (c.setName name)
    tick 4
    expectFailure "later" trap.result
    check (← c.provedName ada) == some name
    check (← c.provedName alan) == some name
  -- As many calls are open as the system allows, so the timer has to wait for them, and then for its next turn.
  submit (c.deep 500)
  tick 10
  expectFailure "later" do as ada do c.trapsLater "Ada Lovelace" 1
  tick 3
  expectFailure "does not belong" do c.provedName ada
  tick 40; wait (seconds 10) (rounds := 3)
  check (← c.provedName ada) == some "Ada Lovelace"

test "certified variables have a timer, also in a canister that sets none" do
  let c ← deploy CertifiedOnly
  let proved : TestM Nat := do
    let answer ← c.proved
    verify c.canister answer.certificate answer.witness
    return answer.value
  expectFailure "later" do c.trapsLater 1
  check (← proved) == 0
  tick 2
  check (← proved) == 1

def CertifiedTrap.checked (c : CertifiedTrap) : TestM (Nat × Nat) := do
  let answer ← c.proved
  verify c.canister answer.certificate answer.witness
  return answer.value

test "if certifying traps, the timers of the canister go on" do
  let c ← deploy CertifiedTrap
  let pass (n : Nat) : TestM Unit := do for _ in [0:n] do wait (seconds 1) (rounds := 3)
  c.ringAfter 6
  pass 3
  check (← c.timers) == (3, 0)
  expectFailure "later" do c.trapsLater 13
  tick 3
  -- Its hash cannot be made, so queries go on to prove the old value, and changes of the other variable trap.
  check (← c.checked) == (0, 0)
  expectReject "no hash for 13" (c.setOther 1)
  pass 3
  check (← c.timers) == (6, 1)
  -- A value that has a hash repairs it, also in the last part of a method that traps.
  expectFailure "later" do c.trapsLater 1
  tick 3
  check (← c.checked) == (1, 0)
  c.setOther 1
  check (← c.checked) == (1, 1)

test "a snapshot of a canister that runs can be from a moment in which its timer has just been called" do
  let c ← deploy CertifiedTrap
  let trap ← submit (c.trapsLater 1)
  tick
  -- The timer calls the canister, and that call has to wait for others.
  submit (c.keepBusy 8)
  let mut snapshots := #[]
  for _ in [0:8] do
    let snapshot ← takeSnapshot c.canister
    snapshots := snapshots.push (snapshot, (← c.checked).1)
  check (snapshots.map (·.2))[0]? == some 0
  check (snapshots.map (·.2)).back? == some 1
  tick 10
  expectFailure "later" trap.result
  for h : i in [0:snapshots.size] do
    let (snapshot, _) := snapshots[i]
    loadSnapshot c.canister snapshot
    let n := 100 + i
    expectFailure "later" do c.trapsLater n
    tick 3
    check (← c.checked) == (n, 0)

/-
The code that the guide has for clients in JavaScript, in the chapter "Certified answers". `client.mjs` runs it, with DFINITY's library. And that library as
a second opinion about the proofs of the canisters, which the other tests check only with the library's own code.
-/
import IC.Test
import IC.Test.Certified
import Tests.Script
open IC IC.Test
open Lean (Json)

import_canister Certified from Certified
import_canister CertifiedByHand from CertifiedByHand
import_canister CertifiedOnly from CertifiedOnly
import_canister CertifiedTrap from CertifiedTrap
import_canister NotCertified from NotCertified

/-! ## Questions -/

/-- JSON for what it does not have. In JavaScript these bytes are a `Uint8Array`, a `Buffer` of Node.js or a `Principal`. -/
def bytes (contents : ByteArray) (kind := "bytes") : Json := .mkObj [(kind, Base64.encode contents)]
def number (n : Nat) : Json := .mkObj [("number", toString n)]
instance : Repr Json := ⟨fun json _ => json.compress⟩

/-- Labels are bytes here, and not `toLabel`, which is what the canister itself uses. -/
instance : Coe Principal Json := ⟨fun user => bytes user.bytes⟩
instance : Coe UInt32 Json := ⟨fun n => bytes ⟨#[(n >>> 24).toUInt8, (n >>> 16).toUInt8, (n >>> 8).toUInt8, n.toUInt8]⟩⟩

/-- An answer, and whose it has to be. -/
structure Proof where
  canister : Principal
  certificate : ByteArray
  witness : ByteArray
  rootKey : ByteArray

/-- What a function in the guide gives, or the error that it throws. If there is a proof, its first argument is the tree that `verify` makes of that. -/
def ask (client : Script) (name : String) (arguments : Array Json) (proof? : Option Proof := none) (kind := "bytes") : TestM Json := do
  let proof := proof?.elim .null fun p => .mkObj [("canisterId", bytes p.canister.bytes), ("certificate", bytes p.certificate kind),
    ("witness", bytes p.witness kind), ("rootKey", bytes p.rootKey kind)]
  let answer ← client.ask (.mkObj [("name", name), ("arguments", .arr arguments), ("proof", proof)])
  let .ok value := answer.getObjVal? "value" | fail (answer.getObjValD "error").compress
  return value

def startClient : TestM Script := do
  unless ← System.FilePath.pathExists "node/node_modules/.package-lock.json" do fail "First install the packages that this test uses: npm ci --prefix tests/node"
  Script.start "node/client.mjs"

/-- PocketIC's clock starts in 2021, and DFINITY's library compares certificates with the clock of this computer: they can be five minutes old.
The clock cannot go back. -/
def setTime (minutesAgo : Nat := 0) : TestM Unit := do
  let now := (← Std.Time.Timestamp.now).toNanosecondsSinceUnixEpoch.val.toNat
  advanceTime (now - minutes minutesAgo - (← time))
  tick

def ada := user "ada"
def alan := user "alan"

/-! ## Tests -/

def changed (bytes : ByteArray) (i : Nat) : ByteArray := bytes.set! i (bytes[i]! ^^^ 1)
def indexOf (part bytes : ByteArray) : Nat := ((List.range bytes.size).find? fun i => bytes.extract i (i + part.size) == part).getD 0

test "the client in the guide refuses what is not proved" do
  let client ← startClient
  setTime (minutesAgo := 6)
  let c ← deploy Certified
  let other ← deploy Certified
  as ada do c.setName "Ada"
  let old ← c.nameOf ada
  let oldAbsence ← c.nameOf alan
  setTime
  as alan do c.setName "Alan"
  as ada do other.setName "Eve"
  let answer ← c.nameOf ada
  let others ← other.nameOf ada
  let alans ← c.nameOf alan
  let rootKey ← rootKey
  let proof (certificate witness : ByteArray) : Proof := { canister := c.canister, certificate, witness, rootKey }
  let name (proof : Proof) := ask client "lookup" #[.arr #["names", ada]] proof
  expectFailure "past" do name (proof old.certificate old.witness)
  expectFailure "does not belong" do name (proof answer.certificate oldAbsence.witness)
  expectFailure "does not belong" do name (proof answer.certificate (changed answer.witness (indexOf "Ada".toUTF8 answer.witness)))
  expectFailure "does not belong" do name (proof others.certificate others.witness)
  expectFailure "does not prove" do name (proof alans.certificate alans.witness)
  let right := proof answer.certificate answer.witness
  expectFailure "Signature verification failed" do name { right with certificate := changed answer.certificate (answer.certificate.size - 3) }
  expectFailure "Signature verification failed" do name { right with rootKey := changed rootKey (rootKey.size - 1) }
  check (← name right) == bytes "Ada".toUTF8
  check (← ask client "lookup" #[.arr #["names", bytes ada.bytes "buffer"]] right "buffer") == bytes "Ada".toUTF8
  -- It takes nothing for a label that is not one: that would seem to be absent.
  for wrong in [5, bytes ada.bytes "principal"] do expectFailure "a label has to be" do ask client "lookup" #[.arr #["names", wrong]] right
  expectFailure "a label has to be" do ask client "entries" #[.arr #["names"], number 0, number 9] right
  -- A canister that certifies nothing has no bytes in its certificate. No witness may belong to these.
  let c ← upgradeTo NotCertified c
  let some nothing ← c.certificate | fail "no certificate"
  expectFailure "does not belong" do name (proof nothing answer.witness)

/-- What a number is in a hash tree. -/
def leaf (n : Nat) : Json := if let .leaf contents := toHashTree n then bytes contents else .null

test "it finds entries, ranges and numbers, and learns what is not there" do
  let client ← startClient
  setTime
  let c ← deploy Certified
  let rootKey ← rootKey
  let proof (certificate witness : ByteArray) : Proof := { canister := c.canister, certificate, witness, rootKey }
  for (player, score) in [(7, 300), (1, 0), (256, 12), (70_000, 2 ^ 70)] do c.setScore "chess" player score
  c.setScore "go" 7 1
  let scoreOf (game : String) (player : UInt32) : TestM Json := do
    let answer ← c.scoreOf game player
    let score ← ask client "lookup" #[.arr #["games", game, player]] (proof answer.certificate answer.witness)
    if score.isNull then return score else ask client "number" #[score]
  check (← scoreOf "chess" 7) == number 300
  check (← scoreOf "chess" 70_000) == number (2 ^ 70)
  check (← scoreOf "go" 7) == number 1
  for (game, player) in [("chess", 8), ("go", 1), ("poker", 7)] do check (← scoreOf game player) == .null

  let players (game : String) (first last : UInt32) (whyNotMore : String := "") : TestM (List UInt32) := do
    let answer ← c.players game first last
    let entries (first last : UInt32) := ask client "entries" #[.arr #["games", game], first, last] (proof answer.certificate answer.witness)
    check (← entries first last) == .arr (answer.value.map fun (player, score) => .arr #[player, leaf score])
    -- For a question about more players the answer does not do, whether they come before, after or on both sides.
    unless answer.value.isEmpty do
      for (first, last) in [(0, last), (first, 0xffffffff), (0, 0xffffffff)] do expectFailure whyNotMore (entries first last)
    return answer.value.toList.map (·.1)
  check (← players "chess" 2 300 "does not prove") == [7, 256]
  check (← players "chess" 7 7 "something is left out") == [7]
  check (← players "chess" 8 9) == []
  check (← players "poker" 0 9) == []
  check (← players "chess" 9 2) == []
  -- This says nothing about another game, and a game is not a value.
  let answer ← c.players "chess" 2 300
  let chess := proof answer.certificate answer.witness
  expectFailure "does not prove" do ask client "entries" #[.arr #["games", "go"], (0 : UInt32), (9 : UInt32)] chess
  expectFailure "does not prove" do ask client "lookup" #[.arr #["games", "chess"]] chess

  check (← ask client "label64" #[number (2 ^ 32 + 5)]) == bytes ⟨#[0, 0, 0, 1, 0, 0, 0, 5]⟩
  expectFailure "RangeError" (ask client "label64" #[number (2 ^ 64)])

/-- A tree as DFINITY's library has it. -/
def json : HashTree → Json
  | .empty => .arr #[0]
  | .fork left right => .arr #[1, json left, json right]
  | .labeled label tree => .arr #[2, bytes label, json tree]
  | .leaf contents => .arr #[3, bytes contents]
  | .pruned digest => .arr #[4, bytes digest.bytes]

test "DFINITY's library accepts the proofs of all kinds, and reads the same in them" (replica := { applicationSubnets := 2 }) do
  let client ← startClient
  setTime
  let rootKey ← rootKey
  let isSame (canister : Principal) (certificate witness : ByteArray) : TestM Unit := do
    let tree ← verify canister certificate witness
    check (← ask client "tree" #[] (some { canister, certificate, witness, rootKey })) == json tree
  -- On one subnet the certificates have a delegation, on the other they have none.
  let c ← deploy Certified (subnet := 1)
  let ofNobody ← c.nameOf ada; isSame c.canister ofNobody.certificate ofNobody.witness
  as ada do c.setName "Ada"; c.setProfile { name := "Ada", age := 36 }
  as alan do c.setName "Alan"
  for (player, score) in [(7, 300), (1, 0), (256, 12)] do c.setScore "chess" player score
  c.setScore "go" 7 1
  c.mint ada 5
  c.mintIn "go" ada 5
  c.mintIn "go" alan 7
  c.setLastHash ⟨#[1, 2, 3]⟩
  for user in [ada, user "nobody"] do
    let name ← c.nameOf user; isSame c.canister name.certificate name.witness
    let name ← c.nameOrNot user; isSame c.canister name.certificate name.witness
    let name ← c.nameInProfile user; isSame c.canister name.certificate name.witness
    let profile ← c.profileOf user; isSame c.canister profile.certificate profile.witness
    let balance ← c.balanceOf user; isSame c.canister balance.certificate balance.witness
    let balance ← c.balanceIn "go" user; isSame c.canister balance.certificate balance.witness
    let all ← c.together user "go" 7; isSame c.canister all.certificate all.witness
  for (game, first, last) in [("chess", 2, 300), ("chess", 8, 9), ("chess", 0, 9999), ("poker", 0, 9)] do
    let players ← c.players game first last; isSame c.canister players.certificate players.witness
  let rules ← c.rules; isSame c.canister rules.certificate rules.witness
  let some tip ← c.tip | fail "no tip"
  isSame c.canister tip.certificate tip.hash_tree
  let hand ← deploy CertifiedByHand
  let ofNobody ← hand.nameOf ada; isSame hand.canister ofNobody.certificate ofNobody.witness
  as ada do hand.setName "Ada"
  hand.setScore "chess" 7 300
  hand.setScore "chess" 8 1
  let name ← hand.nameOf ada; isSame hand.canister name.certificate name.witness
  let both ← hand.nameAndScore ada "chess" 7; isSame hand.canister both.certificate both.witness
  let one ← deploy CertifiedOnly
  let proved ← one.proved; isSame one.canister proved.certificate proved.witness
  let two ← deploy CertifiedTrap
  let proved ← two.proved; isSame two.canister proved.certificate proved.witness

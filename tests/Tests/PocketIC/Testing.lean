/-
What the library for tests does, where the tests of canisters do not show it already. What it says of tests that are wrong is in `Runner` and `Slips`.
-/
import IC.Test
import IC.Test.Certified
open IC IC.Test
open IC.Test.Internal (Answer)

import_canister Calls from Calls
/-- The same without Lean types. -/
import_canister Untyped from Calls (untyped := true)
import_canister Clock from Timers
import_canister Sys from System
import_canister UntypedSys from System (untyped := true)
import_canister UntypedTypes from Types (untyped := true)
import_canister Safe from "did/safe.did" "did/empty.wasm"
import_canister UntypedSafe from "did/safe.did" "did/empty.wasm" (untyped := true)

def alice := user "alice"

/-! ## Calls -/

test "who calls" do
  let c ← deploy Sys ("x", none)
  let caller : TestM Principal := return (← c.queryInfo).caller
  check (← caller) == .anonymous
  check (← as alice caller) == alice
  as alice do
    check (← c.updateInfo).caller == alice
    check (← as developer caller) == developer
    check (← caller) == alice
  check (← caller) == .anonymous
  expectReject "only a controller" c.forController
  check (← as developer c.forController) == "welcome"
  let sent ← as developer do submit c.forController
  check (← sent.result) == "welcome"
  -- What a canister has signed comes with the message.
  let info : PocketIC.SenderInfo := { signer := c, info := hex! "0304" }
  check (← as alice (info := info) c.attached) == args(c.canister, hex! "0304")

test "users with different names are different" do
  -- After 24 letters, there is no place for the name itself in the principal.
  let names := #["", "a", "b", "".pushn 'a' 24, "".pushn 'a' 25, "".pushn 'a' 26, "".pushn 'a' 25 ++ "b"]
  check (names.map user).toList.eraseDups.length == names.size

test "a query as an update call" do
  let c ← deploy Sys ("x", none)
  check !(← c.queryInfo).replicated
  check (← c.queryInfo.asUpdate).replicated
  check (← c.updateInfo).replicated

test "calls without Lean types" do
  let c ← deploy Untyped
  check (← ask c "add" [.nat 5]) == [.nat 5]
  check (← send c "add" (encodeCandid 5)) == [.nat 10]
  check (← ask c "getCounter" []) == [.nat 10]
  let typed : Calls := Canister.ofId c
  check (← ask typed "add" [.nat 1]) == [.nat 11]
  -- A query is sent as one.
  let c ← deploy UntypedSys (encodeCandid args("x", (none : Option Nat)))
  for (method, isUpdate) in [("queryInfo", false), ("updateInfo", true)] do
    let [.record fields] ← ask c method [] | fail "this gives a record"
    check fields.lookup (Candid.hashFieldName "replicated") == some (.bool isUpdate)

test "values without Lean types" do
  let c ← deploy UntypedTypes
  -- Fields can be in any order.
  let (owner, subaccount) := (("owner", Candid.Value.principalOf alice), ("subaccount", Candid.Value.null))
  let account := Candid.Value.recordOf [owner, subaccount]
  check account == .recordOf [subaccount, owner]
  check (← ask c "account" [account]) == [account]
  -- A message has only those types that its values need.
  check message "(nat)" [.nat 5] (definitions := "type Point = record { x : nat };") == encodeCandid 5
  check message "(principal)" [.principalOf alice] == encodeCandid alice

test "an answer that has to be `.ok`" do
  let c ← deploy Calls
  check (← expectOk (c.excepting 3)) == 3
  expectFailure "tooMany" (expectOk (c.excepting 11))

test "an error anywhere in an answer" do
  let good : Except String Nat := .ok 1
  let bad : Except String Nat := .error "no"
  check Answer.error? args(good, bad) == some "\"no\""
  check Answer.error? bad == some "\"no\""
  check Answer.error? (good, bad) == some "\"no\""
  check Answer.error? [good, bad] == some "\"no\""
  check Answer.error? #[none, some good, some bad] == some "\"no\""
  check Answer.error? (.ok bad : Except String (Except String Nat)) == some "\"no\""
  check Answer.error? #[some [good], none] == none

test "the parts of a text have an order" do
  check mentions "one two three" "one…three"
  check !mentions "one two three" "three…one"
  check !mentions "one two three" "two…two"
  check mentions "one two two three" "two…two…"

test "a long text ends with a whole word" do
  check Internal.beginning "one two three" 9 == "one two"
  check Internal.beginning "one two three" 13 == "one two three"
  -- Unless the word is very long itself.
  check Internal.beginning ("a " ++ "".pushn 'b' 200) 100 == "a " ++ "".pushn 'b' 98

test "`attempt` gives the response, and `try` catches the same" do
  let c ← deploy Calls
  let .error response ← attempt c.trapping | fail "it traps"
  check response.errorCode == "CanisterCalledTrap"
  check (← attempt (c.add 1)) matches .ok 1
  let caught ← try c.trapping; pure "" catch e => pure (toString e)
  check caught == "`trapping` trapped, called by the anonymous user: nor of this"
  -- But neither catches a failure of the test.
  for wrong in [discard <| attempt (α := Unit) (fail "wrong"), try fail "wrong" catch _ => pure ()] do
    expectFailure "wrong" wrong

def parse (text : String) : Except String Nat := if let some n := text.toNat? then .ok n else .error s!"{text} is no number"

test "functions whose errors are texts are steps too" do
  let five ← parse "5"
  check five == 5
  check (← parse "6") == 6
  check (← try parse "six" catch _ => pure 0) == 0
  parse "7"
  let wrong : List (TestM Unit) := [discard <| parse "seven", parse "seven", do parse "seven", do check (← parse "seven") == 7]
  for act in wrong do expectFailure "seven is no number" act
  expectFailure "eight is no number" (parse "eight")

test "`verify` refuses a tree that is not made as `HashTree.fork` asks for" do
  let c ← deploy Sys ("x", none)
  let certified (tree : HashTree) : TestM HashTree := do
    c.certify tree.rootHash
    tick
    let some certificate ← c.certificate | fail "there is no certificate"
    verify c certificate tree.toCbor
  let label (name : String) (tree : HashTree) : HashTree := .labeled name.toUTF8 tree
  let (a, b) := (label "a" (.leaf "1".toUTF8), label "b" (.leaf "2".toUTF8))
  for tree in [.fork a b, a, label "c" (.fork a b), .fork a (.pruned b.digest), .empty] do check (← certified tree).toCbor == tree.toCbor
  for tree in [.fork a .empty, .fork .empty b, label "c" (.fork a .empty), .fork a (label "b" (.fork .empty b)), .fork (.fork a .empty) b] do
    expectFailure "one side of a fork" (certified tree)

test "comparisons" do
  let (one, two) := (1, 2)
  check one != two
  check one < two
  check one ≤ two
  check one ≤ one
  check two > one
  check two ≥ one
  check two ≥ two
  let wrong : List (TestM Unit) := [do check one == two, do check one != one, do check two < one, do check one < one, do check two ≤ one,
    do check one > two, do check one > one, do check one ≥ two]
  for act in wrong do
    let fails := (← act.outcome) matches .error (.check ..)
    check fails

test "loops with a million rounds" do
  let mut sum := 0
  for i in [0:1_000_000] do sum := sum + i
  while sum % 1_000_000 != 0 do sum := sum + 1
  check sum == 500_000_000_000
  for h : i in [0:1_000_000] do if i == 999_999 then check i < 1_000_000

test "an array that grows in a loop is not copied in each round" do
  let start ← IO.monoMsNow
  let mut numbers := #[]
  for i in [0:200_000] do numbers := numbers.push i
  check numbers.size == 200_000
  check (← IO.monoMsNow) - start < 10_000

test "steps that run at the same time" do
  -- These two wait for each other.
  let (a, b) := (← IO.Promise.new (α := Nat), ← IO.Promise.new (α := Nat))
  let both ← concurrently #[do a.resolve 1; return b.result?.get, do b.resolve 2; return a.result?.get]
  check both == #[some 2, some 1]
  let running ← IO.mkRef 0
  let results ← concurrently (atMost := 3) <| (Array.range 12).map fun i => do
    running.modify (· + 1)
    let now ← running.get
    IO.sleep (if i % 2 == 0 then 30 else 10)
    running.modify (· - 1)
    return (i, now)
  check results.map (·.1) == .range 12
  check results.all (·.2 ≤ 3)
  check (← concurrently #[return 5] (atMost := 0)) == #[5]

test "several calls at the same time" do
  let c ← deploy Calls
  let counts ← concurrently (.replicate 20 (c.add 1)) (atMost := 5)
  check sorted counts == (Array.range 20).map (· + 1)

test "steps with names" do
  let c ← deploy Calls
  step "one" do check (← c.add 5) == 5
  step "two" do check (← c.getCounter) == 5

/-! ## Canisters -/

test "cycles, and settings" do
  let c ← deploy Clock (cycles := 5_000_000_000_000) (settings := { controllers := some #[alice, developer] })
  let left ← cycles c
  check left ≤ 5_000_000_000_000
  check left > 4_000_000_000_000
  let status ← as alice (Management.canisterStatus { canister_id := c })
  check sorted status.settings.controllers == sorted #[alice, developer]

test "what looks like a slip and is none" do
  -- Another function can end with a comparison.
  check Id.run do
    let mut sum := 0
    for n in [1, 2, 3] do sum := sum + n
    sum == 6
  -- An instance needs no name, and a value that nobody uses does no harm.
  let _ : ToString Nat := ⟨fun n => "#".pushn '|' n⟩
  let _ := 5
  check toString 3 == "#|||"
  as alice do
    let mut (a, b) := (1, 2)
    (a, b) := (b, a)
    check (a, b) == (2, 1)
  -- Fields can have the names of variables.
  let limit := 10
  check (← (← deploy Calls).excepting 11) matches .error (.tooMany (limit := 10))
  check limit matches (10 : Nat)

test "checks with a proof" do
  let xs := #[1, 2]
  if h : 1 < xs.size then check xs[1]'h == 2
  for h : i in [0:xs.size] do check xs[i] == i + 1

test "quotes in an error" do
  let say (text : String) : TestM (Except String Nat) := return .error text
  expectFailure "no \"pear\"…\n2" (say "there is no \"pear\":\n2")

test "whoever deploys a canister can change it" do
  let c ← as alice (deploy Clock)
  check (← as alice (Management.canisterStatus { canister_id := c })).settings.controllers == #[alice]
  -- Without `as` this is alice too.
  upgrade c
  expectReject "Only controllers of canister" (as developer (upgrade c))
  -- The settings can name others, and then the first of them does it.
  let c ← deploy Clock (settings := { controllers := some #[user "bob", alice] })
  upgrade c
  check (← as alice (Management.canisterStatus { canister_id := c })).settings.controllers.qsort (compare · · == .lt) == sorted #[alice, user "bob"]
  -- But it is the developer, if that is one of them.
  let c ← deploy Clock (settings := { controllers := some #[alice, developer] })
  let { recent_changes, .. } ← Management.canisterInfo { canister_id := c, num_requested_changes := some 5 }
  check recent_changes.map (·.origin) == .replicate 2 (.from_user developer)

test "a canister as an argument" do
  let c ← deploy Clock
  let safe ← deploy Safe c
  reinstall safe c
  upgrade safe (arguments := some c)
  let safe ← upgradeTo Safe safe (arguments := some c)
  -- Its module is empty.
  expectReject "has no query method 'owner'" safe.owner
  let safe ← deploy UntypedSafe (encodeCandid (c : Principal))
  expectReject "has no query method 'owner'" (ask safe "owner" [])

test "stable memory, and logs" do
  let c ← deploy Sys ("x", none)
  c.writeRegion 0 0 "hello".toUTF8
  -- Before region 0 there are the page that says where the regions are, and the 128 pages of region 254, with the names of the variables.
  check (← stableMemory c).extract (129 * 65536) (129 * 65536 + 5) == "hello".toUTF8
  c.prints
  check (← logs c).contains "println"
  -- Alice could not read them herself.
  check (← as alice (logs c)) == (← logs c)
  expectReject "not allowed to access canister logs" (as alice (Management.fetchCanisterLogs { canister_id := c }))

/-- Whether the canister has this module. -/
def runs (canister_id : Principal) (program : Program) : TestM Bool := do
  let status ← as developer (Management.canisterStatus { canister_id })
  return status.module_hash == some (sha256 (← program.code))

test "programs with 32-bit and with 64-bit addresses" do
  check (← Clock.wasm64.addressBits) == 64
  check (← Clock.wasm32.addressBits) == 32
  let c ← deploy Clock (program := Clock.wasm64)
  check (← runs c Clock.wasm64)
  -- The canister keeps the program that it has, until it gets another one.
  upgrade c
  check (← runs c Clock.wasm64)
  let c ← upgradeTo Clock c (program := Clock.wasm32)
  check (← runs c Clock.wasm32)
  upgrade c
  check (← runs c Clock.wasm32)
  reinstall c
  check (← runs c Clock.wasm32)

test "a program in a directory" do
  let some directory := (← Clock.wasm32.path).parent | fail "it has one"
  let c ← deploy Clock (program := ← Program.load directory)
  check (← runs c Clock.wasm32)
  IO.FS.withTempDir fun directory => do
    IO.FS.writeFile (directory / "main.did") "service : { get : () -> (nut) }"
    expectFailure "nut" (Program.load directory)

test "upgrades with an argument, and with options" do
  let c ← deploy Sys ("x", none)
  upgrade c (arguments := some ("y", none))
  check (← c.getLog).back? == some "post_upgrade y"
  -- Its `post_upgrade` takes less than its `canister_init`, and the interface does not say that.
  upgrade c (message := encodeCandid "z")
  check (← c.getLog).back? == some "post_upgrade z"
  let c ← upgradeTo Sys c (arguments := some ("a", none))
  check (← c.getLog).back? == some "post_upgrade a"
  expectReject "did not save its state" (upgrade c (options := some { skip_pre_upgrade := some true }))

/-- A module with a section of this size, which means nothing. -/
def padded (wasm : ByteArray) (size : Nat) : ByteArray := Id.run do
  let content := "\x07padding".toUTF8 ++ .mk (.replicate size 0)
  let mut length := ByteArray.empty
  let mut rest := content.size
  while rest ≥ 128 do
    length := length.push (rest % 128 + 128).toUInt8
    rest := rest / 128
  return wasm ++ .mk #[0] ++ length.push rest.toUInt8 ++ content

test "a module of more than 2 MB, which goes in pieces" do
  let usual := Canister.program Clock
  let file := (← IO.FS.createTempDir) / "large.wasm"
  IO.FS.writeBinFile file (padded (← usual.code) 3_000_000)
  let large : Program := { usual with main? := none, file := ("", file.toString) }
  let c ← deploy Clock (program := large)
  c.many 3
  wait (seconds 1)
  let c ← upgradeTo Clock c (program := large)
  check (← c.getTurns) == 3
  IO.FS.removeDirAll (file.parent.getD ".")

test "canisters with ids of mainnet, and one that is installed anew" (replica := { nns := true }) do
  let ledger ← deploy Clock (id := principal! "ryjl3-tyaaa-aaaaa-aaaba-cai")
  let bitcoin ← deploy Clock (id := principal! "mxzaz-hqaaa-aaaar-qaada-cai")
  check ledger.canister.toText == "ryjl3-tyaaa-aaaaa-aaaba-cai"
  bitcoin.many 3
  wait (seconds 1)
  check (← bitcoin.getTurns) == 3
  reinstall bitcoin
  check (← bitcoin.getTurns) == 0

/-! ## The management canister -/

test "the methods of the management canister that a user can call" do
  let c ← deploy Clock
  let canister_id : Principal := c
  as developer do
    check (← Management.canisterStatus { canister_id }).status == .running
    check (← Management.canisterInfo { canister_id }).controllers == #[developer]
    check (← Management.fetchCanisterLogs { canister_id }).canister_log_records.size == 0
    let hash ← Management.uploadChunk { canister_id, chunk := "x".toUTF8 }
    check (← Management.storedChunks { canister_id }) == #[hash]
    Management.clearChunkStore { canister_id }
    let snapshot ← Management.takeCanisterSnapshot { canister_id }
    check (← Management.listCanisterSnapshots { canister_id }).map (·.id) == #[snapshot.id]
    Management.stopCanister { canister_id }
    check (← Management.canisterStatus { canister_id }).status == .stopped
    Management.startCanister { canister_id }
    let before ← cycles c
    Management.provisionalTopUpCanister { canister_id, amount := 10 ^ 15 }
    check (← cycles c) > before + 9 * 10 ^ 14
    Management.updateSettings { canister_id, settings := { controllers := some #[alice] } }
  expectReject "Only the controllers of the canister" (as developer (Management.uninstallCode { canister_id }))
  as alice (Management.uninstallCode { canister_id })
  expectReject "no Wasm module" c.getTurns

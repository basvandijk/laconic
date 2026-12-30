/-
Certificates: some that the tests sign themselves, of which everything is right but one thing, and recorded ones of the Internet Computer and of PocketIC.

`certificates` has the recorded ones. The first six of `recorded` are answers of the mainnet to `read_state`, from the tests of the agent for Rust
(https://github.com/dfinity/agent-rs, `ic-agent/src/agent/agent_test`), which also say what is right. The others are from PocketIC 16.1.0.
-/
import IC.Agent.Certificate
import Tests.Bls12381.Signature
import Tests.HashTree

namespace Tests.Certificate
open IC
open Tests.Bls12381 (publicKey sign)
open Tests.Signatures (firstWrong flip numberBytes)
open Tests.HashTree (cborOf leb128)

/-- Ends the test with what is wrong. -/
private def wrong (what : String) : IO α := throw (.userError what)
private def orWrong (what : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => wrong s!"{what}: {e}"
/-- Ends the test unless this is refused, and for this reason. -/
private def isRefused (what reason : String) : Except String α → IO Unit
  | .ok _ => wrong s!"{what} is accepted"
  | .error message => unless message.contains reason do wrong s!"{what} is refused for another reason: {message}"

/-! ## Certificates of our own

The root subnet and another one have keys that are known here. -/

private def rootSecret : Nat := 0x2b7e151628aed2a6abf7158809cf4f3c2b7e151628aed2a6abf7158809cf4f3c
private def subnetSecret : Nat := 0x3243f6a8885a308d313198a2e03707344a4093822299f31d0082efa98ec4e6c8

private def der (secret : Nat) : ByteArray := IC.Certificate.derPrefix ++ publicKey secret
private def rootKey : Except String Bls12381.PublicKey := IC.Certificate.publicKey (der rootSecret)

private def subnet : ByteArray := hex! "0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c02"
private def otherSubnet : ByteArray := subnet.set! 0 0

private def canister (n : Nat) : Principal := (Principal.ofBytes? (numberBytes n 8 ++ ⟨#[1, 1]⟩)).get!

/-- A time in nanoseconds, at which the certificates here are made. -/
private def now : Nat := 1700000000 * 10 ^ 9
private def minutes (n : Nat) : Nat := n * 60 * 10 ^ 9
private def days (n : Nat) : Nat := n * 24 * 60 * 60 * 10 ^ 9

/-- A tree with these labels, which have to be in ascending order. -/
private def node (parts : List (ByteArray × IC.HashTree)) : IC.HashTree :=
  match parts.map fun (label, tree) => IC.HashTree.labeled label tree with
  | [] => .empty
  | tree :: trees => trees.foldl .fork tree

private def time (nanoseconds : Nat) : ByteArray × IC.HashTree := ("time".toUTF8, .leaf ⟨(leb128 nanoseconds).toArray⟩)

private def ranges (pairs : List (Nat × Nat)) : IC.HashTree :=
  .leaf (Cbor.encode (.tagged 55799 (.array (pairs.map fun (first, last) => .array [.bytes (canister first).bytes, .bytes (canister last).bytes]))))

/-- The tree that the root subnet signs for a delegation, with the ranges at the newer path, in parts that begin with these canisters. -/
private def delegationTree (parts : List (List (Nat × Nat))) (key : IC.HashTree := .leaf (der subnetSecret)) (made := now) : IC.HashTree := node [
  ("canister_ranges".toUTF8, node [(subnet, node (parts.map fun pairs => ((canister pairs.head!.1).bytes, ranges pairs)))]),
  ("subnet".toUTF8, node [(subnet, node [("public_key".toUTF8, key)])]),
  time made]

/-- The same with the ranges at the older path. -/
private def oldDelegationTree (pairs : List (Nat × Nat)) : IC.HashTree := node [
  ("subnet".toUTF8, node [(subnet, node [("canister_ranges".toUTF8, ranges pairs), ("public_key".toUTF8, .leaf (der subnetSecret))])]),
  time now]

private def write (tree : IC.Cbor) (signature : ByteArray) (delegation : Option (ByteArray × ByteArray) := none) : ByteArray :=
  Cbor.encode (.tagged 55799 (.map ([("tree", tree), ("signature", .bytes signature)] ++ match delegation with
    | none => []
    | some (subnet, certificate) => [("delegation", .map [("subnet_id", .bytes subnet), ("certificate", .bytes certificate)])])))

private def signed (tree : IC.HashTree) (secret : Nat) : ByteArray := sign secret ("\x0dic-state-root".toUTF8 ++ tree.rootHash)
private def certify (tree : IC.HashTree) (secret : Nat) (delegation : Option (ByteArray × ByteArray) := none) : ByteArray :=
  write (cborOf tree) (signed tree secret) delegation

/-- The tree of a certificate in which something was asked for. -/
private def answer (made := now) : IC.HashTree := node [("reply".toUTF8, .leaf "yes".toUTF8), time made]

/-- A certificate of the subnet, with a delegation for this tree. -/
private def delegated (tree : IC.HashTree) (made := now) : ByteArray := certify (answer made) subnetSecret (some (subnet, certify tree rootSecret))

private def verify (certificate : ByteArray) (who := canister 5) (at_ := now) : Except String IC.Certificate := do
  IC.Certificate.verify certificate (← rootKey) who at_

private def isRight (what : String) (certificate : ByteArray) (who := canister 5) (at_ := now) : IO Unit := do
  let c ← orWrong what (verify certificate who at_)
  unless c.tree.lookup ["reply".toUTF8] == .found "yes".toUTF8 do wrong s!"{what}: another answer"

private def isWrong (what reason : String) (certificate : ByteArray) (who := canister 5) (at_ := now) : IO Unit :=
  isRefused what reason (verify certificate who at_)

def right : IO Unit := do
  isRight "a certificate of the root subnet" (certify answer rootSecret)
  for (what, tree) in [("at the newer path", delegationTree [[(5, 5)]]), ("at the older path", oldDelegationTree [(5, 5)]),
      ("at the newer path, in several parts", delegationTree [[(1, 2), (4, 6)], [(8, 9)]]), ("at the older path, several", oldDelegationTree [(1, 2), (4, 6), (8, 9)])] do
    isRight s!"a delegation with its ranges {what}" (delegated tree)
  for tree in [delegationTree [[(10, 20), (30, 40)], [(50, 60), (70, 70)], [(80, 90)]], oldDelegationTree [(10, 20), (30, 40), (50, 60), (70, 70), (80, 90)]] do
    for n in [10, 15, 20, 30, 40, 50, 60, 70, 80, 90] do isRight s!"canister {n}, which is in a range" (delegated tree) (canister n)
    for n in [0, 9, 21, 29, 41, 49, 61, 69, 71, 79, 91, 2 ^ 64 - 1] do isWrong s!"canister {n}, which is in no range" "responsible" (delegated tree) (canister n)
  isRight "a delegation of 30 days ago" (certify answer subnetSecret (some (subnet, certify (delegationTree [[(5, 5)]] (made := now - days 30)) rootSecret)))
  isRight "a certificate of five minutes ago" (certify (answer (now - minutes 5)) rootSecret)
  isRight "a certificate of five minutes ago with a delegation" (delegated (delegationTree [[(5, 5)]]) (now - minutes 5))
  -- The clock of the client may be five minutes behind.
  isRight "a certificate of five minutes after now" (certify (answer (now + minutes 5)) rootSecret)
  isRight "a delegation of five minutes after now"
    (certify answer subnetSecret (some (subnet, certify (delegationTree [[(5, 5)]] (made := now + minutes 5)) rootSecret)))
  -- If there are ranges at both paths, a canister can be in either.
  let both := delegated (node [("canister_ranges".toUTF8, node [(subnet, node [((canister 1).bytes, ranges [(1, 2)])])]),
    ("subnet".toUTF8, node [(subnet, node [("canister_ranges".toUTF8, ranges [(8, 9)]), ("public_key".toUTF8, .leaf (der subnetSecret))])]), time now])
  for n in [1, 2, 8, 9] do isRight s!"canister {n} with ranges at both paths" both (canister n)
  for n in [0, 5, 10] do isWrong s!"canister {n} with ranges at both paths" "responsible" both (canister n)
  -- The order of principals is that of their bytes, also if one has more of them.
  let longer (n : Nat) : Principal := (Principal.ofBytes? ((canister n).bytes.push 0)).get!
  isRight "a longer principal between the ends of a range" (delegated (delegationTree [[(5, 6)]])) (longer 5)
  isWrong "a longer principal after the end of a range" "responsible" (delegated (delegationTree [[(5, 6)]])) (longer 6)

/-- The certificate of a delegation can show more than one subnet. Then the key and the canisters of the one that has signed count, and not those of the
other. -/
def twoSubnets : IO Unit := do
  let subnets := [(otherSubnet, subnetSecret + 1, 7), (subnet, subnetSecret, 5)]
  let ranges (older : Bool) (n : Nat) := if older then [("canister_ranges".toUTF8, ranges [(n, n)])] else []
  for older in [false, true] do
    let tree := node <| (if older then [] else [("canister_ranges".toUTF8, node (subnets.map fun (id, _, n) => (id, node [((canister n).bytes, Certificate.ranges [(n, n)])])))]) ++
      [("subnet".toUTF8, node (subnets.map fun (id, secret, n) => (id, node (ranges older n ++ [("public_key".toUTF8, .leaf (der secret))])))), time now]
    for (id, secret, n) in subnets do
      let by_ (signer : Nat) := certify answer signer (some (id, certify tree rootSecret))
      isRight "a delegation that also shows another subnet" (by_ secret) (canister n)
      for (other, signer, m) in subnets do if other != id then
        isWrong "the signature of the other subnet in a delegation" "signature" (by_ signer) (canister n)
        isWrong "a canister of the other subnet in a delegation" "responsible" (by_ secret) (canister m)
        isWrong "the other subnet in a delegation, for its own canister" "responsible" (by_ signer) (canister m)

/-- Other limits for the age than the usual ones. -/
def ages : IO Unit := do
  let verify (certificate : ByteArray) (maxAge := minutes 5) (maxDelegationAge := days 30) := do
    IC.Certificate.verify certificate (← rootKey) (canister 5) now maxAge maxDelegationAge
  for limit in [0, minutes 1, days 1, days 40] do
    let old (age : Nat) := certify (answer (now - age)) rootSecret
    discard <| orWrong s!"a certificate as old as the limit {limit}" (verify (old limit) (maxAge := limit))
    isRefused s!"a certificate that is older than the limit {limit}" "seconds old" (verify (old (limit + 1)) (maxAge := limit))
    let old (age : Nat) := certify answer subnetSecret (some (subnet, certify (delegationTree [[(5, 5)]] (made := now - age)) rootSecret))
    discard <| orWrong s!"a delegation as old as the limit {limit}" (verify (old limit) (maxDelegationAge := limit))
    isRefused s!"a delegation that is older than the limit {limit}" "seconds old" (verify (old (limit + 1)) (maxDelegationAge := limit))

def refused : IO Unit := do
  let delegation := delegationTree [[(5, 5)]]
  -- Who has signed.
  isWrong "a certificate that another subnet has signed" "signature" (certify answer subnetSecret)
  isWrong "a signature for another purpose" "signature" (write (cborOf answer) (sign rootSecret ("\x0aic-request".toUTF8 ++ answer.rootHash)))
  isWrong "a signature without a purpose" "signature" (write (cborOf answer) (sign rootSecret answer.rootHash))
  isWrong "the signature of another tree" "signature" (write (cborOf (node [("reply".toUTF8, .leaf "no".toUTF8), time now])) (signed answer rootSecret))
  isWrong "an empty signature" "signature" (write (cborOf answer) .empty)
  isWrong "a delegation, but the signature of the root subnet" "signature" (certify answer rootSecret (some (subnet, certify delegation rootSecret)))
  isWrong "a delegation that the subnet has signed itself" "signature" (certify answer subnetSecret (some (subnet, certify delegation subnetSecret)))
  -- For whom.
  isWrong "the delegation of another subnet" "responsible" (certify answer subnetSecret (some (otherSubnet, certify delegation rootSecret)))
  isWrong "a delegation without ranges" "responsible" (delegated (delegationTree []))
  isWrong "a delegation with empty ranges" "responsible" (delegated (oldDelegationTree []))
  let .fork (.fork (.labeled first canisters) subnets) made := delegation | wrong "the shape of the tree"
  isWrong "a delegation without what is in its ranges" "responsible" (delegated (.fork (.fork (.labeled first (.pruned canisters.digest)) subnets) made))
  isWrong "a delegation that hides its ranges" "responsible" (delegated (.fork (.fork (.pruned (IC.HashTree.labeled first canisters).digest) subnets) made))
  let .fork (.fork (.labeled first (.labeled id (.fork part other))) subnets) made := delegationTree [[(1, 2)], [(4, 6)]] | wrong "the shape of the tree"
  isWrong "a delegation that hides the part with the canister" "responsible"
    (delegated (.fork (.fork (.labeled first (.labeled id (.fork part (.pruned other.digest)))) subnets) made))
  -- The key of the subnet.
  isWrong "a delegation with nothing for the key" "does not show" (delegated (delegationTree [[(5, 5)]] .empty))
  isWrong "a delegation that hides the key" "does not show" (delegated (delegationTree [[(5, 5)]] (.pruned (IC.HashTree.leaf (der subnetSecret)).digest)))
  isWrong "a key without its prefix" "not the public key" (delegated (delegationTree [[(5, 5)]] (.leaf (publicKey subnetSecret))))
  for i in [0:IC.Certificate.derPrefix.size] do
    isRefused s!"a key with another byte {i}" "not the public key" (IC.Certificate.publicKey (flip (der subnetSecret) (8 * i)))
  isWrong "a key that is too long" "not valid" (delegated (delegationTree [[(5, 5)]] (.leaf ((der subnetSecret).push 0))))
  isWrong "a key that is infinity" "not valid" (delegated (delegationTree [[(5, 5)]] (.leaf (IC.Certificate.derPrefix ++ ⟨#[0xc0] ++ .replicate 95 0⟩))))
  -- A delegation may not have one itself, or a subnet could speak for others.
  let nested := certify delegation subnetSecret (some (subnet, certify delegation rootSecret))
  isWrong "a delegation with a delegation" "has a delegation itself" (certify answer subnetSecret (some (subnet, nested)))
  -- When.
  isWrong "a certificate that is too old" "seconds old" (certify (answer (now - minutes 5 - 1)) rootSecret)
  isWrong "a certificate that is too old, with a delegation" "seconds old" (delegated delegation (now - minutes 5 - 1))
  isWrong "a delegation that is too old" "seconds old"
    (certify answer subnetSecret (some (subnet, certify (delegationTree [[(5, 5)]] (made := now - days 30 - 1)) rootSecret)))
  isWrong "a certificate from the future" "after now" (certify (answer (now + minutes 5 + 1)) rootSecret)
  isWrong "a delegation from the future" "after now"
    (certify answer subnetSecret (some (subnet, certify (delegationTree [[(5, 5)]] (made := now + minutes 5 + 1)) rootSecret)))
  isWrong "a time in milliseconds" "nanoseconds since 1970" (certify answer rootSecret) (at_ := now / 10 ^ 6)
  let .fork reply (.labeled label (.leaf made)) := answer | wrong "the shape of the tree"
  let last := made.size - 1
  for (what, bytes) in [("is cut off", made.extract 0 last), ("goes on", made.set! last (made[last]! ||| 128)), ("has something after it", made.push 0),
      ("is empty", .empty), ("has another number before it", ByteArray.mk #[1] ++ made)] do
    isWrong s!"a certificate whose time {what}" "LEB128" (certify (.fork reply (.labeled label (.leaf bytes))) rootSecret)
  isWrong "a certificate without a time" "does not show" (certify (node [("reply".toUTF8, .leaf "yes".toUTF8)]) rootSecret)
  isWrong "a certificate that hides its time" "does not show" (certify (.fork reply (.pruned (IC.HashTree.labeled label (.leaf made)).digest)) rootSecret)

/-- What has another form than a certificate. -/
def forms : IO Unit := do
  let (tree, signature) := (cborOf answer, signed answer rootSecret)
  let encode (entries : List (String × IC.Cbor)) := Cbor.encode (.tagged 55799 (.map entries))
  let whole := [("tree", tree), ("signature", IC.Cbor.bytes signature)]
  isRight "a certificate" (encode whole)
  isRight "a certificate with its entries in another order" (encode whole.reverse)
  let delegation := delegationTree [[(5, 5)]]
  let entries := [("tree", tree), ("signature", IC.Cbor.bytes (signed answer subnetSecret))]
  isRight "a delegation with its entries in another order"
    (encode (entries ++ [("delegation", .map [("certificate", .bytes (certify delegation rootSecret)), ("subnet_id", .bytes subnet)])]))
  let withRanges (ranges : IC.Cbor) := delegated (node [
    ("subnet".toUTF8, node [(subnet, node [("canister_ranges".toUTF8, .leaf (Cbor.encode ranges)), ("public_key".toUTF8, .leaf (der subnetSecret))])]), time now])
  let five := IC.Cbor.bytes (canister 5).bytes
  let range := IC.Cbor.array [.array [five, five]]
  isRight "ranges with a tag" (withRanges (.tagged 55799 range))
  isRight "ranges without a tag" (withRanges range)
  for (what, reason, ranges) in [("ranges with another tag", "an array", IC.Cbor.tagged 55800 range), ("ranges with two tags", "an array", .tagged 55799 (.tagged 55799 range)),
      ("a range with one end", "two ends", .array [.array [five]]), ("a range with three ends", "two ends", .array [.array [five, five, five]]),
      ("a range with numbers", "two ends", .array [.array [.nat 5, .nat 5]]), ("a range without a list", "two ends", .array [five, five])] do
    isWrong what reason (withRanges ranges)
  isRight "a certificate without a tag" (Cbor.encode (.map whole))
  isWrong "a certificate with another tag" "map" (Cbor.encode (.tagged 55800 (.map whole)))
  isWrong "a certificate with two tags" "map" (Cbor.encode (.tagged 55799 (.tagged 55799 (.map whole))))
  isWrong "a certificate without a signature" "no signature" (encode (whole.take 1))
  isWrong "a certificate without a tree" "no tree" (encode (whole.drop 1))
  isWrong "a certificate with something else" "extra" (encode (whole ++ [("extra", .nat 0)]))
  isWrong "a certificate with two trees" "twice" (encode (whole ++ whole.take 1))
  isWrong "a certificate with a text as its signature" "no signature" (encode [("tree", tree), ("signature", .text "")])
  isWrong "a list" "map" (Cbor.encode (.tagged 55799 (.array [tree, .bytes signature])))
  isWrong "something after a certificate" "after the CBOR" ((encode whole).push 0)
  isWrong "a delegation that is no map" "delegation" (encode (whole ++ [("delegation", .nat 0)]))
  isWrong "a delegation without a certificate" "delegation" (encode (whole ++ [("delegation", .map [("subnet_id", .bytes subnet)])]))
  isWrong "a delegation with something else" "delegation"
    (encode (whole ++ [("delegation", .map [("subnet_id", .bytes subnet), ("certificate", .bytes .empty), ("extra", .nat 0)])]))
  isWrong "an empty delegation" "CBOR" (encode (whole ++ [("delegation", .map [("subnet_id", .bytes subnet), ("certificate", .bytes .empty)])]))
  isWrong "nothing" "CBOR" .empty

/-- If the hash of a part that is left out could have another size, a signature would fit several trees: some bytes of the hash could become a part
of the label, or of the other hash in a fork. -/
def shiftedHashes : IO Unit := do
  let signature := signed answer rootSecret
  let .fork left right := answer | wrong "the shape of the tree"
  let hidden (hash : ByteArray) : IC.Cbor := .array [.nat 4, .bytes hash]
  let hash := (IC.HashTree.leaf "yes".toUTF8).rootHash
  for shift in [1, 31, 32] do
    let (label, rest) := ("reply".toUTF8 ++ hash.extract 0 shift, hash.extract shift 32)
    unless sha256 ("\x13ic-hashtree-labeled".toUTF8 ++ label ++ rest) == left.rootHash do wrong "with a longer label the hash should be the same"
    isWrong s!"a hash without its first {shift} bytes" "a hash of" (write (.array [.nat 1, .array [.nat 2, .bytes label, hidden rest], cborOf right]) signature)
  isWrong "a tree that shows nothing" "does not show" (write (cborOf (.fork (.pruned left.digest) (.pruned right.digest))) signature)
  let hashes := left.rootHash ++ right.rootHash
  for size in [0, 31, 33, 40, 64] do
    isWrong s!"hashes of {size} and {64 - size} bytes" "a hash of" (write (.array [.nat 1, hidden (hashes.extract 0 size), hidden (hashes.extract size 64)]) signature)

/-! ## Witnesses -/

/-- What a canister has certified, with a witness. -/
def witnesses : IO Unit := do
  let label (name : String) (tree : IC.HashTree) : IC.HashTree := .labeled name.toUTF8 tree
  let leaf (contents : String) : IC.HashTree := .leaf contents.toUTF8
  let whole := IC.HashTree.fork (label "a" (leaf "1")) (label "b" (leaf "2"))
  let state (data : ByteArray) (who := canister 5) := node [("canister".toUTF8, node [(who.bytes, node [("certified_data".toUTF8, .leaf data)])]), time now]
  let certified (tree : IC.HashTree) (who := canister 5) := certify (state tree.rootHash who) rootSecret
  let verify (certificate witness : ByteArray) (at_ := now) := do IC.Certificate.verifyWitness certificate witness (← rootKey) (canister 5) at_
  let part := IC.HashTree.fork (label "a" (leaf "1")) (.pruned (label "b" (leaf "2")).digest)
  for tree in [whole, part, .pruned whole.digest, .empty, leaf "5"] do
    unless (← orWrong "a witness" (verify (certified tree) tree.toCbor)) == tree do wrong "the tree in a witness is another one"
    -- DFINITY's ledgers write it without the tag.
    unless (← orWrong "a witness without a tag" (verify (certified tree) (tree.pushCbor .empty))) == tree do wrong "without a tag the tree in a witness is another one"
  let delegated := certify (state whole.rootHash) subnetSecret (some (subnet, certify (delegationTree [[(5, 5)]]) rootSecret))
  discard <| orWrong "a witness for a certificate with a delegation" (verify delegated whole.toCbor)
  isRefused "the witness of another tree" "does not belong" (verify (certified whole) (label "a" (leaf "1")).toCbor)
  isRefused "the certificate of another canister" "does not show" (verify (certified whole (canister 6)) whole.toCbor)
  -- A canister that has certified nothing has no bytes there.
  for data in [ByteArray.empty, whole.rootHash.extract 0 1, whole.rootHash.extract 0 31, whole.rootHash.push 0, whole.rootHash ++ whole.rootHash] do
    isRefused s!"a witness for {data.size} bytes" "does not belong" (verify (certify (state data) rootSecret) whole.toCbor)
  isRefused "an old certificate" "seconds old" (verify (certified whole) whole.toCbor (now + minutes 5 + 1))
  for limit in [0, minutes 1, days 1] do
    let verify (at_ : Nat) := do IC.Certificate.verifyWitness (certified whole) whole.toCbor (← rootKey) (canister 5) at_ (maxAge := limit)
    discard <| orWrong s!"a witness as old as the limit {limit}" (verify (now + limit))
    isRefused s!"a witness that is older than the limit {limit}" "seconds old" (verify (now + limit + 1))
  isRefused "a witness with another tag" "not a hash tree" (verify (certified whole) (hex! "d9d9f6" ++ whole.pushCbor .empty))
  isRefused "something after a witness" "after the CBOR" (verify (certified whole) (whole.toCbor.push 0))
  -- The lookups take for granted that labels are in order.
  for tree in [IC.HashTree.fork (label "b" (leaf "2")) (label "a" (leaf "1")), .fork (label "a" (leaf "1")) (label "a" (leaf "2")), .fork (label "a" (leaf "1")) (leaf "2")] do
    isRefused "a tree whose labels are not in order" "ascending" (verify (certified tree) tree.toCbor)
  -- The longest proof for a key of 100 bytes: at each of its bits another key parts from it, and at each of its bytes one ends.
  let key : ByteArray := ⟨Array.ofFn fun i : Fin 100 => (37 * i.val).toUInt8⟩
  let others := (List.range 100).flatMap fun i => key.extract 0 i :: (List.range 8).map fun bit => flip (key.extract 0 (i + 1)) (8 * i + bit)
  let map : CertifiedMap ByteArray Nat := .ofList ((key :: others).map (·, 5))
  let rec depth : IC.HashTree → Nat
    | .fork left right => max (depth left) (depth right) + 1
    | .labeled _ tree => depth tree + 1
    | _ => 0
  let witness := map.witness key
  unless depth witness > 900 do wrong s!"the longest proof has only {depth witness} levels"
  let tree ← orWrong "the longest proof" (verify (certify (state map.rootHash) rootSecret) witness.toCbor)
  unless (tree.nat? [key]) matches .ok (some 5) do wrong "the longest proof shows something else"

/-! ## Recorded certificates -/

/-- The key of the PocketIC that has made the others. -/
private def pocketIcKey : ByteArray := hex! "308182301d060d2b0601040182dc7c0503010201060c2b0601040182dc7c05030201036100a587ac27884f235a91ddd86927eec11e09872417231b41ab8fb95605c633af9702849c0ad6929613392b39c715fc232c0a0d8eb00a1ea91985b3e440bc9d0b78a5872f96dae753f395cd6602516ad58748d698958976c6c25b86c55aa30a3af9"

private structure Recorded where
  file : String
  /-- A canister for which it is right, if there is one. -/
  canister : Option Principal
  /-- Canisters for which it has to be refused, since another subnet is responsible for them. -/
  others : List Principal
  /-- The root hashes of the tree, and of the one in the delegation, as another implementation gives them. -/
  rootHashes : List ByteArray := []

private def Recorded.key (r : Recorded) : ByteArray := if r.file.startsWith "pocketic" then pocketIcKey else IC.Certificate.mainnetKey

private def ledger : Principal := principal! "ryjl3-tyaaa-aaaaa-aaaba-cai"
private def ivg37 : Principal := principal! "ivg37-qiaaa-aaaab-aaaga-cai"
private def application : Principal := (Principal.ofBytes? (hex! "7fffffffffb000000101")).get!
private def system : Principal := (Principal.ofBytes? (hex! "7fffffffffe000000101")).get!

private def recorded : List Recorded := [
  { file := "ivg37_time", canister := ivg37, others := [ledger, application]
    rootHashes := [hex! "d3b2c4dd9d5284289524e749a413f1e38f36bd48e321ee0a59717feb2ea2d0b7", hex! "43e38245d0f5a7172d699757547107b42f9860e4e0e980694fbe046d93e6615f"] },
  -- The ranges are left out in this one, by the authors of those tests, and in those about the keys of a subnet.
  { file := "ivg37_time_pruned_ranges", canister := none, others := [ivg37, ledger]
    rootHashes := [hex! "d3b2c4dd9d5284289524e749a413f1e38f36bd48e321ee0a59717feb2ea2d0b7", hex! "43e38245d0f5a7172d699757547107b42f9860e4e0e980694fbe046d93e6615f"] },
  { file := "ivg37_delegated_v2", canister := ivg37, others := [ledger, application]
    rootHashes := [hex! "b294b418b11ebe5dd7dd1dcb099e4e0372b9a42aef7a7a37fb4f25667d705ea9", hex! "e6c01e909b4923345ce5970962bcfe3004bfd8474a21dae28f50692502f46d90"] },
  { file := "224od_subnet", canister := (Principal.ofBytes? (hex! "0000000001c0276b0101")).get!, others := [ledger, ivg37]
    rootHashes := [hex! "ba07784f1508660b189ff815ac395d9aea7a17a202de916b9fe4103f31ab7f70", hex! "a0761a0b470608aa796b8e037860c5e124dbc39a957d63fa6c1ec01904ea663b"] },
  { file := "o3ow2_subnet_key", canister := none, others := [ivg37, (Principal.ofBytes? (hex! "0000000001c0276b0101")).get!]
    rootHashes := [hex! "b9965de3e2f0619db63a36e206c63b6c14ca717713915c4003c7f27c1c0860c6", hex! "2c683b864f4d195dcdf3be19ee7a954fb594fe25d99c576c26f124b9d7097369"] },
  { file := "uzr34_node_keys", canister := none, others := [ledger, ivg37]
    rootHashes := [hex! "25d23e355916698976d8f0e57b54fb0518875158cfffc6daac4d954808bb56e9", hex! "e4e09b9a8bf291c64563671c8ba8589e9b1a8c8343e45dac19a0173735a6fae3"] },
  -- The ranges at the older path, at the newer one, and then the root subnet, which needs no delegation.
  { file := "pocketic-app-v2", canister := application, others := [system, ledger] },
  { file := "pocketic-app-v3", canister := application, others := [system, ledger] },
  { file := "pocketic-nns-v3", canister := system, others := [] }]

/-- The bytes of a certificate, what is in them, and when it was made. Those of the mainnet are in a map, as `read_state` answers. -/
private def Recorded.load (r : Recorded) : IO (ByteArray × IC.Certificate × Nat) := do
  let bytes ← IO.FS.readBinFile s!"Tests/certificates/{r.file}.bin"
  let bytes := match IC.Cbor.decode bytes with
    | .ok (.map [("certificate", .bytes certificate)]) => certificate
    | _ => bytes
  let c ← orWrong r.file (IC.Certificate.decode bytes)
  return (bytes, c, ← orWrong r.file c.time)

private def Recorded.verify (r : Recorded) (bytes : ByteArray) (canister : Principal) (at_ : Nat) (key := r.key) : Except String IC.Certificate := do
  IC.Certificate.verify bytes (← IC.Certificate.publicKey key) canister at_

/-- Checks the signatures in a certificate, whoever it is for. -/
private def Recorded.checkSignatures (r : Recorded) (bytes : ByteArray) : Except String Unit := do
  let (c, rootKey) := (← IC.Certificate.decode bytes, ← IC.Certificate.publicKey r.key)
  let some (subnet, bytes) := c.delegation | c.checkSignature rootKey
  let d ← IC.Certificate.decode bytes
  d.checkSignature rootKey
  c.checkSignature (← IC.Certificate.publicKey (← d.get ["subnet".toUTF8, subnet, "public_key".toUTF8]))

def accepted : IO Unit := do
  for r in recorded do
    let (bytes, c, made) ← r.load
    let trees := c.tree :: (← c.delegation.toList.mapM fun (_, d) => return (← orWrong r.file (IC.Certificate.decode d)).tree)
    unless trees.all (·.wellFormed) do wrong s!"{r.file}: a tree that is not well-formed"
    unless r.rootHashes.isEmpty || trees.map (·.rootHash) == r.rootHashes do wrong s!"{r.file}: other root hashes"
    orWrong r.file (r.checkSignatures bytes)
    for other in r.others do isRefused s!"{r.file} for {other}" "responsible" (r.verify bytes other made)
    if let some canister := r.canister then
      let isAccepted (at_ : Nat) := discard <| orWrong r.file (r.verify bytes canister at_)
      isAccepted made
      isAccepted (made + minutes 5)
      isRefused s!"{r.file} when it is older" "seconds old" (r.verify bytes canister (made + minutes 5 + 1))
      isRefused s!"{r.file} with another key" "signature" (r.verify bytes canister made (if r.key == pocketIcKey then IC.Certificate.mainnetKey else pocketIcKey))
      if let some size := firstWrong (List.range bytes.size) fun size => Cbor.refusedFor "ends too early" (IC.Certificate.decode (bytes.extract 0 size)) then
        wrong s!"the first {size} bytes of {r.file} are accepted"

/-- What some of them say. -/
def contents : IO Unit := do
  let find (file : String) (path : List IC.HashTree.Label) : IO (Except String (Option ByteArray)) := do
    let some r := recorded.find? (·.file == file) | wrong s!"there is no {file}"
    return (← r.load).2.1.tree.get? path
  let request := hex! "edad510eaaa08ed2acd4781324e6446269da6753ec17760f206bbe81c465ff52"
  let isThere (file : String) (path : List IC.HashTree.Label) (expected : Option ByteArray) : IO Unit := do
    let found ← orWrong file (← find file path)
    unless found == expected do wrong s!"{file} says {found} and not {expected}"
  isThere "ivg37_delegated_v2" ["request_status", request, "status"] "rejected".toUTF8
  isThere "ivg37_delegated_v2" ["request_status", request, "reject_code"] (hex! "03")
  isThere "ivg37_delegated_v2" ["request_status", request, "reply"] none
  isThere "pocketic-app-v3" ["canister", application, "module_hash"] none

/-- A certificate with the delegation or the signature of another one, which are real too, but not for this. -/
def exchanged : IO Unit := do
  let some r := recorded.find? (·.file == "ivg37_time") | wrong "there is no first certificate"
  let some other := recorded.find? (·.file == "224od_subnet") | wrong "there is no other certificate"
  let ((_, a, made), (_, b, later)) := (← r.load, ← other.load)
  let verify (c : IC.Certificate) (canister : Option Principal) (at_ := max made later) :=
    r.verify (write (cborOf c.tree) c.signature c.delegation) canister.get! at_
  discard <| orWrong "with its own delegation" (verify a r.canister made)
  isRefused "the delegation of another subnet" "responsible" (verify { a with delegation := b.delegation } r.canister)
  isRefused "a certificate with the delegation of another subnet, for a canister there" "signature" (verify { a with delegation := b.delegation } other.canister)
  isRefused "the signature of another certificate" "signature" (verify { a with signature := b.signature } r.canister)

/-- All trees that are left of this one without one of its parts. -/
private def withoutOnePart (tree : IC.HashTree) : List IC.HashTree := match tree with
  | .pruned _ => []
  | .fork left right => .pruned tree.digest :: (withoutOnePart left).map (.fork · right) ++ (withoutOnePart right).map (.fork left ·)
  | .labeled label below => .pruned tree.digest :: (withoutOnePart below).map (.labeled label ·)
  | _ => [.pruned tree.digest]

/-- Anyone can leave out parts of a real certificate. Then its signature is still right, but it says less, which can be too little. -/
def smaller : IO Unit := do
  for r in recorded do
    let (bytes, c, made) ← r.load
    let some canister := r.canister | continue
    if bytes.size > 3000 then continue
    let mut refused := 0
    for tree in withoutOnePart c.tree do
      match r.verify (write (cborOf tree) c.signature c.delegation) canister made with
      | .ok smaller => if smaller.tree == c.tree || smaller.tree.digest != c.tree.digest then wrong s!"{r.file} without a part is another certificate"
      | .error reason =>
        refused := refused + 1
        unless reason.contains "[time]" do wrong s!"{r.file} without a part: {reason}"
    if refused == 0 then wrong s!"{r.file} is accepted without its time"
    let some (subnet, delegation) := c.delegation | continue
    let d ← orWrong r.file (IC.Certificate.decode delegation)
    refused := 0
    for tree in withoutOnePart d.tree do
      if let .error reason := r.verify (write (cborOf c.tree) c.signature (some (subnet, write (cborOf tree) d.signature))) canister made then
        refused := refused + 1
        unless ["[time]", "public_key", "responsible"].any (reason.contains ·) do wrong s!"{r.file} without a part of its delegation: {reason}"
    unless refused > 3 do wrong s!"{r.file} is accepted without parts of its delegation that matter"

/-- With any bit changed, no certificate is accepted. This tries so many bits of each, or all of them if there are not more. -/
def damaged (seed count : Nat) : IO Unit := do
  for r in recorded do
    let (bytes, _, made) ← r.load
    let isRight (bytes : ByteArray) : Bool := match r.canister with
      | some canister => (r.verify bytes canister made).isOk
      | none => (r.checkSignatures bytes).isOk
    let size := 8 * bytes.size
    let bits := if size ≤ count then List.range size else ((times count (below size)).run (mkStdGen seed)).1
    if let some bit := firstWrong bits fun bit => !isRight (flip bytes bit) then wrong s!"{r.file} is accepted with bit {bit} changed"

end Tests.Certificate

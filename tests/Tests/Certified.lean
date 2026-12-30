/-
SHA-256, hash trees and certified maps: known answers, and random maps against `Std.TreeMap`, the tree that the bits of
the labels give, and the specification's `lookup_path`.
-/
import IC
import Tests.Basics

namespace Tests.Certified

open IC HashTree

/-! ## SHA-256 -/

#guard sha256 .empty == hex! "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
-- The examples of FIPS 180: a message of one block, and one whose padding needs a second one.
#guard sha256 "abc".toUTF8 == hex! "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard sha256 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8 == hex! "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"

/-- Hashes a message of each size below `n`: the hash of the one before it, cut off or with more bytes after it. -/
def chain (n : Nat) : ByteArray := (List.range n).foldl (init := .empty) fun hash i =>
  sha256 ((hash ++ ⟨Array.ofFn fun k : Fin i => (7 * k.val + i).toUInt8⟩).extract 0 i)
-- Python's `hashlib` says this.
#guard chain 333 == hex! "30a6d38965001da4f3a081fb3818164ccf9b7cc01e5fb68b40eff38b8492f5ea"

/-! ## The example in the specification -/

private def label (s : String) (t : HashTree) : HashTree := .labeled s.toUTF8 t
private def text (s : String) : HashTree := .leaf s.toUTF8
private def pruned (t : HashTree) : HashTree := .pruned t.digest

def example₁ : HashTree :=
  .fork (.fork (label "a" (.fork (.fork (label "x" (text "hello")) .empty) (label "y" (text "world")))) (label "b" (text "good")))
    (.fork (label "c" .empty) (label "d" (text "morning")))
/-- The same tree, showing only `/a/y`, `/ax` and `/d`. -/
def example₂ : HashTree :=
  .fork (.fork (label "a" (.fork (pruned (.fork (label "x" (text "hello")) .empty)) (label "y" (text "world")))) (label "b" (pruned (text "good"))))
    (.fork (pruned (label "c" .empty)) (label "d" (text "morning")))

#guard example₁.rootHash == hex! "eb5c5b2195e62d996b84c9bcc8259d19a83786a2f59e0878cec84c811f669aa0"
#guard example₂.digest == example₁.digest
#guard example₁.pushCbor .empty == hex! "8301830183024161830183018302417882034568656c6c6f810083024179820345776f726c6483024162820344676f6f648301830241638100830241648203476d6f726e696e67"
#guard example₂.pushCbor .empty == hex! "83018301830241618301820458201b4feff9bef8131788b0c9dc6dbad6e81e524249c879e9f10f71ce3749f5a63883024179820345776f726c6483024162820458207b32ac0c6ba8ce35ac82c255fc7906f7fc130dab2a090f80fe12f9c2cae83ba6830182045820ec8324b8a1f1ac16bd2e806edba78006479c9877fed4eb464a25485465af601d830241648203476d6f726e696e67"

private def at_ (t : HashTree) (path : List String) : Lookup := t.lookup (path.map String.toUTF8)
#guard at_ example₂ ["a", "a"] == .unknown
#guard at_ example₂ ["a", "y"] == .found "world".toUTF8
#guard at_ example₂ ["aa"] == .absent
#guard at_ example₂ ["ax"] == .absent
#guard at_ example₂ ["b"] == .unknown
#guard at_ example₂ ["bb"] == .unknown
#guard at_ example₂ ["d"] == .found "morning".toUTF8
#guard at_ example₂ ["e"] == .absent
#guard at_ example₁ ["a"] == .error
#guard at_ example₁ ["c"] == .absent

/-! ## Encoding -/

-- Numbers in CBOR have up to 23 in the first byte, and then one, two or four more bytes.
#guard sha256 ([0, 23, 24, 255, 256, 65_535, 65_536].foldl (init := .empty) fun bytes n =>
    let some_ : ByteArray := ⟨.replicate n 5⟩
    (HashTree.labeled some_ (.leaf some_)).pushCbor bytes) == hex! "033c805b1efa4b8e32c4beb1ab7835e42cd2cd19b938a87e9fb58eff810758fd"
#guard (HashTree.fork .empty (.leaf .empty)).toCbor == hex! "d9d9f7830181008203" ++ hex! "40"

/-! ## Labels and values -/

-- What ICRC-3 wants: the index as in LEB128, and labels in the order of their bytes.
#guard (HashTree.ofList [("last_block_index", toHashTree 300), ("last_block_hash", toHashTree (sha256 .empty))]).digest ==
  (HashTree.fork (label "last_block_hash" (.leaf (sha256 .empty))) (label "last_block_index" (.leaf (hex! "ac02")))).digest
-- Clients have to know the label of a key, and the leaf of a value.
#guard toLabel "é" == hex! "c3a9" && toHashTree "é" == .leaf (hex! "c3a9")
#guard toLabel (principal! "em77e-bvlzu-aq") == hex! "abcd01" && toHashTree (principal! "em77e-bvlzu-aq") == .leaf (hex! "abcd01")
#guard toLabel (Digest.of .empty) == sha256 .empty && toHashTree (Digest.of .empty) == .leaf (sha256 .empty)
#guard toLabel (0x0102030405060708 : UInt64) == hex! "0102030405060708"
#guard toLabel (0x01020304 : UInt32) == hex! "01020304"
#guard toHashTree (10_000 : UInt64) == .leaf (hex! "904e") && toHashTree (10_000 : UInt32) == .leaf (hex! "904e")
#guard toHashTree () == .leaf .empty
#guard toHashTree (some 1) == .leaf (hex! "01")
#guard toHashTree (none : Option Nat) == .empty
#guard ToHashTree.candid.toHashTree 1 == .leaf (encodeCandid 1)
-- In a message a hash is a blob.
#guard encodeCandid (Digest.of .empty) == encodeCandid (sha256 .empty)
#guard (decodeCandid Digest (encodeCandid (sha256 .empty))).toOption == some (Digest.of .empty)
-- Maps in maps are trees in trees.
#guard (toHashTree (CertifiedMap.ofList [("a", CertifiedMap.ofList [("b", "c")])])) == label "a" (label "b" (text "c"))
-- A structure has a label for each field.
private structure Place where
  (x : Nat) (name : String)
private instance : ToHashTree Place := .fields fun p => [("x", .of p.x), ("name", .of p.name)]
#guard toHashTree (Place.mk 1 "here") == .fork (label "name" (text "here")) (label "x" (.leaf (hex! "01")))
#guard ToHashTree.digest (Place.mk 1 "here") == (toHashTree (Place.mk 1 "here")).digest

/-! ## Maps -/

/-- The specification's `find_label`, word for word: `none` is Unknown, and `some none` Absent. -/
def findLabel (l : ByteArray) (ts : List HashTree) : Option (Option HashTree) := Id.run do
  for t in ts do if let .labeled l' t := t then if l' == l then return some (some t)
  let before (t : HashTree) := match t with | .labeled l' _ => compare l' l == .lt | _ => false
  let after (t : HashTree) := match t with | .labeled l' _ => compare l l' == .lt | _ => false
  if (ts.zip (ts.drop 1)).any fun (a, b) => before a && after b then return some none
  if ts.head?.any after || ts.getLast?.any before then return some none
  if ts matches [.leaf _] || ts.isEmpty then return some none
  return none
/-- And `lookup_path`. -/
def lookupPath : List ByteArray → HashTree → Lookup
  | [], .empty => .absent
  | [], .leaf v => .found v
  | [], .pruned _ => .unknown
  | [], _ => .error
  | l :: ls, t => match findLabel l t.parts with
    | none => .unknown
    | some none => .absent
    | some (some t) => lookupPath ls t

/-- The tree of ascending entries, by its definition: it forks where their labels have different bits. -/
private partial def canonical (es : List (ByteArray × ByteArray)) (bit : Nat := 0) : HashTree := match es with
  | [] => .empty
  | [(l, v)] => .labeled l (.leaf v)
  | es =>
    let (l, r) := es.partition fun e => !CertifiedMap.Trie.bitAt e.1 bit
    if l.isEmpty || r.isEmpty then canonical es (bit + 1) else .fork (canonical l (bit + 1)) (canonical r (bit + 1))

/-- Few different bytes, so that labels often begin alike or are the same. -/
private def anyLabel (size : Nat) : Gen ByteArray := return ⟨(← times (← below (size + 1)) (pick #[0, 1, 97, 127, 128, 255])).toArray⟩

/-- What a witness says must be true of the entries, and for these labels it must say it. -/
private def wrongWitness (w : HashTree) (root : Digest) (entries : Std.TreeMap ByteArray ByteArray) (shown : ByteArray → Bool) (labels : List ByteArray) : Option String := Id.run do
  if w.digest != root then return "the witness has another hash"
  for l in labels ++ entries.keys do
    let result := lookupPath [l] w
    if w.lookup [l] != result then return s!"`lookup` differs from the specification for {l}"
    let truth := match entries[l]? with | some v => .found v | none => .absent
    if result != truth && result != .unknown then return s!"the witness lies about {l}"
    if shown l != (result != .unknown) && (shown l || entries.contains l) then return s!"the witness shows {if shown l then "nothing" else "too much"} about {l}"
  return none

private def entriesOf (m : CertifiedMap ByteArray ByteArray) : List (ByteArray × ByteArray) := Id.run do
  let mut entries := []
  for e in m do entries := e :: entries
  return entries.reverse

/-- Changes a map as a `Std.TreeMap`, and says what is wrong with it or its witnesses. -/
def maps : Gen (Option String) := do
  let mut map : CertifiedMap ByteArray ByteArray := ∅
  let mut entries : Std.TreeMap ByteArray ByteArray := ∅
  let size := 1 + (← below 5)
  for _ in [0:← below 60] do
    let (a, b, n) := (← anyLabel size, ← anyLabel size, ← below 1000)
    let value := (toString n).toUTF8
    let change (x : Option ByteArray) := x.map (·.push 1)
    (map, entries) := match ← below 8 with
      | 0 | 1 => (map.erase a, entries.erase a)
      | 2 => (map.alter a change, entries.alter a change)
      | 3 => (map.modify a (·.push 2), entries.modify a (·.push 2))
      | 4 => (map.alter a fun _ => none, entries.erase a)
      | _ => (map.insert a value, entries.insert a value)
    if map.toList != entries.toList || entriesOf map != entries.toList then return s!"the entries are {map.toList} and not {entries.toList}"
    if map.size != entries.size || map.isEmpty != entries.isEmpty then return s!"the size is {map.size} and not {entries.size}"
    if map[a]? != entries[a]? || map.contains a != entries.contains a then return s!"another value at {a}"
    if map.digest != (canonical entries.toList).digest || map.digest != map.toHashTree.digest then return "another root hash"
    let between (l : ByteArray) := compare a l != .gt && compare l b != .gt
    if map.range a b != entries.toList.filter (between ·.1) then return s!"other entries from {a} to {b}"
    let (one, other) := (map.witness a, map.witness b)
    let wrong? := wrongWitness one map.digest entries (· == a) [a, b]
      <|> wrongWitness (one.merge other) map.digest entries (fun l => l == a || l == b) [a, b]
      <|> wrongWitness (map.witnessRange a b) map.digest entries between (if compare a b != .gt then [a, b] else [])
    if let some wrong := wrong? then return s!"{wrong}, for {a} and {b} in {map.toList}"
    -- Besides the entries themselves it shows the labels next to them, and only those that it needs.
    if compare a b != .gt then
      let before := if entries.contains a then [] else (entries.keys.filter (compare · a == .lt)).getLast?.toList
      let after := if entries.contains b then [] else (entries.keys.filter (compare · b == .gt)).head?.toList
      let labels := (map.witnessRange a b).parts.filterMap fun | .labeled l _ => some l | _ => none
      if labels != before ++ entries.keys.filter between ++ after then return s!"from {a} to {b} the witness shows {labels} of {entries.keys}"
  let list := entries.toList
  let others := list.drop 3 ++ list.take 5
  if (CertifiedMap.ofList list).digest != map.digest || (CertifiedMap.ofList others).digest != map.digest then return "the order of insertions matters"
  -- A sender can write the entries in any order.
  for sent in [list.toArray, others.toArray] do
    match decodeCandid (CertifiedMap ByteArray ByteArray) (encodeCandid sent) with
    | .ok read => if read.digest != map.digest || read.toList != list || read.size != map.size then return "another map after a message"
    | .error _ => return "the map cannot be read"
    -- In the state that an upgrade reads, equal keys are an error.
    let isKept := (decodeCandid (CertifiedMap ByteArray ByteArray) (encodeCandid sent) (strict := true)).toOption.isSome
    if isKept != (sent.size == list.length) then return "equal keys in the state"
  if encodeCandid map != encodeCandid entries then return "another message than that of a tree map"
  return none

end Tests.Certified

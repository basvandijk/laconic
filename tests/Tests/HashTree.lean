/-
What clients do with hash trees: reading them, and finding out what they prove. The rest of `IC.HashTree` is in `Tests.Certified`.
-/
import IC.Agent.Certificate
import Tests.Cbor
import Tests.Certified

namespace Tests.HashTree
open IC

/-- A tree as it is read, made by another way than that of the library. -/
def cborOf : IC.HashTree → IC.Cbor
  | .empty => .array [.nat 0]
  | .fork left right => .array [.nat 1, cborOf left, cborOf right]
  | .labeled label tree => .array [.nat 2, .bytes label, cborOf tree]
  | .leaf contents => .array [.nat 3, .bytes contents]
  | .pruned digest => .array [.nat 4, .bytes digest.bytes]

private def read (bytes : ByteArray) : Except String IC.HashTree := do IC.HashTree.ofCbor (← IC.Cbor.decode bytes)

private def label (name : String) (tree : IC.HashTree) : IC.HashTree := .labeled name.toUTF8 tree
private def leaf (contents : String := "") : IC.HashTree := .leaf contents.toUTF8
private def hidden (n : UInt8) : IC.HashTree := .pruned ((Digest.ofBytes? ⟨.replicate 32 n⟩).get!)

/-! ## Reading -/

-- The two trees in the specification.
#guard (read (hex! "8301830183024161830183018302417882034568656c6c6f810083024179820345776f726c6483024162820344676f6f648301830241638100830241648203476d6f726e696e67")).toOption == some Certified.example₁
#guard (read (hex! "83018301830241618301820458201b4feff9bef8131788b0c9dc6dbad6e81e524249c879e9f10f71ce3749f5a63883024179820345776f726c6483024162820458207b32ac0c6ba8ce35ac82c255fc7906f7fc130dab2a090f80fe12f9c2cae83ba6830182045820ec8324b8a1f1ac16bd2e806edba78006479c9877fed4eb464a25485465af601d830241648203476d6f726e696e67")).toOption == some Certified.example₂

-- These are no trees: other values, other kinds of nodes, and too few or too many parts, or ones of another type.
#guard [hex! "00", hex! "80", hex! "8105", hex! "820000", hex! "8101", hex! "82018100", hex! "8301810000", hex! "8401810081008100", hex! "82024161",
  hex! "830261618100", hex! "8302416100", hex! "8103", hex! "820300", hex! "82036161", hex! "830341618100", hex! "8104", hex! "82046161", hex! "a0",
  hex! "d9d9f7d9d9f78100", hex! "d9d9f68100", hex! "818100"].all fun bytes => Cbor.refusedFor "not a hash tree" (read bytes)
-- Other sizes than 32 bytes would let a part of a hash become a part of a label.
#guard [0, 1, 31, 33, 64].all fun size =>
  Cbor.refusedFor s!"a hash of {size} bytes" (read (Cbor.encode (.array [.nat 4, .bytes ⟨.replicate size 0⟩])))

/-! ## Well-formed trees -/

#guard [.empty, leaf, hidden 0, .fork (label "a" leaf) (label "b" leaf), .fork (label "a" leaf) (.fork (hidden 0) (label "aa" leaf)), label "" .empty,
  .fork (label "" leaf) (label "\x00" leaf), .fork (label "a" (label "z" leaf)) (label "b" leaf), .fork .empty (label "a" leaf)].all (·.wellFormed)
-- Labels in another order, or twice, also in parts of the tree and with something hidden between them, and leaves beside others.
#guard [.fork (label "b" leaf) (label "a" leaf), .fork (label "a" leaf) (label "a" leaf), .fork leaf (label "a" leaf), .fork leaf .empty,
  .fork (label "b" leaf) (.fork (hidden 0) (label "a" leaf)), label "a" (.fork (label "b" leaf) (label "a" leaf)), .fork (label "aa" leaf) (label "a" leaf),
  .fork (.fork (label "a" leaf) (label "c" leaf)) (label "b" leaf), .fork (label "a" .empty) (label "b" (.fork leaf leaf)), .fork leaf leaf].all (!·.wellFormed)

/-! ## What is at a path -/

/-- Trees of the shapes in the tests `can_lookup_paths` and `can_lookup_subtrees` of the Rust crate ic-certification, with what these expect at the labels
from a number on: `A` is absent, `U` is unknown, `F` is a leaf, and at `E` there is an empty tree, so its contents are absent. -/
private def shapes : List (IC.HashTree × Nat × String) :=
  let label (n : Nat) (tree : IC.HashTree) := label s!"label {n}" tree
  let (zero, one) := (hidden 0, hidden 1)
  let both : IC.HashTree := .fork (label 3 (leaf "F")) (label 5 .empty)
  [(.fork (label 1 .empty) (.fork one both), 0, "AEUFAEA"), (.fork (label 1 .empty) (.fork both one), 0, "AEAFAEU"),
    (.fork zero (.fork one both), 2, "UFAEA"), (.fork zero (.fork both one), 2, "UFAEU"), (.fork (.fork one both) (label 7 .empty), 2, "UFAEAEA"),
    (.fork (.fork both one) (label 7 .empty), 2, "AFAEUEA"), (.fork (.fork one both) zero, 2, "UFAEU"), (.fork (.fork both one) zero, 2, "AFAEU")]
#guard shapes.all fun (tree, first, results) => results.toList.zipIdx.all fun (result, i) =>
  let path := [s!"label {first + i}".toUTF8]
  let (subtree, contents) : Option (Option IC.HashTree) × IC.HashTree.Lookup := match result with
    | 'F' => (some (some (leaf "F")), .found "F".toUTF8) | 'E' => (some (some .empty), .absent) | 'U' => (none, .unknown) | _ => (some none, .absent)
  (tree.subtree path).toOption == subtree && tree.lookup path == contents
-- That crate has the root hash of this one.
#guard (IC.HashTree.fork (label "label 1" .empty) (.fork (hidden 1) (.leaf ⟨#[1, 2, 3, 4, 5, 6]⟩))).rootHash ==
  hex! "69cf325d0f20505b261821a7e77ff72fb9a8753a7964f0b587553bfb44e72532"

#guard Certified.example₁.leaves.map String.fromUTF8! == ["hello", "world", "good", "morning"]
#guard Certified.example₂.leaves.map String.fromUTF8! == ["world", "morning"]
#guard ((Certified.example₂.subtree ["a".toUTF8, "y".toUTF8]).toOption == some (some (leaf "world")))

-- Texts, principals, bytes and numbers are labels.
private def ada : Principal := principal! "em77e-bvlzu-aq"
private def names : IC.HashTree := .fork (label "count" (.leaf (hex! "ac02"))) (label "names" (.fork (.labeled (hex! "00000007") (leaf "seven")) (.labeled ada.bytes (leaf "Ada"))))
#guard names.text? ["names", ada] matches .ok (some "Ada")
#guard names.text? ["names", hex! "abcd01"] matches .ok (some "Ada")
#guard names.text? ["names", (7 : UInt32)] matches .ok (some "seven")
#guard names.nat? ["count"] matches .ok (some 300)
#guard names.text? ["names", (8 : UInt32)] matches .ok none
#guard names.nat? ["name"] matches .ok none
#guard names.get? ["count"] matches .ok (some ⟨#[0xac, 0x02]⟩)
-- What is there has to be what one asks for.
#guard Cbor.refusedFor "not a text" (names.text? ["count"]) && Cbor.refusedFor "not a number" (names.nat? ["names", ada])
#guard Cbor.refusedFor "more labels" (names.get? ["names"])
#guard Cbor.refusedFor "does not prove" (Certified.example₂.text? ["b"]) && Cbor.refusedFor "does not prove" (Certified.example₂.nat? ["a", "x"])
#guard Cbor.refusedFor "does not show" (Certified.example₂.entries ["a", "x", "z"] "a" "b")
#guard Cbor.refusedFor "no labels" (names.entries ["count"] "a" "b")

/-- A number in LEB128, digit by digit. -/
partial def leb128 (n : Nat) : List UInt8 := if n < 128 then [n.toUInt8] else (n % 128 + 128).toUInt8 :: leb128 (n / 128)

def numbers : Gen (Option String) := do
  let n ← anyNat 300
  let bytes : ByteArray := ⟨(leb128 n).toArray⟩
  unless IC.HashTree.natOf? bytes == some n do return s!"{bytes} is not read as {n}"
  let goesOn := bytes.set! (bytes.size - 1) (bytes[bytes.size - 1]! ||| 128)
  if [bytes.push 0, bytes.extract 0 (bytes.size - 1), goesOn, ⟨#[1]⟩ ++ bytes].any (IC.HashTree.natOf? · |>.isSome) then
    return s!"{bytes} is read as a number although it is cut off, or something else is there too"
  return none

/-! ## Random trees -/

/-- Few different letters, so that many labels are equal, or begin with each other. -/
private def letters : Array UInt8 := #[0, 0x61, 0xff]
private def anyLabel : Gen ByteArray := return ⟨(← times (← below 4) (pick letters)).toArray⟩

/-- Puts trees below forks, in the same order, sometimes with empty trees between them. -/
private partial def join (trees : List IC.HashTree) : Gen IC.HashTree := do
  if ← once 8 then
    let tree ← join trees
    return if ← once 2 then .fork .empty tree else .fork tree .empty
  match trees with
  | [] => return .empty
  | [tree] => return tree
  | _ => let (left, right) := trees.splitAt ((← below (trees.length - 1)) + 1); return .fork (← join left) (← join right)

/-- A random tree that is well-formed, with nothing left out. -/
private partial def anyTree (depth : Nat) : Gen IC.HashTree := do
  if depth == 0 || (← once 5) then return .leaf (← anyLabel)
  let labels := (← times (← below 6) anyLabel).eraseDups.mergeSort (compare · · |>.isLE)
  join (← labels.mapM fun label => return .labeled label (← anyTree (depth - 1)))

/-- Leaves out some parts. -/
private partial def prune (tree : IC.HashTree) : Gen IC.HashTree := do
  if ← once 6 then return .pruned tree.digest
  match tree with
  | .fork left right => return .fork (← prune left) (← prune right)
  | .labeled label tree => return .labeled label (← prune tree)
  | _ => return tree

/-- Whether a label of this range could be in a part that is left out. It would lie between the label before that part and the one after it. So it is the first
of the range, or the one that comes next after the label before the part, which has a zero more. (If that is the label after the part, there is no
room for another one, but the library only sees that if the label after the part is the first of the range.) -/
private def canHide (parts : List IC.HashTree) (first last : ByteArray) : Bool := parts.zipIdx.any fun (part, i) =>
  let less (a b : ByteArray) := compare a b == .lt
  let labels (parts : List IC.HashTree) := parts.filterMap fun | .labeled label _ => some label | _ => none
  let (before, after) := ((labels (parts.take i)).getLast?, (labels (parts.drop i)).head?)
  part matches .pruned _ && ((before.all (less · first) && after.all (less first ·)) ||
    (before.map (·.push 0)).any fun next => !less next first && !less last next && after.all fun label => !less label next && less first label)

/-- What a tree says after some of its parts were left out has to be true, by the tree with all of them. -/
def trees : Gen (Option String) := do
  let tree ← anyTree 3
  let smaller ← prune tree
  let bytes := smaller.pushCbor .empty
  unless (read bytes).toOption == some smaller && Cbor.encode (cborOf smaller) == bytes do return s!"{bytes} is read as another tree"
  unless smaller.rootHash == tree.rootHash do return "without a part the tree has another root hash"
  unless tree.wellFormed && smaller.wellFormed do return "a tree with ascending labels is called wrong"
  for _ in [0:20] do
    let path ← times (← below 4) anyLabel
    let (truth, answer) := (tree.lookup path, smaller.lookup path)
    unless truth == Certified.lookupPath path tree && answer == Certified.lookupPath path smaller do return s!"another lookup than in the specification, at {path}"
    unless truth != .unknown && (answer == truth || answer == .unknown) do return s!"the tree without a part lies about {path}"
    let below := (tree.subtree path).toOption
    unless below.isSome && (smaller.subtree path).toOption.all fun part? => (part?.map (·.digest)) == (below.get!.map (·.digest)) do
      return s!"another tree below {path}"
    -- The labels in a range, and what is below them.
    let (first, last) := (← anyLabel, ← anyLabel)
    let isIn (label : ByteArray) := compare first label != .gt && compare label last != .gt
    let entries (tree : IC.HashTree) := ((tree.entries (path.map (⟨·⟩)) ⟨first⟩ ⟨last⟩).toOption).map (·.map fun (label, tree) => (label, tree.digest))
    let there := ((below.get!.map (·.parts)).getD []).filterMap fun
      | .labeled label tree => if isIn label then some (label, tree.digest) else none
      | _ => none
    let isLeaf := below.get! matches some (.leaf _)
    unless entries tree == if isLeaf then none else some there do return s!"other labels from {first} to {last} at {path}"
    match smaller.subtree path with
    | .error _ => unless (entries smaller).isNone do return s!"a range at {path}, of which nothing is known"
    | .ok none => unless entries smaller == some [] do return s!"a range at {path}, where nothing is"
    | .ok (some (.leaf _)) => unless (entries smaller).isNone do return s!"a range at {path}, where there are contents"
    | .ok (some part) =>
      let hides := compare first last != .gt && canHide part.parts first last
      unless entries smaller == if hides then none else some there do return s!"from {first} to {last} at {path} the tree {if hides then "does not show" else "shows"} all labels"
  return none

end Tests.HashTree

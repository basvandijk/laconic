import IC.Bls12381
import IC.Cbor
import IC.HashTree

/-!
Certificates: hash trees that a subnet of the Internet Computer has signed ("Certification" in the interface specification). With this module a
client checks an answer that a canister has certified, and reads what is in it:

    let key ← Certificate.publicKey Certificate.mainnetKey
    let tree ← Certificate.verifyWitness answer.certificate
      answer.witness key canister now
    let name ← tree.text? ["names", user]

`import IC` does not contain this module. In tests, `IC.Test.verify` does the first two of these steps, with `import IC.Test.Certified`.
-/

namespace IC

/-! ## Hash trees -/

namespace HashTree

/-- Reads a tree. For a witness, `IC.Cbor.decode` gives what this needs. -/
def ofCbor : Cbor → Except String HashTree
  | .array [.nat 0] => return .empty
  | .array [.nat 1, left, right] => return .fork (← ofCbor left) (← ofCbor right)
  | .array [.nat 2, .bytes label, tree] => return .labeled label (← ofCbor tree)
  | .array [.nat 3, .bytes contents] => return .leaf contents
  -- If a hash could have another size, some of its bytes could become a part of the label next to it.
  | .array [.nat 4, .bytes hash] => match Digest.ofBytes? hash with
    | some digest => return .pruned digest
    | none => throw s!"a hash of {hash.size} bytes"
  | _ => throw "this is not a hash tree"

/-- Whether the labels at each place are in ascending order, each only once, with no leaf beside them. The specification calls such a tree well-formed.
`lookup` takes this for granted, and what a subnet has signed is like this. A tree that a canister has made by hand may not be. -/
def wellFormed (tree : HashTree) : Bool := tree matches .leaf _ || (go none tree).isSome
where
  /-- Goes through a part of the labels at one place, and gives the last one of them, or `last`, which is the one before them. -/
  go (last : Option ByteArray) : HashTree → Option (Option ByteArray)
    | empty | pruned _ => some last
    | leaf _ => none
    | labeled label tree => do
      guard (last.all (compare · label == .lt) && (tree matches .leaf _ || (go none tree).isSome))
      return some label
    | fork left right => do go (← go last left) right

/-- The tree at a path of labels, or `none` if there is nothing. An error if something is left out that this depends on. -/
def subtree (tree : HashTree) : List ByteArray → Except String (Option HashTree)
  | [] => .ok (some tree)
  | label :: path => match find label tree.parts with
    | some (some tree) => tree.subtree path
    | some none => .ok none
    | none => .error "the tree does not show whether there is something at this path"

/-- All contents that the tree shows: with `subtree`, this is `lookup*` in the specification. -/
def leaves : HashTree → List ByteArray
  | leaf contents => [contents]
  | labeled _ tree => tree.leaves
  | fork left right => left.leaves ++ right.leaves
  | _ => []

/-- The number that a leaf has in LEB128, as Laconic and the Internet Computer write it. `none` if it is cut off, or if something comes after it. -/
def natOf? (contents : ByteArray) : Option Nat := do
  let last ← Candid.lebEnd contents 0
  guard (last + 1 == contents.size)
  return Candid.lebDigits contents 0 contents.size

/-! ### What a client reads -/

/-- A label: a text, a principal, a number, or whatever can be a key of a `CertifiedMap`. So `["names", user]` is a path. A number needs the type of the
keys, as in `["scores", (7 : UInt64)]`: with another type it is another label. -/
structure Label where
  bytes : ByteArray
  deriving DecidableEq

instance [ToLabel α] : CoeOut α Label := ⟨fun a => ⟨toLabel a⟩⟩

/-- The contents at a path, or `none` if the tree proves that there is nothing. If it shows neither, that is an error. -/
def get? (tree : HashTree) (path : List Label) : Except String (Option ByteArray) :=
  match tree.lookup (path.map (·.bytes)) with
  | .found contents => .ok (some contents)
  | .absent => .ok none
  | .unknown => .error "the answer does not prove anything about this path"
  | .error => .error "at this path there are no contents, but more labels"

/-- The text at a path. -/
def text? (tree : HashTree) (path : List Label) : Except String (Option String) := do
  let some contents ← tree.get? path | return none
  let some text := String.fromUTF8? contents | throw "what is at this path is not a text"
  return some text

/-- The natural number at a path, which is in LEB128. -/
def nat? (tree : HashTree) (path : List Label) : Except String (Option Nat) := do
  let some contents ← tree.get? path | return none
  let some n := natOf? contents | throw "what is at this path is not a number"
  return some n

/-- The labels from `first` to `last` below a path, and the tree below each. If the tree does not show all of them, that is an error. -/
def entries (tree : HashTree) (path : List Label) (first last : Label) : Except String (List (ByteArray × HashTree)) := do
  let some map ← tree.subtree (path.map (·.bytes)) | return []
  if map matches .leaf _ then throw "at this path there are contents, and no labels"
  if compare first.bytes last.bytes == .gt then return []
  go none false map.parts
where
  /-- `previous` is the last label up to here, and `hidden` says whether something is left out after it. That lies before the next label. -/
  go (previous : Option ByteArray) (hidden : Bool) (parts : List HashTree) : Except String (List (ByteArray × HashTree)) := do
    let canHide (next : Option ByteArray) := hidden && next.all (compare · first.bytes == .gt) && previous.all (compare · last.bytes == .lt)
    match parts with
    | [] => if canHide none then throw "something is left out" else return []
    | labeled label tree :: parts =>
      if canHide label then throw "something is left out"
      let others ← go label false parts
      return if compare label first.bytes != .lt && compare label last.bytes != .gt then (label, tree) :: others else others
    | _ :: parts => go previous true parts

end HashTree

/-! ## Certificates -/

structure Certificate where
  tree : HashTree
  signature : ByteArray
  /-- The subnet that has signed this, and the encoding of a certificate with its public key. Without it, the root subnet has signed. -/
  delegation : Option (ByteArray × ByteArray)

namespace Certificate

open Bls12381 (PublicKey)

/-- Reads a certificate. This checks only its form. -/
def decode (bytes : ByteArray) : Except String Certificate := do
  let .map entries ← Cbor.decode bytes | throw "a certificate has to be a map"
  if let some (key, _) := entries.find? (!["tree", "signature", "delegation"].contains ·.1) then throw s!"a certificate has no {key}"
  let some (.bytes signature) := entries.lookup "signature" | throw "the certificate has no signature"
  let some tree := entries.lookup "tree" | throw "the certificate has no tree"
  let delegation ← match entries.lookup "delegation" with
    | none => pure none
    | some (.map [("subnet_id", .bytes subnet), ("certificate", .bytes certificate)])
    | some (.map [("certificate", .bytes certificate), ("subnet_id", .bytes subnet)]) => pure (some (subnet, certificate))
    | some _ => throw "a delegation has to have a subnet_id and a certificate, and nothing else"
  return { tree := ← HashTree.ofCbor tree, signature, delegation }

/-! ### Keys -/

/-- What a public key begins with in the encoding DER: the object identifiers of the algorithm and of the curve, and the sizes. -/
def derPrefix : ByteArray := ⟨#[0x30, 0x81, 0x82, 0x30, 0x1d, 0x06, 0x0d, 0x2b, 0x06, 0x01, 0x04, 0x01, 0x82, 0xdc, 0x7c, 0x05, 0x03, 0x01, 0x02, 0x01,
  0x06, 0x0c, 0x2b, 0x06, 0x01, 0x04, 0x01, 0x82, 0xdc, 0x7c, 0x05, 0x03, 0x02, 0x01, 0x03, 0x61, 0x00]⟩

/-- Reads the public key of a subnet, for example `mainnetKey`. -/
def publicKey (der : ByteArray) : Except String PublicKey := do
  if der.extract 0 derPrefix.size != derPrefix then throw "this is not the public key of a subnet"
  let some key := PublicKey.ofBytes? (der.extract derPrefix.size der.size) | throw "the public key of the subnet is not valid"
  return key

/-- The key of the root subnet of the real Internet Computer, for `publicKey`. All trust in certificates comes from this key, so do not ask a node for
it. (Local networks and PocketIC have others.) -/
def mainnetKey : ByteArray := derPrefix ++ hex! "814c0e6ec71fab583b08bd81373c255c3c371b2e84863c98a4f1e08b74235d14fb5d9c0cd546d9685f913a0c0b2cc5341583bf4b4392e467db96d65b9bb4cb717112f8472e0d5a4d14505ffd7484b01291091c5f87b98883463f98091a0baaae"

/-! ### What the tree says -/

/-- The contents at a path of labels, which has to be there. -/
def get (c : Certificate) (path : List ByteArray) : Except String ByteArray :=
  match c.tree.lookup path with
  | .found contents => .ok contents
  | _ => .error s!"the certificate does not show what is at {path.map fun label => (String.fromUTF8? label).getD (toString label)}"

/-- When the certificate was made, in nanoseconds since 1970. -/
def time (c : Certificate) : Except String Nat := do
  let some time := HashTree.natOf? (← c.get ["time".toUTF8]) | throw "the time of the certificate is not a number in LEB128"
  return time

/-- The canisters of a subnet, from the first to the last of each pair. New certificates have them in parts, old ones all at one place.
This only counts if the root subnet has signed it: a subnet could say anything about itself. -/
def canisterRanges (c : Certificate) (subnet : ByteArray) : Except String (List (ByteArray × ByteArray)) := do
  let contents := [["canister_ranges".toUTF8, subnet], ["subnet".toUTF8, subnet, "canister_ranges".toUTF8]].flatMap fun path =>
    match c.tree.subtree path with
    | .ok (some tree) => tree.leaves
    | _ => []
  let ranges ← contents.mapM fun bytes => do
    let .array ranges ← Cbor.decode bytes | throw "the ranges of canisters have to be an array"
    ranges.mapM fun
      | .array [.bytes first, .bytes last] => .ok (first, last)
      | _ => throw "a range of canisters has to have two ends"
  return ranges.flatten

/-! ### Checks -/

/-- Checks who has signed the certificate. -/
def checkSignature (c : Certificate) (key : PublicKey) : Except String Unit := do
  if !key.verify ("\x0dic-state-root".toUTF8 ++ c.tree.rootHash) c.signature then throw "the signature of the certificate is wrong"

/-- Checks that the certificate is at most `maxAge` old. By a clock that is behind, it can also be from the future, but only by five minutes. -/
def checkTime (c : Certificate) (now maxAge : Nat) : Except String Unit := do
  let time ← c.time
  if time + maxAge < now then throw s!"the certificate is {(now - time) / 10 ^ 9} seconds old, and it may only be {maxAge / 10 ^ 9}"
  if now + 5 * 60 * 10 ^ 9 < time then
    throw s!"the certificate was made {(time - now) / 10 ^ 9} seconds after now, which has to be in nanoseconds since 1970"

/-- The key of a subnet, if the root subnet says that this one is responsible for the canister. The bytes are the certificate in a delegation. -/
def delegatedKey (subnet bytes : ByteArray) (rootKey : PublicKey) (canister : Principal) (now maxAge : Nat) : Except String PublicKey := do
  let certificate ← decode bytes
  -- Otherwise a subnet could speak for another one.
  if certificate.delegation.isSome then throw "the certificate of a delegation has a delegation itself"
  certificate.checkSignature rootKey
  certificate.checkTime now maxAge
  if !(← certificate.canisterRanges subnet).any fun (first, last) => compare first canister.bytes != .gt && compare canister.bytes last != .gt then
    throw "the delegation does not show that this subnet is responsible for the canister"
  publicKey (← certificate.get ["subnet".toUTF8, subnet, "public_key".toUTF8])

/-- Reads a certificate and checks it: whether the subnet of the canister has signed it, or the root subnet, and whether it is recent. If so, its tree is a
part of the state of that subnet. Times are in nanoseconds, and `now` counts from 1970: in a canister it is `← IC.time`, and in other programs, with
`import Std.Time`, `(← Std.Time.Timestamp.now).toNanosecondsSinceUnixEpoch.toInt.toNat`. -/
def verify (bytes : ByteArray) (rootKey : PublicKey) (canister : Principal) (now : Nat) (maxAge := 5 * 60 * 10 ^ 9)
    (maxDelegationAge := 30 * 24 * 60 * 60 * 10 ^ 9) : Except String Certificate := do
  let certificate ← decode bytes
  let key ← match certificate.delegation with
    | none => pure rootKey
    | some (subnet, bytes) => delegatedKey subnet bytes rootKey canister now maxDelegationAge
  certificate.checkSignature key
  certificate.checkTime now maxAge
  return certificate

/-- What a canister has certified: the hash tree of a witness, if it belongs to the certificate, and `verify` accepts that. -/
def verifyWitness (certificate witness : ByteArray) (rootKey : PublicKey) (canister : Principal) (now : Nat) (maxAge := 5 * 60 * 10 ^ 9) :
    Except String HashTree := do
  let certificate ← verify certificate rootKey canister now maxAge
  let tree ← HashTree.ofCbor (← Cbor.decode witness)
  if (← certificate.get ["canister".toUTF8, canister.bytes, "certified_data".toUTF8]) != tree.rootHash then
    throw "the answer does not belong to the certificate"
  unless tree.wellFormed do throw "the labels in the answer are not in ascending order, or there is a leaf beside them"
  return tree

end Certificate

end IC

import IC.Sha256
import IC.Candid.Class

/-!
Hash trees, as the interface specification defines them ("Certification"): a tree of labels with one hash, from
which parts can be left out without changing that hash. A canister certifies the hash, and shows a part.
-/

namespace IC

inductive HashTree where
  | empty
  /-- Neither side may be `empty` or a `leaf`: DFINITY's clients would take a label that is only left out for one that is not
  there. `HashTree.ofList` makes no such fork. -/
  | fork (left right : HashTree)
  | labeled (label : ByteArray) (tree : HashTree)
  | leaf (contents : ByteArray)
  /-- A part of the tree that was left out: its hash. -/
  | pruned (digest : Digest)
  deriving Inhabited, DecidableEq

namespace HashTree

/-- The hash of `empty`. -/
def emptyDigest : Digest :=
  ⟨0x4e3ed35c, 0x4e2d1ee8, 0x9996483f, 0xb6260a64, 0xcffb6c47, 0xdbab216e, 0x7930e82f, 0x8190d120⟩

/-- The hash of a `fork`: that of `"\x10ic-hashtree-fork"` and the two hashes, which are 81 bytes. -/
@[irreducible] def forkDigest (l r : Digest) : Digest :=
  let s := Sha256.compress Sha256.initial
    ⟨0x1069632d, 0x68617368, 0x74726565, 0x2d666f72,
     l.a >>> 8 ||| 0x6b000000, l.a <<< 24 ||| l.b >>> 8, l.b <<< 24 ||| l.c >>> 8, l.c <<< 24 ||| l.d >>> 8,
     l.d <<< 24 ||| l.e >>> 8, l.e <<< 24 ||| l.f >>> 8, l.f <<< 24 ||| l.g >>> 8, l.g <<< 24 ||| l.h >>> 8,
     l.h <<< 24 ||| r.a >>> 8, r.a <<< 24 ||| r.b >>> 8, r.b <<< 24 ||| r.c >>> 8, r.c <<< 24 ||| r.d >>> 8⟩
  Sha256.compress s
    ⟨r.d <<< 24 ||| r.e >>> 8, r.e <<< 24 ||| r.f >>> 8, r.f <<< 24 ||| r.g >>> 8, r.g <<< 24 ||| r.h >>> 8,
     r.h <<< 24 ||| 0x800000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 648⟩

private def labeledPrefix : ByteArray := "\x13ic-hashtree-labeled".toUTF8
private def leafPrefix : ByteArray := "\x10ic-hashtree-leaf".toUTF8

@[irreducible] def labeledDigest (label : ByteArray) (d : Digest) : Digest := .of (d.pushTo (labeledPrefix ++ label))
@[irreducible] def leafDigest (contents : ByteArray) : Digest := .of (leafPrefix ++ contents)

/-- The root hash, which the specification calls `reconstruct`. -/
def digest : HashTree → Digest
  | empty => emptyDigest
  | fork l r => forkDigest l.digest r.digest
  | labeled l t => labeledDigest l t.digest
  | leaf v => leafDigest v
  | pruned d => d

/-- The root hash, for `setCertifiedData`. -/
def rootHash (t : HashTree) : ByteArray := t.digest.bytes

/-! ## Encoding -/

/-- The head of a CBOR item: its major type, and a number in as few bytes as possible. -/
def pushHead (major : UInt8) (n : Nat) (bytes : ByteArray) : ByteArray :=
  let type := major <<< 5
  let rec rest : Nat → ByteArray → ByteArray
    | 0, bytes => bytes
    | k + 1, bytes => rest k (bytes.push (n >>> (8 * k)).toUInt8)
  if n < 24 then bytes.push (type ||| n.toUInt8)
  else if n < 2 ^ 8 then rest 1 (bytes.push (type ||| 24))
  else if n < 2 ^ 16 then rest 2 (bytes.push (type ||| 25))
  else if n < 2 ^ 32 then rest 4 (bytes.push (type ||| 26))
  else rest 8 (bytes.push (type ||| 27))

private def blob (contents bytes : ByteArray) : ByteArray := pushHead 2 contents.size bytes ++ contents

/-- Appends the tree in CBOR. -/
def pushCbor : HashTree → ByteArray → ByteArray
  | empty, bytes => (bytes.push 0x81).push 0
  | fork l r, bytes => r.pushCbor (l.pushCbor ((bytes.push 0x83).push 1))
  | labeled l t, bytes => t.pushCbor (blob l ((bytes.push 0x83).push 2))
  | leaf v, bytes => blob v ((bytes.push 0x82).push 3)
  | pruned d, bytes => d.pushTo ((((bytes.push 0x82).push 4).push 0x58).push 32)

/-- The tree as clients read it: in CBOR, with the tag that says so. -/
def toCbor (t : HashTree) : ByteArray := t.pushCbor ⟨#[0xd9, 0xd9, 0xf7]⟩

/-! ## Lookup

What a client does with a witness (see `IC.Agent.Certificate`). Canisters that get witnesses from others need it too. -/

/-- What a tree says about a path. -/
inductive Lookup where
  | found (contents : ByteArray)
  /-- There is nothing at this path. -/
  | absent
  /-- That part of the tree was left out. This proves nothing. -/
  | unknown
  /-- There is something at this path, but no contents. -/
  | error
  deriving Inhabited, DecidableEq

/-- The trees that the forks at the root hold together: `flatten_forks` in the specification. -/
def parts : HashTree → List HashTree
  | empty => []
  | fork l r => l.parts ++ r.parts
  | t => [t]

/-- What the parts of a tree say about a label: the tree under it, or that it is not there, or nothing. -/
def find (l : ByteArray) : List HashTree → Option (Option HashTree)
  | [] => some none
  | [leaf _] => some none
  | ts => go false ts
where
  /-- `hidden`: something is left out since the last label. -/
  go (hidden : Bool) : List HashTree → Option (Option HashTree)
    | [] => if hidden then none else some none
    | labeled l' t :: ts => match compare l' l with
      | .lt => go false ts
      | .eq => some (some t)
      | .gt => if hidden then none else some none
    | _ :: ts => go true ts

/-- What the tree says about a path of labels. -/
def lookup : List ByteArray → HashTree → Lookup
  | [], empty => .absent
  | [], leaf v => .found v
  | [], pruned _ => .unknown
  | [], _ => .error
  | l :: ls, t => match find l t.parts with
    | none => .unknown
    | some none => .absent
    | some (some t) => lookup ls t

/-- Joins two witnesses that come from the same tree: the result shows what either shows. -/
def merge : HashTree → HashTree → HashTree
  | pruned _, t => t
  | t, pruned _ => t
  | fork l r, fork l' r' => fork (l.merge l') (r.merge r')
  | labeled l t, labeled _ t' => labeled l (t.merge t')
  | t, _ => t

end HashTree

/-! ## Labels and values -/

/-- A hash is a `blob` of 32 bytes. -/
instance : CandidType Digest := .via (condition := "32 bytes") Digest.bytes fun bytes => match Digest.ofBytes? bytes with
  | some digest => .ok digest
  | none => .error s!"a SHA-256 hash has 32 bytes, and not {bytes.size}"

/-- A type whose values can be labels. Labels are ordered by their bytes. -/
class ToLabel (κ : Type) where
  toLabel : κ → ByteArray
  /-- Different keys have different labels. Else one could take the place of another. -/
  injective {a b : κ} : toLabel a = toLabel b → a = b

export ToLabel (toLabel)

@[simp] theorem toLabel_inj [ToLabel κ] {a b : κ} : toLabel a = toLabel b ↔ a = b := ⟨ToLabel.injective, fun h => h ▸ rfl⟩

/-- The labels of another type: `instance : ToLabel UserId := .via UserId.number`. -/
@[reducible] def ToLabel.via [ToLabel β] (f : α → β)
    (injective : ∀ {a b : α}, f a = f b → a = b := by intro a b h; cases a; cases b; simp_all) : ToLabel α :=
  ⟨fun a => toLabel (f a), fun h => injective (ToLabel.injective h)⟩

instance : ToLabel ByteArray := ⟨id, id⟩
instance : ToLabel String := ⟨String.toUTF8, String.toByteArray_inj.1⟩
instance : ToLabel Principal := ⟨Principal.bytes, fun h => by cases ‹Principal›; cases ‹Principal›; cases h; rfl⟩
instance : ToLabel Digest := ⟨Digest.bytes, Digest.bytes_inj.1⟩
/-- The highest byte first, so that labels are ordered as the numbers are. -/
instance : ToLabel UInt32 := ⟨Digest.pushWord (.emptyWithCapacity 4), fun h => (Digest.pushWord_inj.1 h).2⟩
instance : ToLabel UInt64 := ⟨fun n => Digest.pushWord (Digest.pushWord (.emptyWithCapacity 8) (n >>> 32).toUInt32) n.toUInt32, fun {a b} h => by
  have ⟨h, low⟩ := Digest.pushWord_inj.1 h
  have ⟨_, high⟩ := Digest.pushWord_inj.1 h
  have := a.toNat_lt
  have := b.toNat_lt
  simp [← UInt32.toNat_inj, Nat.shiftRight_eq_div_pow] at low high
  exact UInt64.toNat_inj.1 (by omega)⟩

/-- A type whose values can be certified: each stands for a hash tree. Clients have to know which, so there is an instance only
for types with an obvious one. For others you decide: `instance : ToHashTree Article := .candid`. If you make the tree yourself,
its labels have to be in ascending order, each only once. -/
class ToHashTree (α : Type) where
  toHashTree : α → HashTree
  /-- The hash of that tree. An instance can say how to get it without the tree. -/
  digest (a : α) : { d : Digest // d = (toHashTree a).digest } := ⟨(toHashTree a).digest, rfl⟩

export ToHashTree (toHashTree)

namespace ToHashTree

/-- The tree of another value. -/
@[reducible] def via [ToHashTree β] (f : α → β) : ToHashTree α := ⟨fun a => toHashTree (f a), fun a => digest (f a)⟩

end ToHashTree

instance : ToHashTree HashTree := ⟨id, fun t => ⟨t.digest, rfl⟩⟩
/-- Bytes, text and principals are leaves as they are. -/
instance : ToHashTree ByteArray := ⟨.leaf, fun b => ⟨HashTree.leafDigest b, rfl⟩⟩
instance : ToHashTree String := .via String.toUTF8
instance : ToHashTree Principal := .via Principal.bytes
instance : ToHashTree Digest := .via Digest.bytes
/-- A label that is only there: a leaf without contents. -/
instance : ToHashTree Unit := .via fun _ => ByteArray.empty
/-- Natural numbers are leaves in LEB128, as in the state tree of the Internet Computer and in ICRC-3. -/
instance : ToHashTree Nat := .via (Candid.pushNat · .empty)
instance : ToHashTree UInt64 := .via UInt64.toNat
instance : ToHashTree UInt32 := .via UInt32.toNat
/-- With `none` there is nothing: clients find that the label is absent. -/
instance [ToHashTree α] : ToHashTree (Option α) where
  toHashTree | some a => toHashTree a | none => .empty
  digest | some a => ToHashTree.digest a | none => ⟨HashTree.emptyDigest, rfl⟩

/-- A leaf with the Candid message of the value. -/
@[reducible] def ToHashTree.candid [CandidType α] : ToHashTree α := .via (encodeCandid (α := α))

end IC

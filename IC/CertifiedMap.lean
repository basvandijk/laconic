import IC.CertifiedMap.Update
import IC.Candid.Containers

/-!
Maps whose contents can be certified.
-/

namespace IC

open CertifiedMap (Trie) in
/-- A map whose contents can be certified. -/
structure CertifiedMap (κ α : Type) [ToLabel κ] [ToHashTree α] where
  /-- The entries, if there are any. -/
  trie : Option (Trie κ α)
  /-- The hash of the tree. -/
  digest : Digest
  /-- The number of entries. -/
  size : Nat
  /-- The tree is in order, and what is stored about it is true. Canisters do not have this field: it is a proof. -/
  valid : match trie with
    | none => digest = HashTree.emptyDigest ∧ size = 0
    | some t => t.Valid ∧ digest = t.toHashTree.digest ∧ size = t.toList.length

namespace CertifiedMap
open Trie (bitAt difference difference_eq)
variable {κ α : Type} [ToLabel κ] [ToHashTree α]

def empty : CertifiedMap κ α := ⟨none, HashTree.emptyDigest, 0, ⟨rfl, rfl⟩⟩
instance : EmptyCollection (CertifiedMap κ α) := ⟨empty⟩
instance : Inhabited (CertifiedMap κ α) := ⟨empty⟩

def isEmpty (m : CertifiedMap κ α) : Bool := m.trie.isNone

/-- The root hash, for `setCertifiedData`. -/
def rootHash (m : CertifiedMap κ α) : ByteArray := m.digest.bytes

def get? (m : CertifiedMap κ α) (k : κ) : Option α := m.trie.bind (·.get? (toLabel k))
def contains (m : CertifiedMap κ α) (k : κ) : Bool := (m.get? k).isSome
def getD (m : CertifiedMap κ α) (k : κ) (default : α) : α := (m.get? k).getD default
instance : GetElem? (CertifiedMap κ α) κ α fun m k => m.contains k where
  getElem m k h := (m.get? k).get h
  getElem? := get?

@[inline] def foldl (f : β → κ → α → β) (init : β) (m : CertifiedMap κ α) : β := match m.trie with
  | none => init
  | some t => t.foldl f init
/-- The entries, in the order of their labels. -/
def toList (m : CertifiedMap κ α) : List (κ × α) := match m.trie with
  | none => []
  | some t => t.before []
@[always_inline] instance [Monad μ] : ForIn μ (CertifiedMap κ α) (κ × α) := ⟨fun m init f => forIn m.toList init f⟩

/-- An entry for `k`, whose label is known, and its hash. -/
@[inline] def newEntry (label : ByteArray) (k : κ) (a : α) : Trie κ α × Digest :=
  let d := (ToHashTree.digest a).1
  (.mkEntry k a d, HashTree.labeledDigest label d)
theorem newEntry_eq {k : κ} {a : α} : newEntry (toLabel k) k a = (.single k a, (Trie.single k a).toHashTree.digest) := by
  show (Trie.single k a, _) = _
  simp [Trie.single, HashTree.digest, (ToHashTree.digest a).2]

/-- Sets the value at `k`. -/
def insert (m : CertifiedMap κ α) (k : κ) (a : α) : CertifiedMap κ α :=
  let label := toLabel k
  let new := newEntry label k a
  match m with
  | ⟨none, _, _, _⟩ => ⟨some new.1, new.2, 1, by simp [new, label, newEntry_eq]⟩
  | ⟨some t, digest, size, h⟩ => match hd : difference label (toLabel (t.closest label).1) with
    | none =>
      let r := Trie.replace label new.1 new.2 t
      ⟨some r.1, r.2, size, by
        simp only [r, new, label, newEntry_eq]
        have := h.1.replace (a := a) (difference_eq hd).symm
        exact ⟨this.valid, this.digest, h.2.2.trans Trie.length_replace.symm⟩⟩
    | some bit =>
      let r := Trie.add label bit new.1 new.2 t digest
      ⟨some r.1, r.2, size + 1, by
        simp only [r, new, label, newEntry_eq]
        have := h.1.add (a := a) (difference_eq hd)
        rw [← h.2.1] at this
        exact ⟨this.valid, this.digest, (congrArg (· + 1) h.2.2).trans Trie.length_add.symm⟩⟩

/-- Removes what is at `k`. -/
def erase (m : CertifiedMap κ α) (k : κ) : CertifiedMap κ α :=
  let label := toLabel k
  match m with
  | ⟨none, _, _, _⟩ => m
  | ⟨some t, digest, size, h⟩ =>
    if hk : (t.get? label).isSome then match hr : t.remove label with
      | none => empty
      | some (t', digest) => ⟨some t', digest, size - 1, by
          have hk : toLabel (t.closest label).1 = label := by simpa [Trie.get?] using hk
          have ⟨h₁, h₂, _, h₃⟩ := (hr ▸ h.1.remove hk : Trie.Removed label t (some (t', digest)))
          exact ⟨h₁, h₂, by rw [h.2.2]; omega⟩⟩
    else m

/-- Changes what is at `k`: `none` stands for nothing. -/
def alter (m : CertifiedMap κ α) (k : κ) (f : Option α → Option α) : CertifiedMap κ α := match f (m.get? k) with
  | some a => m.insert k a
  | none => m.erase k

/-- Changes the value at `k`, if there is one. -/
def modify (m : CertifiedMap κ α) (k : κ) (f : α → α) : CertifiedMap κ α := match m.get? k with
  | some a => m.insert k (f a)
  | none => m

def toHashTree (m : CertifiedMap κ α) : HashTree := match m.trie with
  | none => .empty
  | some t => t.toHashTree

theorem digest_toHashTree (m : CertifiedMap κ α) : m.toHashTree.digest = m.digest := by
  obtain ⟨_ | t, digest, size, h⟩ := m
  · exact h.1.symm
  · exact h.2.1.symm

instance : ToHashTree (CertifiedMap κ α) := ⟨toHashTree, fun m => ⟨m.digest, m.digest_toHashTree.symm⟩⟩

/-- A part of the hash tree that proves which entries the map has from `first` to `last`. -/
def witnessRange (m : CertifiedMap κ α) (first last : κ) (reveal : α → HashTree := IC.toHashTree) : HashTree :=
  let (a, b) := (toLabel first, toLabel last)
  match m.trie with
  | none => .empty
  | some t =>
    if compare a b == .gt then .pruned m.digest else
    let lo := t.le a (difference a (toLabel (t.closest a).1))
    let hi := t.ge b (difference b (toLabel (t.closest b).1))
    t.between (fun label => compare a label != .gt && compare label b != .gt) reveal (lo.map (toLabel ·.1)) (hi.map (toLabel ·.1))

/-- A part of the hash tree that proves what the map has at `k`, or that it has nothing there. -/
def witness (m : CertifiedMap κ α) (k : κ) (reveal : α → HashTree := IC.toHashTree) : HashTree := m.witnessRange k k reveal

/-- The tree with nothing of it shown: only its hash. -/
def hidden (m : CertifiedMap κ α) : HashTree := .pruned m.digest

/-- The entries from `first` to `last`, in ascending order. -/
def range (m : CertifiedMap κ α) (first last : κ) : List (κ × α) :=
  let (a, b) := (toLabel first, toLabel last)
  match m.trie with
  | none => []
  | some t => match t.ge a (difference a (toLabel (t.closest a).1)), t.le b (difference b (toLabel (t.closest b).1)) with
    | some lo, some hi =>
      let (lo, hi) := (toLabel lo.1, toLabel hi.1)
      if compare lo hi == .gt then [] else t.entries lo hi []
    | _, _ => []

/-! ## Many entries at once -/

/-- A map that gets entries one after another, in ascending order: each fork is made, and hashed, once. -/
inductive Growing (κ α : Type) [ToLabel κ] [ToHashTree α] where
  /-- `tree` is the last entry, which has `label`. Those of `before` are to the left of it. -/
  | ascending (label : ByteArray) (tree : Trie κ α) (digest : Digest) (before : List (Nat × Trie κ α × Digest)) (size : Nat)
    (valid : Trie.Ascending label tree digest before size)
  | map (m : CertifiedMap κ α)

namespace Growing

def toMap : Growing κ α → CertifiedMap κ α
  | ascending _ tree digest before size h =>
    let r := Trie.join 0 tree digest before
    ⟨some r.1, r.2.1, size, have ⟨h₁, h₂, h₃⟩ := h.join; ⟨h₁, h₂, h.size_eq.trans (congrArg _ h₃.symm)⟩⟩
  | map m => m

def add (g : Growing κ α) (k : κ) (a : α) : Growing κ α :=
  let label := toLabel k
  let new := newEntry label k a
  match g with
  | map m =>
    if m.isEmpty then ascending label new.1 new.2 [] 1 (by simp only [new, label, newEntry_eq]; exact .single)
    else map (m.insert k a)
  | ascending last tree digest before size h => match hd : difference last label with
    | some bit =>
      if hb : bitAt label bit then
        let r := Trie.join bit tree digest before
        ascending label new.1 new.2 ((bit, r.1, r.2.1) :: r.2.2) (size + 1)
          (by simp only [new, label, newEntry_eq]; exact (h.add (difference_eq hd) hb).1)
      else map (g.toMap.insert k a)
    | none => map (g.toMap.insert k a)

end Growing

/-- Entries that come in any order. If they do not ascend, they are put in order before the tree is made: each insertion into a
tree makes the hashes of a whole path again. -/
inductive Entries (κ α : Type) [ToLabel κ] [ToHashTree α] where
  | ascending (map : Growing κ α)
  | unordered (entries : Std.TreeMap κ α (compareOn toLabel))

namespace Entries

def add : Entries κ α → κ → α → Entries κ α
  | ascending g, k, a => match g.add k a with
    | .map m => unordered (m.foldl (·.insert · ·) {})
    | g => ascending g
  | unordered entries, k, a => unordered (entries.insert k a)

def toMap : Entries κ α → CertifiedMap κ α
  | ascending g => g.toMap
  | unordered entries => (entries.foldl (·.add · ·) (Growing.map ∅)).toMap

end Entries

/-- A map with these entries. Of two with the same key it gets the last one. -/
def ofList (l : List (κ × α)) : CertifiedMap κ α := (l.foldl (fun es (k, a) => es.add k a) (Entries.ascending (.map ∅))).toMap

instance : Repr (CertifiedMap κ α) := ⟨fun m _ => s!"CertifiedMap with {m.size} entries"⟩

open IC.Candid CandidType in
instance [CandidType κ] [CandidType α] : CandidType (CertifiedMap κ α) where
  type := .vec (entryType κ α)
  encode m bs := m.foldl (fun bs k a => encode a (encode k bs)) (pushNat m.size bs)
  decode := distinct (·.size) ((vector entry (fun es (k, a) => es.add k a) (Entries.ascending (.map ∅))).map Entries.toMap)

end CertifiedMap

/-- A tree with these labels at its root, in any order: what a canister certifies that has several things to certify. -/
def HashTree.ofList (labels : List (String × HashTree)) : HashTree := (CertifiedMap.ofList labels).toHashTree

namespace ToHashTree

/-- A field of a structure: its hash, and its tree, which is made only when something shows it. -/
structure Field where
  private mk ::
  private tree : Unit → HashTree
  private digest : { d : Digest // d = (tree ()).digest }

def Field.of [ToHashTree α] (a : α) : Field := ⟨fun _ => toHashTree a, ToHashTree.digest a⟩
instance : ToHashTree Field := ⟨fun f => f.tree (), fun f => f.digest⟩

/-- A structure with a label for each field, so that clients can check one without the others:
`instance : ToHashTree Profile := .fields fun p => [("name", .of p.name), ("age", .of p.age)]`. -/
@[reducible] def fields (fields : α → List (String × Field)) : ToHashTree α := .via fun a => CertifiedMap.ofList (fields a)

end ToHashTree

end IC

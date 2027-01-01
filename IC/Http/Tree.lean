import IC.Http.Path
import IC.CertifiedMap

/-!
The hash tree of a site: which response each path has. It has only the hashes of the responses, 32 bytes for each, and not their bodies.
-/

namespace IC.Http.Internal

/-! ## Entries -/

/-- The hash of a response, below which the tree has an empty leaf. -/
structure Answer where
  response : Digest
  deriving DecidableEq, Inhabited

instance : ToHashTree Answer where
  toHashTree a := .labeled a.response.bytes (.leaf .empty)
  digest a := ⟨HashTree.labeledDigest a.response.bytes (HashTree.leafDigest .empty), rfl⟩

/-- What a path has in the tree. -/
inductive Entry where
  /-- Responses, by the hash of the request, and before that the hash of the expression that says what is covered. -/
  | page (expression : Digest) (answers : CertifiedMap Digest Answer)
  /-- Nothing that a gateway takes: an update call answers here. The entry keeps a page for all paths, such as a 404, from being an answer. -/
  | byUpdate
  deriving Inhabited

instance : ToHashTree Entry where
  toHashTree
    | .page e answers => .labeled e.bytes answers.toHashTree
    | .byUpdate => .leaf .empty
  digest
    | .page e answers => ⟨HashTree.labeledDigest e.bytes answers.digest, by rw [HashTree.digest, answers.digest_toHashTree]⟩
    | .byUpdate => ⟨HashTree.leafDigest .empty, rfl⟩

/-- The part of an entry that is about the request with this hash. -/
def Entry.witness (e : Entry) (request : Digest) : HashTree := match e with
  | .page e answers => .labeled e.bytes (answers.witness request)
  | .byUpdate => .leaf .empty

/-! ## Folders -/

/-- What is at a label: an entry, or more labels. -/
inductive Node (φ : Type) where
  | entry (e : Entry)
  | folder (below : φ)

instance [ToHashTree φ] : ToHashTree (Node φ) where
  toHashTree
    | .entry e => toHashTree e
    | .folder t => toHashTree t
  digest
    | .entry e => ToHashTree.digest e
    | .folder t => ToHashTree.digest t

/-- Folders in folders, at most so many. -/
def Level : Nat → (φ : Type) × ToHashTree φ
  | 0 => ⟨Unit, inferInstance⟩
  | n + 1 => have := (Level n).2; ⟨CertifiedMap String (Node (Level n).1), inferInstance⟩

abbrev Folder (n : Nat) : Type := (Level n).1
instance (n : Nat) : ToHashTree (Folder n) := (Level n).2

/-- What is at some labels. -/
inductive Sight where
  | nothing
  | entry (e : Entry)
  /-- More labels, or a path that goes on below an entry. -/
  | other

def Sight.entry? : Sight → Option Entry
  | .entry e => some e
  | _ => none

namespace Folder

/-- A folder with room for `n` more levels below it, as what it is. -/
abbrev Map (n : Nat) : Type := CertifiedMap String (Node (Folder n))

def empty : (n : Nat) → Folder n
  | 0 => ()
  | n + 1 => (∅ : Map n)
instance : EmptyCollection (Folder n) := ⟨empty n⟩
instance : Inhabited (Folder n) := ⟨∅⟩

def isEmpty : {n : Nat} → Folder n → Bool
  | 0, _ => true
  | n + 1, t => CertifiedMap.isEmpty (t : Map n)

/-- Puts an entry at a path of labels, which has at most `n` of them. -/
def insert : {n : Nat} → Folder n → List String → Entry → Folder n
  | 0, t, _, _ => t
  | _ + 1, t, [], _ => t
  | n + 1, t, [label], e => CertifiedMap.insert (t : Map n) label (.entry e)
  | n + 1, t, label :: labels, e =>
    let t : Map n := t
    let below : Folder n := match t[label]? with
      | some (.folder t) => t
      | _ => ∅
    t.insert label (.folder (insert below labels e))

/-- Takes out what is at a path of labels, and folders that are empty then. -/
def erase : {n : Nat} → Folder n → List String → Folder n
  | 0, t, _ => t
  | _ + 1, t, [] => t
  | n + 1, t, [label] => CertifiedMap.erase (t : Map n) label
  | n + 1, t, label :: labels =>
    let t : Map n := t
    match t[label]? with
    | some (.folder below) =>
      let below := erase below labels
      if below.isEmpty then t.erase label else t.insert label (.folder below)
    | _ => t

def look : {n : Nat} → Folder n → List String → Sight
  | 0, _, _ => .other
  | _ + 1, _, [] => .other
  | n + 1, t, label :: labels =>
    let t : Map n := t
    match t[label]?, labels with
    | none, _ => .nothing
    | some (.entry e), [] => .entry e
    | some (.folder below), label :: labels => look below (label :: labels)
    | _, _ => .other

/-- The part of the tree that shows what is at some labels, or that nothing is there. `reveal` says what it shows of an entry. -/
def witness (reveal : Entry → HashTree) : {n : Nat} → Folder n → List String → HashTree
  | 0, t, _ => toHashTree t
  | n + 1, t, [] => .pruned (CertifiedMap.digest (t : Map n))
  | n + 1, t, label :: labels => CertifiedMap.witness (t : Map n) label fun
    | .entry e => reveal e
    | .folder t => witness reveal t labels

end Folder

/-! ## Sites -/

/-- Where an entry stands: it is for exactly this path, or for all paths that begin like this, of which the nearest entry counts. With an empty path
that is every path. -/
structure Place where
  path : Path
  all : Bool := false
  deriving DecidableEq, Ord, Inhabited

/-- Its labels in the tree. -/
def Place.labels (p : Place) : List String := p.path ++ [if p.all then "<*>" else "<$>"]

/-- The entries of a site. -/
abbrev Site : Type := Folder (Path.maxDepth + 1)

/-- The places where gateways look for the answer to a request, the nearest first. An entry for all paths below `/a/` counts for `/a/b` as well. -/
def places : Path → List (List String)
  | [] => [["<$>"], ["<*>"]]
  | s :: path => (places path).map (s :: ·) ++ (if s = "" then [] else [["", "<*>"]]) ++ [["<*>"]]

namespace Site

def insert (site : Site) (place : Place) (e : Entry) : Site := Folder.insert site place.labels e
def erase (site : Site) (place : Place) : Site := Folder.erase site place.labels
def get? (site : Site) (place : Place) : Option Entry := (Folder.look site place.labels).entry?

/-- The entry at the first of these places where something is. -/
def findAt (site : Folder n) : List (List String) → Option (List String × Entry)
  | [] => none
  | labels :: rest => match site.look labels with
    | .nothing => findAt site rest
    | .entry e => some (labels, e)
    | .other => none

/-- What the tree has at the first of these places where something is, and that there is nothing at those before. -/
def witnessAt (reveal : Entry → HashTree) (site : Folder n) : List (List String) → HashTree
  | [] => .pruned (ToHashTree.digest site)
  | labels :: rest => match site.look labels with
    | .nothing => (site.witness reveal labels).merge (witnessAt reveal site rest)
    | _ => site.witness reveal labels

/-- What answers a request for this path: the labels of the entry, and the entry. -/
def find (site : Site) (path : Path) : Option (List String × Entry) := findAt site (places path)
/-- The part of the tree that proves this, for the request with this hash. -/
def witness (site : Site) (path : Path) (request : Digest) : HashTree := witnessAt (·.witness request) site (places path)

end Site
end IC.Http.Internal

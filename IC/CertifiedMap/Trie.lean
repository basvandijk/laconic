import IC.HashTree

/-!
The tree inside a certified map.
-/

namespace IC.CertifiedMap

namespace Trie

/-! ## The bits of a label

Bit 9p says whether the label has a byte p, and 9p+1 … 9p+8 are the bits of that byte, the highest first. So labels
are ordered as their bits are, also where one is the start of the other. -/

def bitAt (label : ByteArray) (i : Nat) : Bool :=
  let p := i / 9
  if h : p < label.size then
    let j := i % 9
    j == 0 || (label[p] >>> (8 - j).toUInt8) &&& 1 == 1
  else false

/-- The number of the highest bit of a byte other than 0, counted from 1. -/
def highest (b : UInt8) : Nat :=
  if b ≥ 16 then if b ≥ 64 then if b ≥ 128 then 1 else 2 else if b ≥ 32 then 3 else 4
  else if b ≥ 4 then if b ≥ 8 then 5 else 6 else if b ≥ 2 then 7 else 8

/-- The first bit in which two labels differ. -/
def difference (a b : ByteArray) (p : Nat := 0) : Option Nat :=
  if h : p < a.size then
    if h' : p < b.size then
      if a[p] = b[p] then difference a b (p + 1) else some (9 * p + highest (a[p] ^^^ b[p]))
    else some (9 * p)
  else if p < b.size then some (9 * p) else none
termination_by a.size - p

end Trie

/-! ## The tree -/

/-- Entries in a tree that the bits of their labels give, so its shape depends only on the labels in it. -/
inductive Trie (κ α : Type) where
  /-- The rest is the hash of the value, which can be large. -/
  | entry (key : κ) (value : α) (d₀ d₁ d₂ d₃ d₄ d₅ d₆ d₇ : UInt32)
  /-- Labels that agree before `bit`. Those in `left` have a 0 there, and those in `right` a 1. The rest are the hashes
  of `left` and `right`: they are here because a message pays for each block of memory that it touches. -/
  | fork (bit : Nat) (left right : Trie κ α) (l₀ l₁ l₂ l₃ l₄ l₅ l₆ l₇ r₀ r₁ r₂ r₃ r₄ r₅ r₆ r₇ : UInt32)

namespace Trie

variable {κ α : Type}

@[inline] def mkFork (bit : Nat) (l r : Trie κ α) (dl dr : Digest) : Trie κ α :=
  let ⟨l₀, l₁, l₂, l₃, l₄, l₅, l₆, l₇⟩ := dl
  let ⟨r₀, r₁, r₂, r₃, r₄, r₅, r₆, r₇⟩ := dr
  fork bit l r l₀ l₁ l₂ l₃ l₄ l₅ l₆ l₇ r₀ r₁ r₂ r₃ r₄ r₅ r₆ r₇

@[inline] def mkEntry (k : κ) (a : α) (d : Digest) : Trie κ α :=
  let ⟨d₀, d₁, d₂, d₃, d₄, d₅, d₆, d₇⟩ := d
  entry k a d₀ d₁ d₂ d₃ d₄ d₅ d₆ d₇

/-! What only reads the tree borrows it (`@&`). Otherwise it would count references to both children of each fork on its way,
and a message pays for the memory of the one that it does not need, too. -/

/-- The entry that shares the most bits with the label. -/
def closest (label : @& ByteArray) (t : @& Trie κ α) : κ × α := match t with
  | entry k a .. => (k, a)
  | fork b l r .. => if bitAt label b then r.closest label else l.closest label

def get? [ToLabel κ] (t : Trie κ α) (label : ByteArray) : Option α :=
  let (k, a) := t.closest label
  if toLabel k == label then some a else none

def first (t : @& Trie κ α) : κ × α := match t with
  | entry k a .. => (k, a)
  | fork _ l .. => l.first
def last (t : @& Trie κ α) : κ × α := match t with
  | entry k a .. => (k, a)
  | fork _ _ r .. => r.last

/-- Replaces the entry with this label, which is in the tree. The results are the new tree and its hash. -/
def replace (label : ByteArray) (new : Trie κ α) (digest : Digest) : Trie κ α → Trie κ α × Digest
  | entry .. => (new, digest)
  | fork b l r l₀ l₁ l₂ l₃ l₄ l₅ l₆ l₇ r₀ r₁ r₂ r₃ r₄ r₅ r₆ r₇ =>
    if bitAt label b then
      let (r, dr) := replace label new digest r
      let dl := ⟨l₀, l₁, l₂, l₃, l₄, l₅, l₆, l₇⟩
      (mkFork b l r dl dr, HashTree.forkDigest dl dr)
    else
      let (l, dl) := replace label new digest l
      let dr := ⟨r₀, r₁, r₂, r₃, r₄, r₅, r₆, r₇⟩
      (mkFork b l r dl dr, HashTree.forkDigest dl dr)

/-- Adds an entry, whose label differs from the closest one in bit `d` for the first time. `here` is the hash of the tree. -/
def add (label : ByteArray) (d : Nat) (new : Trie κ α) (digest : Digest) (t : Trie κ α) (here : Digest) : Trie κ α × Digest :=
  match t with
  | entry .. =>
    if bitAt label d then (mkFork d t new here digest, HashTree.forkDigest here digest)
    else (mkFork d new t digest here, HashTree.forkDigest digest here)
  | fork b l r l₀ l₁ l₂ l₃ l₄ l₅ l₆ l₇ r₀ r₁ r₂ r₃ r₄ r₅ r₆ r₇ =>
    let dl := ⟨l₀, l₁, l₂, l₃, l₄, l₅, l₆, l₇⟩
    let dr := ⟨r₀, r₁, r₂, r₃, r₄, r₅, r₆, r₇⟩
    if d < b then
      let t := mkFork b l r dl dr
      if bitAt label d then (mkFork d t new here digest, HashTree.forkDigest here digest)
      else (mkFork d new t digest here, HashTree.forkDigest digest here)
    else if bitAt label b then
      let (r, dr) := add label d new digest r dr
      (mkFork b l r dl dr, HashTree.forkDigest dl dr)
    else
      let (l, dl) := add label d new digest l dl
      (mkFork b l r dl dr, HashTree.forkDigest dl dr)

/-- Removes the entry with this label, which is in the tree. -/
def remove (label : ByteArray) : Trie κ α → Option (Trie κ α × Digest)
  | entry .. => none
  | fork b l r l₀ l₁ l₂ l₃ l₄ l₅ l₆ l₇ r₀ r₁ r₂ r₃ r₄ r₅ r₆ r₇ =>
    let dl := ⟨l₀, l₁, l₂, l₃, l₄, l₅, l₆, l₇⟩
    let dr := ⟨r₀, r₁, r₂, r₃, r₄, r₅, r₆, r₇⟩
    if bitAt label b then match r.remove label with
      | none => some (l, dl)
      | some (r, dr) => some (mkFork b l r dl dr, HashTree.forkDigest dl dr)
    else match l.remove label with
      | none => some (r, dr)
      | some (l, dl) => some (mkFork b l r dl dr, HashTree.forkDigest dl dr)

@[specialize] def foldl (f : β → κ → α → β) (init : β) : Trie κ α → β
  | entry k a .. => f init k a
  | fork _ l r .. => r.foldl f (l.foldl f init)

/-- Puts the entries before those of a list. -/
def before (rest : List (κ × α)) (t : @& Trie κ α) : List (κ × α) := match t with
  | entry k a .. => (k, a) :: rest
  | fork _ l r .. => l.before (r.before rest)

/-- Puts trees before `tree` that fork after `bit`. -/
def join (bit : Nat) (tree : Trie κ α) (digest : Digest) : List (Nat × Trie κ α × Digest) → Trie κ α × Digest × List (Nat × Trie κ α × Digest)
  | [] => (tree, digest, [])
  | (b, l, dl) :: before =>
    if b < bit then (tree, digest, (b, l, dl) :: before)
    else join bit (mkFork b l tree dl digest) (HashTree.forkDigest dl digest) before

/-- The entries from this label of the tree on, before those of a list. -/
def entriesFrom (lo : @& ByteArray) (rest : List (κ × α)) (t : @& Trie κ α) : List (κ × α) := match t with
  | entry k a .. => (k, a) :: rest
  | fork b l r .. => if bitAt lo b then r.entriesFrom lo rest else l.entriesFrom lo (r.before rest)

/-- The entries up to this label of the tree. -/
def entriesTo (hi : @& ByteArray) (rest : List (κ × α)) (t : @& Trie κ α) : List (κ × α) := match t with
  | entry k a .. => (k, a) :: rest
  | fork b l r .. => if bitAt hi b then l.before (r.entriesTo hi rest) else l.entriesTo hi rest

section
variable [ToLabel κ]

/-- The last entry whose label is at most this one. `d` is the first bit in which it differs from the closest one, if it does. -/
def le (label : @& ByteArray) (d : @& Option Nat) (t : @& Trie κ α) : Option (κ × α) := match t with
  | entry k a .. => if d.all (bitAt label ·) then some (k, a) else none
  | t@(fork b l r ..) =>
    if d.any (· < b) then if d.all (bitAt label ·) then some t.last else none
    else if bitAt label b then r.le label d <|> some l.last else l.le label d

/-- The first entry whose label is at least this one. -/
def ge (label : @& ByteArray) (d : @& Option Nat) (t : @& Trie κ α) : Option (κ × α) := match t with
  | entry k a .. => if d.any (bitAt label ·) then none else some (k, a)
  | t@(fork b l r ..) =>
    if d.any (· < b) then if d.any (bitAt label ·) then none else some t.first
    else if bitAt label b then r.ge label d else l.ge label d <|> some r.first

/-- The entries between two labels of the tree, before those of a list. -/
def entries (lo hi : @& ByteArray) (rest : List (κ × α)) (t : @& Trie κ α) : List (κ × α) := match t with
  | entry k a .. => (k, a) :: rest
  | fork b l r .. =>
    -- Both labels are on one side, or `lo` is on the left and `hi` on the right.
    if bitAt lo b then r.entries lo hi rest
    else if bitAt hi b then l.entriesFrom lo (r.entriesTo hi rest)
    else l.entries lo hi rest

variable [ToHashTree α]

/-- The whole tree. -/
def toHashTree (t : @& Trie κ α) : HashTree := match t with
  | entry k a .. => .labeled (toLabel k) (IC.toHashTree a)
  | fork _ l r .. => .fork l.toHashTree r.toHashTree

/-- The part between two labels of the tree. Without a label it goes to the end. The values are there of the labels that are `shown`. -/
def between (shown : ByteArray → Bool) (reveal : α → HashTree) (lo hi : @& Option ByteArray) (t : @& Trie κ α) : HashTree := match t with
  | entry k a d₀ d₁ d₂ d₃ d₄ d₅ d₆ d₇ =>
    let label := toLabel k
    .labeled label (if shown label then reveal a else .pruned ⟨d₀, d₁, d₂, d₃, d₄, d₅, d₆, d₇⟩)
  | fork b l r l₀ l₁ l₂ l₃ l₄ l₅ l₆ l₇ r₀ r₁ r₂ r₃ r₄ r₅ r₆ r₇ =>
    let left := if lo.any (bitAt · b) then .pruned ⟨l₀, l₁, l₂, l₃, l₄, l₅, l₆, l₇⟩
      else l.between shown reveal lo (hi.filter (!bitAt · b))
    let right := if hi.any (!bitAt · b) then .pruned ⟨r₀, r₁, r₂, r₃, r₄, r₅, r₆, r₇⟩
      else r.between shown reveal (lo.filter (bitAt · b)) hi
    .fork left right

end

end Trie

end IC.CertifiedMap

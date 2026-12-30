/-
What a store of trees is: which entries the pages of a tree stand for, which pages it has, and what has to hold of them.

All of this is read from the memory by functions, so nothing has to be guessed: `entries S s root` are the entries of the
tree whose first page is `root`, in the memory `s` with pages of `S` bytes.
-/
import Proofs.Cell

namespace IC.StableTree

/-- The sizes that a page can have. -/
class PageSize (S : Nat) : Prop where
  ge : 256 ≤ S
  le : S ≤ 65536

/-! ## Values outside of the trees -/

/-- `n` pages from this one on, each of which begins with the number of the next. -/
def chain (s : Mem) : (n page : Nat) → List Nat
  | 0, _ => []
  | n + 1, page => page :: chain s n ((s.page page).word 0)

namespace Cell

/-- The page below, if the cell is in a page above the leaves. If the value of an entry is outside of the tree, this is its first page. -/
def child (c : Cell) : Nat := (View.of c.value).word 0
/-- The last page of a value outside of the tree. -/
def last (c : Cell) : Nat := (View.of c.value).word 8
/-- The size of a value outside of the tree. -/
def outsideSize (c : Cell) : Nat := (View.of c.value).word 16

/-- The pages with the value of an entry, if it is outside of the tree. -/
def pages (S : Nat) (s : Mem) (c : Cell) : List Nat := if c.isOutside then chain s (piecesOf (Model S) c.outsideSize) c.child else []

/-- The value of an entry. -/
def content (S : Nat) (s : Mem) (c : Cell) : Bytes :=
  if c.isOutside then ((c.pages S s).flatMap fun q => (s.page q).extract 8 (S - 8)).take c.outsideSize else c.value

/-- What a loop reads of a value: all of it, or the first bytes if it has a limit. -/
def _root_.IC.StableTree.firstOf (limit : Option Nat) (value : Bytes) : Bytes := match limit with
  | none => value
  | some limit => value.take limit

/-- If the value is outside of the tree, the cell knows its last page. -/
def OutsideOk (S : Nat) (s : Mem) (c : Cell) : Prop := c.isOutside = true → 0 < c.outsideSize ∧ (c.pages S s).getLast? = some c.last

end Cell

/-! ## Trees -/

/-- The entries of a tree whose first page has this level: their keys and values. -/
def entriesOf (S : Nat) (s : Mem) : (level page : Nat) → List (Bytes × Bytes)
  | 0, page => (cellsOf (s.page page)).map fun c => (c.key, c.content S s)
  | level + 1, page => (cellsOf (s.page page)).flatMap fun c => entriesOf S s level c.child

/-- The pages of a tree. -/
def pagesOf (S : Nat) (s : Mem) : (level page : Nat) → List Nat
  | 0, page => page :: (cellsOf (s.page page)).flatMap (Cell.pages S s)
  | level + 1, page => page :: (cellsOf (s.page page)).flatMap fun c => pagesOf S s level c.child

/-- The leaves of a tree, and the keys in each of them. A loop stays at its place as long as this stays the same. -/
def leavesOf (s : Mem) : (level page : Nat) → List (Nat × List Bytes)
  | 0, page => [(page, (cellsOf (s.page page)).map Cell.key)]
  | level + 1, page => (cellsOf (s.page page)).flatMap fun c => leavesOf s level c.child

/-- The key is below this one, if there is one. -/
def Under (hi : Option Bytes) (key : Bytes) : Prop := ∀ k, hi = some k → key < k

/-- The bytes that cells take in a page, with their slots. -/
def taken (cs : List Cell) : Nat := sizes cs + 2 * cs.length

/-- An entry that a leaf can have. -/
structure EntryOk (S : Nat) (s : Mem) (c : Cell) : Prop where
  key : c.key.length ≤ S / 8
  small : 2 * (c.size + 2) ≤ S - 16
  outside : c.OutsideOk S s
  /-- Only values that would be too large for a leaf are outside of the tree. -/
  large : c.isOutside = true → S - 16 < 2 * (6 + c.key.length + c.outsideSize)

/-- A leaf for the keys from `lo` on and below `hi`. -/
structure LeafOk (S : Nat) (s : Mem) (page : Nat) (lo : Bytes) (hi : Option Bytes) : Prop where
  node : NodeOk S (s.page page)
  level : levelOf (s.page page) = 0
  sorted : (cellsOf (s.page page)).Pairwise fun a b => a.key < b.key
  lo : ∀ c ∈ cellsOf (s.page page), lo ≤ c.key
  hi : ∀ c ∈ cellsOf (s.page page), Under hi c.key
  entry : ∀ c ∈ cellsOf (s.page page), EntryOk S s c

/-- A page above the leaves, without what is below it. -/
structure InnerOk (S : Nat) (v : View) (level : Nat) : Prop where
  node : NodeOk S v
  level : levelOf v = level
  nonempty : cellsOf v ≠ []
  key : ∀ c ∈ cellsOf v, c.key.length ≤ S / 8
  value : ∀ c ∈ cellsOf v, c.value.length = 8 ∧ c.isOutside = false

/-- Which keys are below each cell of a page above the leaves: from which one on, and before which one. The key of the first cell does not
matter: the keys below it begin where those of the page do. -/
def spans (lo : Bytes) (hi : Option Bytes) : List Cell → List (Bytes × Cell × Option Bytes)
  | [] => []
  | [c] => [(lo, c, hi)]
  | c :: d :: cs => (lo, c, some d.key) :: spans d.key hi (d :: cs)

/-- A tree for the keys from `lo` on and below `hi`, whose first page has this level. -/
def TreeOk (S : Nat) (s : Mem) : (level page : Nat) → (lo : Bytes) → (hi : Option Bytes) → Prop
  | 0, page, lo, hi => LeafOk S s page lo hi
  | level + 1, page, lo, hi => InnerOk S (s.page page) (level + 1) ∧
      ∀ x ∈ spans lo hi (cellsOf (s.page page)), Under x.2.2 x.1 ∧ TreeOk S s level x.2.1.child x.1 x.2.2

/-- What is below some cells that are side by side. -/
def KidsOk (S : Nat) (s : Mem) (level : Nat) (lo : Bytes) (hi : Option Bytes) (cs : List Cell) : Prop :=
  ∀ x ∈ spans lo hi cs, Under x.2.2 x.1 ∧ TreeOk S s level x.2.1.child x.1 x.2.2

/-- The cell below which a key is, or would be: the last one whose key is not above it, or the first. -/
def cellFor (key : Bytes) : List Cell → Cell
  | [] => ⟨[], [], false⟩
  | [c] => c
  | c :: d :: cs => if key < d.key then c else cellFor key (d :: cs)

/-- The leaf in which a key is, or would be. -/
def leafOf (s : Mem) (key : Bytes) : (level page : Nat) → Nat
  | 0, page => page
  | level + 1, page => leafOf s key level (cellFor key (cellsOf (s.page page))).child

/-! ## The store -/

/-- Page `page` and the ones that follow it, by the number at the offset `o`, are these. The last one has 0 there. -/
def Linked (s : Mem) (o : Nat) : (page : Nat) → (pages : List Nat) → Prop
  | page, [] => page = 0
  | page, q :: qs => page = q ∧ q ≠ 0 ∧ Linked s o ((s.page q).word o) qs

/-- All slots and cells of a page are in it, and no cell is in its first 16 bytes. This is all that is known of the pages of a dropped tree. -/
structure Inside (S : Nat) (v : View) : Prop where
  slots : 16 + 2 * countOf v ≤ S
  behind : ∀ i, i < countOf v → 16 ≤ slotOf v i
  cells : ∀ i, i < countOf v → slotOf v i + (cellAt v (slotOf v i)).size ≤ S

/-- A tree that is taken apart: cells at the ends of its pages may be gone. -/
def DroppedOk (S : Nat) (s : Mem) : (level page : Nat) → Prop
  | 0, page => Inside S (s.page page) ∧ levelOf (s.page page) = 0 ∧ ∀ c ∈ cellsOf (s.page page), c.OutsideOk S s
  | level + 1, page => Inside S (s.page page) ∧ levelOf (s.page page) = level + 1 ∧
      ∀ c ∈ cellsOf (s.page page), c.value.length = 8 ∧ c.isOutside = false ∧ DroppedOk S s level c.child

/-- The pages of a tree, by its first one. -/
abbrev treePages (S : Nat) (s : Mem) (root : Nat) : List Nat := pagesOf S s (levelOf (s.page root)) root

/-- The accounts of the store are right if the pages in `used` are those in use: each page is one of these, or free, or part of a dropped tree, or
has never been used, or it is page 0. None is two of these things. -/
structure Accounts (S : Nat) (s : Mem) (used : List Nat) : Prop where
  size_le : s.size ≤ 2 ^ 32
  mark : (s.page 0).word 0 = storeMark (Model S)
  next_le : (s.page 0).word 8 ≤ s.size
  lists : ∃ free dropped : List Nat,
    Linked s 0 ((s.page 0).word 16) free ∧ free.length = (s.page 0).word 24 ∧
    Linked s 8 ((s.page 0).word 32) dropped ∧ (∀ q ∈ dropped, DroppedOk S s (levelOf (s.page q)) q) ∧
    (0 :: (free ++ dropped.flatMap (treePages S s) ++ used)).Perm (List.range ((s.page 0).word 8))

/-- How many pages can be taken without more memory. -/
def freePages (s : Mem) : Nat := (s.page 0).word 24 + (s.size - (s.page 0).word 8)

/-- What an operation leaves alone: these pages, the limit of the memory, and the places of loops. The memory may have grown. -/
structure Keeps (s s' : Mem) (rest : List Nat) : Prop where
  page : ∀ q ∈ rest, s'.page q = s.page q
  limit : s'.limit = s.limit
  size : s.size ≤ s'.size
  moves : s'.moves = s.moves

/-- The entries of the tree with this first page. -/
def entries (S : Nat) (s : Mem) (root : Nat) : List (Bytes × Bytes) := entriesOf S s (levelOf (s.page root)) root

/-- A whole tree. -/
structure RootOk (S : Nat) (s : Mem) (root : Nat) : Prop where
  tree : TreeOk S s (levelOf (s.page root)) root [] none
  level : levelOf (s.page root) ≤ maxLevel
  size : (s.page root).word 8 = (entries S s root).length

/-- A store with trees that have these first pages. -/
structure StoreOk (S : Nat) (s : Mem) (roots : List Nat) : Prop where
  accounts : Accounts S s (roots.flatMap (treePages S s))
  root : ∀ root ∈ roots, RootOk S s root
  /-- There is always a page for `clear`. -/
  room : 1 ≤ freePages s

/-! ## Sorted maps, as lists -/

/-- The value of a key. -/
def look (key : Bytes) (es : List (Bytes × Bytes)) : Option Bytes := (es.find? fun e => e.1 = key).map (·.2)

/-- The entries with another value for this key, or one more. -/
def put (key value : Bytes) (es : List (Bytes × Bytes)) : List (Bytes × Bytes) :=
  (es.filter fun e => e.1 < key) ++ (key, value) :: es.filter fun e => key < e.1

/-- The entries without the one with this key. -/
def without (key : Bytes) (es : List (Bytes × Bytes)) : List (Bytes × Bytes) := es.filter fun e => e.1 ≠ key

/-- Their keys are in order, and none comes twice. -/
def Sorted (es : List (Bytes × Bytes)) : Prop := es.Pairwise fun a b => a.1 < b.1

end IC.StableTree

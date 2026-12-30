import IC
import Shared.Store
open IC IC.Stable

/-! What is in stable memory stays there for years, so all later versions of this library have to understand it. This canister has keys and values
of all kinds, which several versions of a program have written. A file in `tests/formats` has the stable memory of such a canister, and must never change:
with every version of the library, and of Lean, this program has to find in it what `check` expects, and nothing to correct.
`tests/Tests/PocketIC/StableFormat.lean` tests that.

What Lean does not notice here: the texts of the conditions, and the names of types and fields, are in stable memory as well. -/

/-! ## Keys -/

inductive Suit where
  | clubs | diamonds | hearts | spades
  deriving CandidType, StableKey, DecidableEq

structure Place where
  city : String
  number : Nat
  deriving CandidType, StableKey

structure Span where
  first : Nat
  last : Nat
  ordered : first ≤ last
  deriving CandidType, StableKey

/-- The names of such types have their parameters in them. -/
structure CardId (suit : Suit) where
  number : Nat
  deriving StableKey

def highest : Nat := 500
structure Ranked (α : Type) (most : Nat) where
  value : α
  rank : Nat
  known : rank ≤ most ∧ rank < highest
  deriving StableKey

/-- The names of other types can be in its name, also those of the library. -/
structure About (α : Type) where
  number : Nat
  deriving StableKey

/-- With the names of another type. -/
inductive Color where
  | black
  | red (bright : Bool)
inductive OldColor where
  | dark
  | light (very : Bool)
  deriving StableKey
instance : StableKey Color := .via
  (fun | .black => OldColor.dark | .red bright => .light bright)
  (fun | .dark => some .black | .light very => some (.red very))

inductive Key where
  | unit
  | bool (value : Bool)
  | nat (value : Nat)
  | int (value : Int)
  | nats (a : UInt8) (b : UInt16) (c : UInt32) (d : UInt64)
  | ints (a : Int8) (b : Int16) (c : Int32) (d : Int64)
  | small (value : Fin 1000)
  | char (value : Char)
  | text (value : String)
  | blob (value : ByteArray)
  | four (value : { bytes : ByteArray // bytes.size = 4 })
  | principal (value : Principal)
  | option (value : Option (Option String))
  | pair (value : (String × Nat) × ByteArray)
  | down (value : Down String)
  | downs (value : Down (Option Int))
  | suit (value : Suit)
  | place (value : Place)
  | span (value : Span)
  | hash (value : Digest)
  | id (value : CardId .hearts)
  | ranked (value : Ranked (Option Suit × CardId .clubs) 100)
  | color (value : Color)
  | about (value : About (Option (Fin 5) × Down Principal × (UInt8 × Int16) × Int × Bool × Char × String × ByteArray × Digest × Unit × Suit))
  | nothing (first : Unit) (between : String) (last : Unit)
  | private hidden (value : Nat)
  | «ключ» («число» : Nat)
  | «with a space».here (value : Nat)
  deriving StableKey

def principals : List Principal :=
  [principal! "aaaaa-aa", principal! "2vxsx-fae", principal! "ryjl3-tyaaa-aaaaa-aaaba-cai", principal! "fo76k-ecero-uccwk-zx7jh-w5c7w-4uo7t-y5j4z-m7fiq-z6sgk-vobym-cae"]

/-- In no order. -/
def keys : List Key :=
  [.unit, .bool true, .bool false] ++
  [0, 1, 254, 255, 256, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 200, 10 ^ 700].map .nat ++
  [0, 1, -1, 255, -255, -256, 2 ^ 63, -(2 ^ 63), 2 ^ 64, -(2 ^ 64), 10 ^ 700, -(10 ^ 700)].map .int ++
  [.nats 0 0 0 0, .nats 1 2 3 4, .nats 255 65535 0xffffffff 0xffffffffffffffff, .ints 0 0 0 0, .ints (-1) (-2) (-3) (-4),
    .ints (-128) (-32768) (-0x80000000) (-0x8000000000000000), .ints 127 32767 0x7fffffff 0x7fffffffffffffff] ++
  [.small 0, .small 999, .char 'a', .char '\x00', .char '\uffff', .char '𝔸'] ++
  ["", "a", "ab", "b", "\x00", "\x00\x01", "é", "𝔸 and more", .ofList (.replicate 4000 'x')].map .text ++
  [.empty, ⟨#[0]⟩, ⟨#[1]⟩, ⟨#[0, 0]⟩, ⟨#[1, 0]⟩, ⟨#[255]⟩, ⟨#[255, 255, 0]⟩].map .blob ++
  [.four ⟨⟨#[0, 1, 2, 255]⟩, rfl⟩, .four ⟨⟨#[0, 0, 0, 0]⟩, rfl⟩] ++
  principals.map .principal ++
  [.option none, .option (some none), .option (some (some "")), .option (some (some "a"))] ++
  [.pair (("", 0), .empty), .pair (("a", 300), ⟨#[1]⟩), .pair (("a\x00", 1), ⟨#[0, 1]⟩)] ++
  [.down ⟨""⟩, .down ⟨"a"⟩, .down ⟨"ab"⟩, .downs ⟨none⟩, .downs ⟨some (-5)⟩, .downs ⟨some 7⟩] ++
  [.suit .clubs, .suit .spades, .place ⟨"Zürich", 8001⟩, .place ⟨"", 0⟩, .span ⟨3, 5, by decide⟩, .span ⟨0, 0, by decide⟩,
    .hash ⟨0, 1, 0xff, 0x100, 0x01020304, 0xffffffff, 0x80000000, 7⟩, .hash (.of .empty)] ++
  [.id ⟨0⟩, .id ⟨1000⟩, .ranked ⟨(none, ⟨5⟩), 0, by decide⟩, .ranked ⟨(some .hearts, ⟨256⟩), 100, by decide⟩, .color .black, .color (.red false),
    .color (.red true), .about ⟨7⟩, .nothing () "" (), .nothing () "a\x00" (), .hidden 5, .«ключ» 6, Key.«with a space».here 7]

/-- Each key once in front of another one, and once behind one: some are written in another way if nothing follows. -/
def pairs : Array (Key × Key) := (keys.zip (keys.drop 1 ++ keys.take 1)).toArray

/-! ## Values -/

/-- As long as `size` characters. -/
structure Text (size : Nat) where
  text : String
  short : text.length ≤ size
  deriving CandidType

def most : Nat := 100

/-- Conditions of several kinds, whose texts are in stable memory. -/
structure Conditions (α : Type) (least : Nat) where
  first : Nat
  last : Nat
  values : List α
  suit : Suit
  ordered : least ≤ first ∧ first < last
  small : last < most ∨ values = []
  each : ∀ n ∈ [first, last], n % 2 = 0 → n ≠ 6
  same : (match suit with | .clubs => first + 1 | _ => first) ≤ last
  deriving CandidType

inductive Tree where
  | leaf
  | node (left : Tree) (value : Int) (right : Tree)
  deriving CandidType

inductive Shape where
  | circle (radius : Nat)
  | box (width height : Nat)
  | point
  | many (_ : Array Shape)
  | named : String → Nat → Shape
  deriving CandidType

structure Base where
  id : Nat := 7
  note : String := ""
  deriving CandidType

/-- With another default value for a field of its parent. -/
structure Everything extends Base where
  id := 8
  unit : Unit
  bool : Bool
  int : Int
  nats : UInt8 × UInt16 × UInt32 × UInt64
  ints : Int8 × Int16 × Int32 × Int64
  floats : Float32 × Float
  blob : ByteArray
  principal : Principal
  optional : Option (Option Nat)
  array : Array String
  list : List (Nat × Bool)
  except : Except String Nat
  map : Std.TreeMap Nat String
  hashed : Std.HashMap Nat String
  set : Std.TreeSet String
  gone : Reserved
  digest : Digest
  tree : Tree
  shapes : Array Shape
  text : Text 20
  conditions : Conditions Nat 1
  deriving CandidType

def everything : Array Everything := #[
  { unit := (), bool := false, int := 0, nats := (0, 0, 0, 0), ints := (0, 0, 0, 0), floats := (0, 0), blob := .empty, principal := principals[0],
    optional := none, array := #[], list := [], except := .ok 0, map := {}, hashed := {}, set := {}, gone := .mk, digest := .of .empty, tree := .leaf,
    shapes := #[], text := ⟨"", by decide⟩,
    conditions := { first := 1, last := 2, values := [], suit := .clubs, ordered := by decide, small := by decide, each := by decide, same := by decide } },
  { id := 300, note := "all of them", unit := (), bool := true, int := -(10 ^ 30), nats := (255, 65535, 0xffffffff, 0xffffffffffffffff),
    ints := (-128, -32768, -0x80000000, -0x8000000000000000), floats := (-1.5, 1e300), blob := .mk (.replicate 300 255), principal := principals[2],
    optional := some none, array := #["a", "é", ""], list := [(1, true), (10 ^ 20, false)], except := .error "nothing",
    map := .ofList [(1, "one"), (2, "two")], hashed := .ofList [(3, "three")], set := .ofList ["b", "a"], gone := .mk, digest := .of "abc".toUTF8,
    tree := .node (.node .leaf (-1) .leaf) 0 .leaf, shapes := #[.circle 1, .box 2 3, .point, .many #[.named "x" 4, .many #[]]],
    text := ⟨"12345678901234567890", by decide⟩,
    conditions := { first := 3, last := 9, values := [1, 2], suit := .spades, ordered := by decide, small := by decide, each := by decide, same := by decide } }]

-- What else the text of a condition can have in it: the values of constants and parameters, or what a type is to Candid.
def trump : Suit := .spades
def lowest : Int := -5
def separator : Char := ';'
def words : List String := ["a", "b\n", "\"c\""]
structure Bounds where
  low : Nat
  high : Nat
  deriving CandidType
def bounds : Bounds := { low := 1, high := 1000 }
def Bounds.has (b : Bounds) (n : Nat) : Bool := b.low ≤ n && n < b.high
private def isKnown (id : Nat) : Bool := id < 1000
private def Suit.isRed (suit : Suit) : Bool := suit matches .hearts | .diamonds
/-- An instance that the program names. -/
class Limits where
  most : Nat
@[instance_reducible] def limits : Limits := ⟨50⟩
abbrev Code := Text most
inductive Grade where
  | good | «very good» | «чудова»
  deriving CandidType, DecidableEq
def best : Grade := .«very good»
structure «Ціна» where
  amount : Nat
  deriving CandidType
structure Costs (α : Type) where
  amounts : Array α
  few : amounts.size < 10
  deriving CandidType
def «є_відомим» (id : Nat) : Bool := id < 2000

/-- A value of each kind. -/
structure Sample where
  most : Nat
  int : Int
  nats : UInt8 × UInt16 × UInt32 × UInt64
  ints : Int8 × Int16 × Int32 × Int64
  floats : Float32 × Float
  unit : Unit
  gone : Reserved
  bools : Bool × Bool
  text : String
  blob : ByteArray
  principal : Principal
  options : List (Option (Option Nat))
  shapes : Array Shape
  /-- These have no order of their own. -/
  set : Std.HashSet Nat
  map : Std.HashMap String Nat
  method : MethodRef .query (Nat → String)
  service : ServiceRef (.service [])
  deriving CandidType
def sample : Sample where
  most := 900
  int := -(10 ^ 20)
  nats := (255, 65535, 0xffffffff, 0xffffffffffffffff)
  ints := (-128, -32768, -0x80000000, -0x8000000000000000)
  floats := (-1.5, 0.1)
  unit := ()
  gone := .mk
  bools := (true, false)
  text := "\"ä\"\n\t\\"
  blob := ⟨#[0, 255]⟩
  principal := principals[2]
  options := [none, some none, some (some 1)]
  shapes := #[.point, .circle 1, .box 2 3, .named "x" 4, .many #[.point]]
  set := .ofList [30, 4, 100]
  map := .ofList [("b", 1), ("a", 2)]
  method := ⟨principals[2], "get"⟩
  service := ⟨principals[1]⟩
def Sample.allows (s : Sample) (id : Nat) : Bool := id < s.most

/-- Here the program says the condition, on something that can be missing. -/
structure Limit where
  value : Option Nat
instance : CandidType Limit := .via (condition := "no limit, or at least 10") (·.value) fun value =>
  if value.all (10 ≤ ·) then .ok ⟨value⟩ else .error "a limit has to be at least 10"

mutual
/-- This contains another type, which contains it. To Candid the name of the number is 7. -/
inductive Expr where
  | number (_7_ : Nat) (even : _7_ % 2 = 0)
  | sum (terms : Array Term)
structure Term where
  factor : Int
  of : Option Expr
end
deriving instance CandidType for Expr, Term

/-- And functions without a name, texts, characters, `if` with a proof, `let`, patterns, a private function, and a field of the parent. -/
structure Checked (α : Type) (start : String) (suits : List Suit) extends Base where
  numbers : List Nat
  text : String
  suit : Suit
  others : Array α
  known : isKnown id
  sampled : sample.allows id
  all : numbers.all (· < 100) ∧ ∃ n ∈ numbers, n = 3
  literals : text ≠ "\x00 \\ \"ä" ∧ text.toList.contains 'x' = false ∧ start.length ≤ text.length
  first : (if h : 0 < numbers.length then numbers[0] else 5) < 10
  constants : suit ≠ trump ∧ suit ∈ suits ∧ words.contains text ∧ bounds.has id ∧ lowest < id ∧ text.front ≠ separator
  parts : others = #[] ∨ let size := others.size; size < 10
  pairs : (numbers.zip numbers).all fun (a, b) => a ≤ b
  letters : «є_відомим» id
  grade : Grade
  codes : List Code
  notBest : grade ≠ best ∧ grade ≠ .«чудова»
  red : suit.isRed → codes.length ≤ limits.most
  /-- Lean matches the proofs before it as well, and an `assert!` knows its place in the file. -/
  matched : (match suit, others.toList with
    | .hearts, _ :: _ :: _ => id
    | .spades, _ => unreachable!
    | _, _ => 3) < (assert! id < 1000; 100)
  deriving CandidType

/-- With the types of the library that `Everything` does not have. -/
structure More where
  checked : Checked (Text 20 × Option (Except Suit Nat)) "a" [.clubs, .hearts]
  limits : Array Limit
  expr : Expr
  set : Std.HashSet Nat
  certified : CertifiedMap String Nat
  down : Down Nat
  method : MethodRef .query (Nat → String)
  service : ServiceRef (.service [("get", Signature.type .query (Nat → String))])
  labels : Std.HashMap String Nat
  few : labels.size ≤ 3
  costs : Costs «Ціна»
  deriving CandidType

def more : More where
  checked := {
    numbers := [2, 3], text := "a", suit := .hearts, others := #[(⟨"b", by decide⟩, none), (⟨"", by decide⟩, some (.error .spades))]
    known := by decide, sampled := by decide, all := by decide, literals := by decide, first := by decide, constants := by decide, parts := by decide, pairs := by decide,
    letters := by decide, grade := .good, codes := [⟨"x", by decide⟩], notBest := by decide, red := by decide, matched := by decide }
  limits := #[⟨none⟩, ⟨some 10⟩]
  expr := .sum #[⟨-1, some (.number 4 rfl)⟩, ⟨2, none⟩]
  set := .ofList [5]
  certified := .insert (.insert ∅ "a" 1) "b" 2
  down := ⟨7⟩
  method := ⟨principals[2], "get"⟩
  service := ⟨principals[1]⟩
  labels := ∅
  few := by simp
  costs := { amounts := #[⟨5⟩], few := by decide }

/-! ## Types that change -/

namespace First
inductive Status where
  | active
  | blocked (reason : String)
  deriving CandidType
structure Account where
  owner : Principal
  balance : Nat
  status : Status
  history : Array (Nat × Status)
  code : Nat
  deriving CandidType
end First

namespace Second
inductive Status where
  | active
  | blocked (reason : String)
  | frozen (since : Nat)
  deriving CandidType
structure Account where
  owner : Principal
  balance : Int
  status : Status
  history : Array (Nat × Status)
  code : Reserved
  email : Option String
  level : Nat := 3
  deriving CandidType
end Second

inductive Status where
  | active
  | blocked (reason : String)
  | frozen (since : Nat)
  | closed
  deriving CandidType
structure Account where
  owner : Principal
  balance : Int
  status : Option Status
  history : Array (Int × Status)
  email : Option String
  level : Nat := 5
  tags : Array String := #["new"]
  deriving CandidType

structure Price where
  amount : Nat
  currency : String
  deriving CandidType
structure Amount where
  amount : Nat
  currency : String
  note : Option String
  deriving CandidType

/-- A type for each of many versions, so that the numbers of the last ones take two bytes. They have different default values. -/
structure Numbered (version : Nat) where
  count : Nat
  note : Option String
  writtenBy : Nat := version
  deriving CandidType
structure Counted where
  count : Nat
  note : Option String
  writtenBy : Nat
  unit : String := "pieces"
  deriving CandidType

/-! ## Versions -/

/-- All kinds of keys. -/
stable state sorted : StableSet (Key × Key)
/-- All kinds of values. -/
stable state values : StableMap Nat Everything
/-- What three versions have written. -/
stable state accounts : StableMap Nat Account
/-- What two versions have written, and a clause converts the first. -/
stable state prices : StableMap String Price
  from (old : Nat) => { amount := old, currency := "ICP" }
/-- Here all values have been written again, so there is no clause any more. -/
stable state amounts : StableMap Nat Amount
/-- What many versions have written. -/
stable state counts : StableMap Nat Counted
stable state others : StableMap Nat More
/-- Many pages, and values that have pages of their own. -/
stable state texts : StableMap (Down Nat) String
stable state queue : StableArray String

stable state «назви» : StableSet String

/-- What an upgrade saves. -/
state saved : Array Everything := #[]
namespace Other
state number : Nat := 0
end Other
initialize accounts₁ : StableMap Nat First.Account ← Stable.Container.new
initialize accounts₂ : StableMap Nat Second.Account ← Stable.Container.new
initialize prices₁ : StableMap String Nat ← Stable.Container.new
initialize amounts₁ : StableMap Nat Nat ← Stable.Container.new
initialize amounts₂ : StableMap Nat Price ← Stable.Container.new

initialize old : StableSet Nat ← Stable.Container.new
initialize large : StableMap Nat String ← Stable.Container.new

/-- What `stable state name : T` declares. -/
def declared [Stable.Container T α] (name : String) (x : T) (former : List (IC.Candid.Former α) := []) : Structure where
  name
  attach old := some <$> Stable.Container.attach x name former old

def now : List Structure := [sorted.structure, values.structure, accounts.structure, prices.structure, amounts.structure, counts.structure,
  others.structure, texts.structure, queue.structure, «назви».structure].map (· ())

def size (i : Nat) : Nat := if i % 50 = 0 then 200000 else i * 37 % 3000
def textOf (i : Nat) : String := .ofList (.replicate (size i) (.ofNat (97 + i % 26)))

/-- Begins again, and lets all versions write. -/
def write : Init Unit := do
  start (now.map (drop ·.name))
  -- 130 versions with only one structure.
  for i in [0:130] do
    let countsᵢ : StableMap Nat (Numbered i) ← Stable.Container.new
    let version := [declared "counts" countsᵢ]
    start version
    countsᵢ.insert i { count := i * i, note := if i % 2 = 0 then none else "odd" }
    finish version
  -- The first version with all others.
  let first := [counts.structure (), declared "accounts" accounts₁, declared "prices" prices₁, declared "amounts" amounts₁,
    declared "old" old, declared "queue" queue, declared "texts" texts]
  start first
  accounts₁.insert 1 { owner := principals[1], balance := 5, status := .active, history := #[], code := 1 }
  accounts₁.insert 2 { owner := principals[2], balance := 10 ^ 20, status := .blocked "late", history := #[(1, .active), (2, .blocked "")], code := 2 }
  accounts₁.insert 3 { owner := principals[0], balance := 7, status := .active, history := #[], code := 3 }
  prices₁.insert "tea" 3
  prices₁.insert "" 0
  amounts₁.insert 1 3
  amounts₁.insert 2 4
  for i in [0:100] do old.insert (i * i)
  for i in [0:500] do texts.insert ⟨i⟩ (textOf (i + 1))
  for i in [0:300] do queue.push (toString i)
  finish first
  -- The second one, without `old`.
  let second := [counts.structure (), declared "accounts" accounts₂, prices.structure (),
    declared "amounts" amounts₂ [{ Old := Nat, convert := fun old => { amount := old, currency := "ICP" } }],
    drop "old", declared "queue" queue, declared "texts" texts, declared "large" large]
  start second
  for i in [0:1000] do large.insert i (textOf i)
  accounts₂.insert 3 { owner := principals[3], balance := -5, status := .frozen 8, history := #[(3, .frozen 1)], code := .mk, email := some "a@b" }
  accounts₂.insert 4 { owner := principals[3], balance := 0, status := .active, history := #[], code := .mk, email := none, level := 9 }
  prices.insert "coffee" { amount := 4, currency := "CHF" }
  for (key, amount) in amounts₂ do amounts₂.insert key amount
  -- Others are written again, and some go.
  for i in [0:500] do if i % 3 = 0 then texts.insert ⟨i⟩ (textOf i) else if i % 7 = 0 then texts.erase ⟨i⟩
  for _ in [0:100] do queue.pop
  finish second
  -- And this one.
  start (now ++ [drop "large"])
  accounts.insert 5 { owner := principals[0], balance := 1, status := some .closed, history := #[(-1, .closed)], email := none, tags := #[] }
  for pair in pairs do sorted.insert pair
  for value in everything, i in [0:2] do values.insert i value
  counts.insert 130 { count := 0, note := none, writtenBy := 130, unit := "boxes" }
  others.insert 0 more
  «назви».insert "назва"
  -- There are free pages, and most of a tree that has been dropped is still there.
  for i in [0:3] do queue.push (textOf (50 * i))
  for _ in [0:3] do queue.pop
  finish now
  saved.set everything
  Other.number.set (10 ^ 30)
/-- And the hook at the end of the last version. -/
@[update] def save : Update Unit := do
  let .ok () ← (SavedState.save [saved.persistent, Other.number.persistent]).toBaseIO | fail "the `state` cannot be saved"

/-! ## What there is now -/

def sameKeys [StableKey κ] (a b : Array κ) : Bool := a.map StableKey.toBytes == b.map StableKey.toBytes
def sameValues [CandidType α] (a b : Array α) : Bool := a.map (CandidType.encode · .empty) == b.map (CandidType.encode · .empty)

/-- Does the directory say that some of the values of a structure had to have a clause? Then a program without one cannot start. -/
def hadClause (name : String) (α : Type) [CandidType α] : Read Bool := do
  let some bytes ← treeGet? StableTree.directory name.toUTF8 | fail s!"there is no `{name}`"
  let .ok { generations, .. } := decodeCandid Entry bytes | fail "the directory cannot be read"
  match IC.Candid.Stored.open (α := α) generations (used := some (.replicate generations.size true)) with
  | .ok _ => return false
  | .error why => return why.contains "an earlier version had a clause"

/-- Is everything there that the versions have left? The answer has the names of the structures where something is missing or different. -/
@[query] def check : Query (Array String) := do
  let mut wrong ← Shared.storeErrors
  let bytes (pair : Key × Key) := StableKey.toBytes pair
  let inOrder := pairs.qsort fun a b => compare (bytes a) (bytes b) == .lt
  unless sameKeys (← sorted.toArray) inOrder && (← pairs.allM fun pair => sorted.contains pair) do wrong := wrong.push "sorted"
  unless sameValues ((← values.toArray).map (·.2)) everything do wrong := wrong.push "values"
  let expected : Array (Nat × Account) := #[
    (1, { owner := principals[1], balance := 5, status := some .active, history := #[], email := none, level := 3 }),
    (2, { owner := principals[2], balance := 10 ^ 20, status := some (.blocked "late"), history := #[(1, .active), (2, .blocked "")], email := none, level := 3 }),
    (3, { owner := principals[3], balance := -5, status := some (.frozen 8), history := #[(3, .frozen 1)], email := some "a@b", level := 3 }),
    (4, { owner := principals[3], balance := 0, status := some .active, history := #[], email := none, level := 9 }),
    (5, { owner := principals[0], balance := 1, status := some .closed, history := #[(-1, .closed)], email := none, tags := #[] })]
  unless sameValues (← accounts.toArray) expected do wrong := wrong.push "accounts"
  unless sameValues (← prices.toArray) #[("", ⟨0, "ICP"⟩), ("coffee", ⟨4, "CHF"⟩), ("tea", ⟨3, "ICP"⟩)] do wrong := wrong.push "prices"
  unless sameValues (← amounts.toArray) #[(1, ⟨3, "ICP", none⟩), (2, ⟨4, "ICP", none⟩)] do wrong := wrong.push "amounts"
  let written := (Array.range 130).map fun i => (i, { count := i * i, note := if i % 2 = 0 then none else "odd", writtenBy := i })
  unless sameValues (← counts.toArray) (written.push (130, ⟨0, none, 130, "boxes"⟩)) do wrong := wrong.push "counts"
  unless sameValues (← others.toArray) #[(0, more)] do wrong := wrong.push "others"
  let left := (Array.range 500).reverse.filterMap fun i =>
    if i % 3 = 0 then some (i, textOf i) else if i % 7 = 0 then none else some (i, textOf (i + 1))
  unless sameValues ((← texts.toArray).map fun (k, text) => (k.value, text)) left do wrong := wrong.push "texts"
  unless (← queue.toArray) == (Array.range 200).map toString do wrong := wrong.push "queue"
  unless (← «назви».toArray) == #["назва"] do wrong := wrong.push "назви"
  unless ← hadClause "prices" Price do wrong := wrong.push "the clause of prices"
  if ← hadClause "accounts" Account then wrong := wrong.push "a clause of accounts"
  unless sameValues (← saved.get) everything && (← Other.number.get) == 10 ^ 30 do wrong := wrong.push "state"
  return wrong
/-- A number in the header of the store. -/
def header (offset : Nat) : BaseIO Nat := do StableTree.Memory.word (← StableTree.Memory.locate 0) offset
/-- The number of the free pages, and the first page of the tree that has been dropped last. -/
@[query] def free : Query (Args (Nat × Nat)) := do return args(← header 24, ← header 32)

/-- Writes into each structure. Then the same is there as before. -/
@[update] def change : Update Unit := do
  sorted.insert (.unit, .unit)
  sorted.erase (.unit, .unit)
  for (key, account) in accounts do accounts.insert key account
  for (key, price) in prices do prices.insert key price
  for (key, amount) in amounts do amounts.insert key amount
  for (key, count) in counts do counts.insert key count
  for (key, value) in others do others.insert key value
  for i in [0:3000] do texts.insert ⟨1000 + i⟩ "some text"
  texts[(⟨3999⟩ : Down Nat)...⟨999⟩].clear
  -- This takes the free pages, then those that nobody has used, and then the ones of the dropped tree.
  let size ← queue.size
  while (← header 32) != 0 do queue.push ("".pushn 'x' (2 ^ 20))
  while (← queue.size) > size do queue.pop

@[canister_init] def install (doesWrite : Bool) : Init Unit := do if doesWrite then write
@[post_upgrade] def again (_ : Bool) : Init Unit := pure ()

export_canister

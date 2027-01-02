/-
What becomes of values in stable memory when their type changes, by examples: which changes are possible, what an old value is then, and
what is said about the others.
-/
import Tests.Stored
import IC.CertifiedMap

namespace Tests.Changes

open IC IC.Candid
open Tests.Stored (after noted openAs)

namespace V1
inductive Status where
  | active
  | suspended (reason : String)
  deriving CandidType, Repr

structure User where
  name : String
  status : Status
  email : Option String
  visits : Nat
  deriving CandidType, Repr
end V1

def ann : V1.User := { name := "ann", status := .suspended "spam", email := some "ann@example.org", visits := 7 }

/-! ## Changes that need no help -/

/-- Do the values stay where they are if `New` takes the place of `Old`? -/
def isPossible (Old New : Type) [CandidType Old] [CandidType New] : Bool :=
  (do openAs New (noted (← openAs Old #[]).1.generations) [] #[true] : Except String _).isOk

namespace V2
/-- One more alternative, in another place. -/
inductive Status where
  | banned (since : UInt64) (by' : Option Principal)
  | active
  | suspended (reason : String)
  deriving CandidType, Repr

structure User where
  /-- New fields: each can be missing. -/
  age : Option Nat
  friends : Array String := #["the canister"]
  level : Nat := 40 + 2
  name : String
  status : Status
  /-- What was a value is an optional one now, and a `Nat` an `Int`. -/
  visits : Option Int
  email : Option String
  deriving CandidType, Repr
end V2

/--
info: Except.ok { age := none,
  friends := #["the canister"],
  level := 42,
  name := "ann",
  status := Tests.Changes.V2.Status.suspended "spam",
  visits := some 7,
  email := some "ann@example.org" }
-/
#guard_msgs in
#eval (after V1.User ann : Except String V2.User)

-- A field that is not needed any more is `Reserved` in one version, and gone in the one after it.
namespace V3
structure User where
  name : String
  status : V1.Status
  email : Reserved
  visits : Nat
  deriving CandidType, Repr
end V3
namespace V4
structure User where
  name : String
  status : V1.Status
  visits : Nat
  deriving CandidType, Repr
/-- Its name is free again, for something else. -/
structure User' where
  name : String
  status : V1.Status
  visits : Nat
  email : Nat := 5
  deriving CandidType, Repr
end V4

/-- Three versions, one after the other. -/
def through (B : Type) {C : Type} [CandidType A] [CandidType B] [CandidType C] (a : A) (former : List (Former C) := []) : Except String C := do
  let (first, _) ← openAs A #[]
  let (second, _) ← openAs B (noted first.generations) [] #[true]
  let (third, _) ← openAs C second.generations former #[true, false]
  (third.stored.read (first.stored.write a)).mapError toString

/-- info: Except.ok { name := "ann", status := Tests.Changes.V1.Status.suspended "spam", visits := 7 } -/
#guard_msgs in
#eval (through V3.User ann : Except String V4.User)
-- But an old value had an address there, and nobody would expect the default value in its place. So as long as there are such values, a clause has to say it.
/-- info: Except.error "a version since then has given up `email` (`Reserved`), and now there is a place for it again. So it is not clear whether that is for the same. They have the type record { status : variant { active; suspended : record { reason : text } }; name : text; email : opt text; visits : nat }. A clause `from (old : T) => …` after the declaration, where T is the type that they had, says how to make a new value of such a one" -/
#guard_msgs in
#eval (through V3.User ann : Except String V4.User')
/-- info: Except.ok { name := "ann", status := Tests.Changes.V1.Status.suspended "spam", visits := 7, email := 15 } -/
#guard_msgs in
#eval through V3.User ann [{ Old := V1.User, convert := fun old =>
  { name := old.name, status := old.status, visits := old.visits, email := (old.email.getD "").length : V4.User' } }]

-- A type that contains itself.
namespace Old
inductive Tree where
  | leaf (n : Nat)
  | node (children : List Tree)
  deriving CandidType, Repr
end Old
inductive Tree where
  | node (children : List Tree) (note : Option String)
  | leaf (n : Int)
  | empty
  deriving CandidType, Repr
/-- info: Except.ok (Tests.Changes.Tree.node
  [Tests.Changes.Tree.leaf 1, Tests.Changes.Tree.node [Tests.Changes.Tree.leaf 2, Tests.Changes.Tree.node [] none] none]
  none) -/
#guard_msgs in
#eval (after Old.Tree (.node [.leaf 1, .node [.leaf 2, .node []]]) : Except String Tree)

-- An array with so many elements that their number takes two bytes.
#guard (after (Array Nat) (.range 300) : Except String (Array Int)).toOption == some ((Array.range 300).map .ofNat)
/-- An inductive type with so many cases that this holds for the numbers of some. The answer has the ids of the cases, in the order of their numbers. -/
def casesOf (count : Nat) : Except String (Schema.Known × Array Candid.FieldId) := do
  let known ← (Schema.of (.variant ((List.range count).map fun i => (.name s!"case{i}", .prim .null)))).read
  let .variant cases := known.table[0]! | throw "it has none"
  return (known, cases.map (·.1))
-- Each case stays the one that it was, though the new ones come between the old ones: Candid sorts them by their ids.
#guard ((do
  let ((old, oldIds), (new, newIds)) := (← casesOf 200, ← casesOf 300)
  let step ← (old.changeTo new).mapError toString
  (List.range 200).allM fun i => do
    let .ok place _ := readNat (← (step.run (pushNat i .empty) 0).mapError (·.message)) 0 | throw "no number"
    return newIds[place]? == oldIds[i]?) : Except String Bool).toOption == some true

-- An array does not become a set or a map: it could have an element twice. A clause says what is to become of that.
/-- info: Except.ok [1, 2, 3] -/
#guard_msgs in
#eval (·.toList) <$> (after (Array Nat) #[3, 1, 2, 1] [{ Old := Array Nat, convert := (Std.TreeSet.ofArray · _) }] : Except String (Std.TreeSet Nat))
/-- info: Except.ok #[1, 2, 3] -/
#guard_msgs in
#eval (after (Std.TreeSet Nat) (.ofArray #[3, 1, 2]) : Except String (Array Nat))
-- One kind of map or set can take the place of another.
#guard isPossible (Std.TreeSet Nat) (Std.HashSet Nat) && isPossible (Std.HashSet Nat) (Std.TreeSet Nat) && !isPossible (Array Nat) (Std.HashSet Nat)
#guard isPossible (Std.TreeMap Nat Nat) (Std.HashMap Nat Nat) && isPossible (Std.HashMap Nat Nat) (Std.TreeMap Nat Nat)
#guard !isPossible (Array (Nat × Nat)) (Std.TreeMap Nat Nat) && !isPossible (List (Nat × Nat)) (Std.HashMap Nat Nat)
#guard isPossible (Std.TreeMap String Nat) (CertifiedMap String Nat) && isPossible (CertifiedMap String Nat) (List (String × Nat))
#guard !isPossible (List (String × Nat)) (CertifiedMap String Nat)
/-- A text for which upper and lower case make no difference. -/
structure Word where
  text : String
instance : CandidType Word := .via (·.text) fun text => .ok ⟨text⟩
instance : Ord Word := ⟨fun a b => compare a.text.toLower b.text.toLower⟩
instance : BEq Word := ⟨fun a b => a.text.toLower == b.text.toLower⟩
instance : Hashable Word := ⟨fun a => hash a.text.toLower⟩
/-- Which kinds of maps and sets can be read if their keys were texts before? -/
def areRead (keys : List String) : List Bool :=
  let entries := keys.map fun key => (key, 1)
  [(after _ (Std.TreeSet.ofList keys) : Except String (Std.TreeSet Word)).isOk,
    (after _ (Std.HashSet.ofList keys) : Except String (Std.HashSet Word)).isOk,
    (after _ (Std.TreeMap.ofList entries) : Except String (Std.TreeMap Word Nat)).isOk,
    (after _ (Std.HashMap.ofList entries) : Except String (Std.HashMap Word Nat)).isOk]
-- Nobody sees in the types that keys which are there have become equal. But to read a map of which entries would be missing is an error.
#guard (areRead ["a", "B", "c"]).all id && !(areRead ["a", "B", "A"]).any id

-- A case that had no arguments can get some if all of them can be missing, and lose them again.
namespace Door
inductive Plain where
  | opened
  | closed
  deriving CandidType, Repr
inductive Explained where
  | closed (reason : Option String) (guard : Unit) (since : Option Nat)
  | opened
  deriving CandidType, Repr
inductive Reasoned where
  | closed (reason : Reserved) (guard : Reserved) (since : Reserved)
  | opened
  deriving CandidType
end Door
/-- info: Except.ok #[Tests.Changes.Door.Explained.closed none () none, Tests.Changes.Door.Explained.opened] -/
#guard_msgs in
#eval (after (Array Door.Plain) #[.closed, .opened] : Except String (Array Door.Explained))
/-- info: Except.ok #[Tests.Changes.Door.Plain.closed, Tests.Changes.Door.Plain.opened] -/
#guard_msgs in
#eval (through (Array Door.Reasoned) #[Door.Explained.closed "wind" () none, .opened] : Except String (Array Door.Plain))
#guard !isPossible Door.Explained Door.Plain
-- The same for structures without fields, or with fields that say nothing.
structure Nothing where
  deriving CandidType, Repr
structure Hint where
  text : String := "none"
  lines : Option Nat
  deriving CandidType, Repr
/-- info: Except.ok #[Except.error { text := "none", lines := none }, Except.ok 2] -/
#guard_msgs in
#eval (after (Array (Except Unit Nat)) #[.error (), .ok 2] : Except String (Array (Except Hint Nat)))
-- But a field that said nothing is like one that was missing.
#guard !isPossible (Unit × Nat) (Hint × Nat) && isPossible (Unit × Nat) (Option Hint × Nat)
#guard isPossible Reserved Hint && isPossible Reserved Unit && isPossible Nothing Unit && isPossible (Unit × Reserved) Unit && isPossible Unit Nothing
#guard !isPossible (Unit × Nat) Unit && !isPossible Nat Unit && !isPossible Nat Hint && !isPossible Unit Nat && !isPossible (Array Nat) Unit

-- Without a part of the keys two of them could be equal. So a map or a set whose keys lose something needs a clause.
structure Place where
  row : Nat
  column : Nat
  deriving CandidType, BEq, Hashable
structure Row where
  row : Nat
  column : Reserved := .mk
  deriving CandidType
instance : BEq Row := ⟨fun a b => a.row == b.row⟩
instance : Hashable Row := ⟨fun a => hash a.row⟩
instance : BEq Reserved := ⟨fun _ _ => true⟩
instance : Hashable Reserved := ⟨fun _ => 0⟩
instance [BEq ε] [BEq α] : BEq (Except ε α) := ⟨fun | .ok a, .ok b => a == b | .error d, .error e => d == e | _, _ => false⟩
instance [Hashable ε] [Hashable α] : Hashable (Except ε α) := ⟨fun | .ok a => hash a | .error e => hash e⟩
#guard !isPossible (Std.HashSet Place) (Std.HashSet Row) && !isPossible (Std.HashMap Place Nat) (Std.HashMap Row Nat)
#guard !isPossible (Std.HashSet (Option Place)) (Std.HashSet (Option Row)) && !isPossible (Std.HashSet Place) (Std.HashSet (Option Row))
#guard !isPossible (Std.HashSet (Nat × Place)) (Std.HashSet (Nat × Row)) && !isPossible (Std.HashSet (Array Place)) (Std.HashSet (Array Row))
#guard !isPossible (Std.HashSet (Except Nat Place)) (Std.HashSet (Except Nat Row))
#guard !isPossible (Nat × Option (Std.HashMap (Nat × Place) Nat)) (Nat × Option (Std.HashMap (Nat × Row) Nat))
#guard (after (Std.HashSet Place) (.ofList [⟨1, 2⟩, ⟨1, 3⟩]) [{ Old := Std.HashSet Place, convert := fun old => .ofList (old.toList.map ({ row := ·.row })) }] :
  Except String (Std.HashSet Row)).toOption.map (·.size) == some 1
-- Nothing is wrong if they stay different, if only the values lose something, or if it is not a map.
structure Place' where
  row : Int
  column : Option Nat
  floor : Nat := 0
  deriving CandidType, BEq, Hashable
#guard isPossible (Std.HashSet Place) (Std.HashSet Place') && isPossible (Std.HashMap Nat Place) (Std.HashMap Nat Row) && isPossible (Array Place) (Array Row)
#guard isPossible (Std.HashMap Nat (Place × Nat)) (Std.HashMap Nat (Row × Nat)) && isPossible (List (Place × Nat)) (List (Row × Nat))
-- Of a `Unit` nothing can get lost, nor of what is `Reserved` already.
structure Mark where
  row : Nat
  column : Unit
  deriving CandidType, BEq, Hashable
structure OnlyRow where
  row : Int
  deriving CandidType, BEq, Hashable
#guard isPossible (Std.HashSet Mark) (Std.HashSet Row) && isPossible (Std.HashSet Row) (Std.HashSet OnlyRow)
#guard isPossible (Std.HashSet (Array Unit)) (Std.HashSet (Array Reserved)) && isPossible (Std.HashSet (Array Reserved)) (Std.HashSet (Array Unit))

/-! ## Changes that would lose something -/

/-- Why `New` cannot take the place of `Old`, in full. -/
def refusal (Old New : Type) [CandidType Old] [CandidType New] (former : List (Former New) := []) : IO String :=
  match (do openAs New (noted (← openAs Old #[]).1.generations) former #[true] : Except String _) with
  | .ok _ => throw (IO.userError "nothing")
  | .error e => return e

/-- What stands in the way of the change, without the advice behind it. -/
def why (Old New : Type) [CandidType Old] [CandidType New] (former : List (Former New) := []) : IO Unit := do
  let e ← refusal Old New former
  IO.println ((e.splitOn ". They have the type ").headD e)

namespace Lost
structure User where
  name : String
  status : V1.Status
  visits : Nat
  deriving CandidType
end Lost
/-- info: `email` of the type opt text is not there any more. If it is not needed, give it the type `Reserved` -/
#guard_msgs in
#eval why V1.User Lost.User

namespace Wrong
inductive Status where
  | suspended (reason : String)
  deriving CandidType
structure User where
  name : String
  status : Status
  /-- Candid would make `null` of all old values. -/
  email : Option Nat
  visits : Nat
  id : Nat
  deriving CandidType
end Wrong
/--
info: `id` is a new field, which the values that are there do not have. It needs an `Option` as its type or, in a structure, a default value that neither depends on other fields nor is made by a tactic; `status.active` is a case that is not there any more, and there may be values of it; `email` was text and is nat now
-/
#guard_msgs in
#eval why V1.User Wrong.User

-- Candid has only a hash of a name, and it is said in the words of the version that has it.
/--
info: the value was record { status : variant { active; suspended : record { reason : text } }; name : text; email : opt text; visits : nat } and is text now
-/
#guard_msgs in
#eval why V1.User String
/-- info: the value was opt nat and is nat now -/
#guard_msgs in
#eval why (Option Nat) Nat
-- If an option becomes an option of an option, an old `none` could be one or the other as well.
/-- info: `[]` was opt nat and is opt opt nat now -/
#guard_msgs in
#eval why (Array (Option Nat)) (Array (Option (Option Nat)))
/-- info: the value was opt nat and is opt opt nat now -/
#guard_msgs in
#eval why (Option (Option Nat)) (Option (Option (Option Nat)))
/-- info: the value was nat and is opt opt nat now -/
#guard_msgs in
#eval why Nat (Option (Option Nat))
/-- info: `[]` was int and is nat now -/
#guard_msgs in
#eval why (Array Int) (Array Nat)
/-- info: `[].1` was text and is nat now -/
#guard_msgs in
#eval why (Array (Nat × String)) (Array (Nat × Option Nat))
/-- info: the value was func (nat) -> (nat) query and is func (nat) -> (nat) now -/
#guard_msgs in
#eval why (MethodRef .query (Nat → Nat)) (MethodRef .update (Nat → Nat))
/-- info: the value was service { get : func (nat) -> (nat) query } and is service { get : func (text) -> (nat) query; set : func (nat) -> () } now -/
#guard_msgs in
#eval why (ServiceRef (.service [("get", Signature.type .query (Nat → Nat))]))
  (ServiceRef (.service [("get", Signature.type .query (String → Nat)), ("set", Signature.type .update (Nat → Unit))]))
/-- info: `[].0` is a map whose keys could be equal now, since a part of them is gone or `Reserved`; `[].1` is a set whose elements could be equal now, since a part of them is gone or `Reserved` -/
#guard_msgs in
#eval why (Array (Std.HashMap Place Nat × Std.HashSet Place × Nat)) (Array (Std.HashMap Row Nat × Std.HashSet Row × Nat))
-- So nobody should be told to try it there.
/-- info: `[].0.column` of the type nat is not there any more, and two keys or elements could be equal without it -/
#guard_msgs in
#eval why (Std.HashMap Place Nat) (Std.HashMap OnlyRow Nat)
/-- info: `[].1.column` of the type nat is not there any more, and two keys or elements could be equal without it -/
#guard_msgs in
#eval why (Option (Std.HashSet (Nat × Option Place))) (Option (Std.HashSet (Nat × Option OnlyRow)))
/-- info: `[].1.column` of the type nat is not there any more. If it is not needed, give it the type `Reserved` -/
#guard_msgs in
#eval why (Std.HashMap Nat Place) (Std.HashMap Nat OnlyRow)
-- Not either if this part comes first in another place, where it could be `Reserved`.
/-- info: `0.column` of the type nat is not there any more. If it is not needed, give it the type `Reserved`; `1` is a map whose keys could be equal now, since a part of them is gone or `Reserved` -/
#guard_msgs in
#eval why (Place × Std.HashMap Place Nat) (OnlyRow × Std.HashMap OnlyRow Nat)
namespace Door
inductive Strict where
  | closed (reason : String)
  | opened
  deriving CandidType
end Door
/--
info: `closed.reason` is a new field, which the values that are there do not have. It needs an `Option` as its type or, in a structure, a default value that neither depends on other fields nor is made by a tactic
-/
#guard_msgs in
#eval why Door.Plain Door.Strict
/-- info: `closed` was record { reason : text } and is null now -/
#guard_msgs in
#eval why Door.Strict Door.Plain

-- What there is to do about it comes after that.
/--
info: "the value was opt nat and is nat now. They have the type opt nat. A clause `from (old : T) => …` after the declaration, where T is the type that they had, says how to make a new value of such a one"
-/
#guard_msgs in
#eval refusal (Option Nat) Nat

/-! ## Conditions -/

/-- Dates, as numbers of days, of which the second is not before the first. -/
structure Span where
  first : Nat
  last : Nat
  ordered : first ≤ last
  deriving CandidType, Repr
namespace Free
structure Span where
  first : Nat
  last : Nat
  deriving CandidType, Repr
end Free
namespace Strict
structure Span where
  first : Nat
  last : Nat
  ordered : first < last
  deriving CandidType, Repr
end Strict

def week : Span := ⟨3, 10, by decide⟩
/-- info: Except.ok { first := 3, last := 10 } -/
#guard_msgs in
#eval (after Span week : Except String Free.Span)
/-- info: the value has to satisfy a condition now that the values which are there were not checked for: first ≤ last -/
#guard_msgs in
#eval why Free.Span Span
/-- info: the value has to satisfy a condition now that the values which are there were not checked for: first < last (exactly: "LT.lt Nat first last"; they were checked for: "LE.le Nat first last") -/
#guard_msgs in
#eval why Span Strict.Span

-- The same can be said in another way. Then a type can state the text that its condition had.
namespace Stated
structure Span where
  span : Tests.Changes.Span
  deriving Repr
instance : CandidType Span := .via (condition := "LE.le Nat first last") (fun s => (⟨s.span.first, s.span.last⟩ : Free.Span)) fun s =>
  if h : s.first ≤ s.last then .ok ⟨⟨s.first, s.last, h⟩⟩ else .error "first is above last"
end Stated
/-- info: Except.ok { span := { first := 3, last := 10, ordered := _ } } -/
#guard_msgs in
#eval (after Span week : Except String Stated.Span)
#guard Schema.of (CandidType.type Span) == Schema.of (CandidType.type Stated.Span)

/-- A text with a limit. -/
abbrev Text (n : Nat) := { text : String // text.length ≤ n }
structure Note (n : Nat) where
  text : String
  short : text.length ≤ n
  deriving CandidType, Repr
/-- info: the value has to satisfy a condition now that the values which are there were not checked for: text.length ≤ n, where n = 10 (exactly: "LE.le Nat (String.length text) $1, where $1 = 10"; they were checked for: "LE.le Nat (String.length text) $1, where $1 = 20") -/
#guard_msgs in
#eval why (Note 20) (Note 10)
/-- info: Except.ok { text := "short", short := _ } -/
#guard_msgs in
#eval (after (Note 20) ⟨"short", by decide⟩ : Except String (Note 20))

/-- Another way to write numbers, with the condition in words. -/
structure Even where
  half : Nat
  deriving Repr
instance : CandidType Even := .via (condition := "even") (2 * ·.half) fun n => if n % 2 = 0 then .ok ⟨n / 2⟩ else .error "odd"
/-- info: the value has to satisfy a condition now that the values which are there were not checked for: even -/
#guard_msgs in
#eval why Nat Even
/-- info: Except.ok 6 -/
#guard_msgs in
#eval (after Even ⟨3⟩ : Except String Nat)

-- What refers to a canister becomes the principal of that.
#guard ((after (ServiceRef (.service [])) ⟨.anonymous⟩ : Except String Principal).toOption == some .anonymous)

-- An option of something that says nothing would lose the value. And where there were no values, anything can come.
#guard !isPossible Nat (Option Reserved) && !isPossible Nat (Option Unit) && isPossible (Array Empty) (Array Nat)

/-! ## Which conditions and default values are the same -/

/-- With a second condition, which the values of the type `Span` were not checked for. -/
structure Month where
  first : Nat
  last : Nat
  ordered : first ≤ last
  short : last ≤ first + 31
  deriving CandidType
#guard !isPossible Span Month && isPossible Month Span

-- A condition on one alternative.
inductive Shape where
  | square (side : Nat) (some : 0 < side)
  | point
  deriving CandidType
namespace Free
inductive Shape where
  | square (side : Nat)
  | point
  deriving CandidType
end Free
#guard !isPossible Free.Shape Shape && isPossible Shape Free.Shape

-- One on an argument without a name is about a certain place. It is the same if that gets the name that it has in Candid.
namespace First
inductive Edge where
  | edge (_ : Nat) (small : ‹Nat› < 5) (_ : Nat)
  deriving CandidType
end First
namespace Second
inductive Edge where
  | edge (_ _ : Nat) (small : ‹Nat› < 5)
  deriving CandidType
end Second
namespace Named
inductive Edge where
  | edge (_0_ : Nat) (small : _0_ < 5) (_1_ : Nat)
  deriving CandidType
end Named
#guard !isPossible First.Edge Second.Edge && !isPossible Second.Edge First.Edge && !isPossible Second.Edge Named.Edge
#guard Schema.of (CandidType.type First.Edge) == Schema.of (CandidType.type Named.Edge)

-- The same words can mean something else, and other words the same.
namespace Small
abbrev limit := 10
structure Amount where
  amount : Nat
  small : amount ≤ limit
  deriving CandidType
end Small
namespace Large
abbrev limit := 1000
structure Amount where
  amount : Nat
  small : amount ≤ limit
  deriving CandidType
end Large
#guard !isPossible Large.Amount Small.Amount
section
local infix:50 " atMost " => LE.le
structure Amount where
  amount : Nat
  small : amount atMost Small.limit
  deriving CandidType
end
#guard isPossible Small.Amount Amount

-- Of a constant that a condition mentions, the value counts, and neither its name nor where it is.
def most := 3
namespace Few
def most := 2
end Few
namespace Again
private def limit := 3
end Again
structure Tries where
  tries : Nat
  fine : tries ≤ most
  deriving CandidType
namespace Few
structure Tries where
  tries : Nat
  fine : tries ≤ most
  deriving CandidType
end Few
namespace Again
structure Tries (n : Nat) where
  tries : Nat
  fine : tries ≤ limit
  deriving CandidType
structure Attempts (n : Nat) where
  tries : Nat
  fine : tries ≤ n
  deriving CandidType
end Again
/--
info: the value has to satisfy a condition now that the values which are there were not checked for: tries ≤ most, where most = 2 (exactly: "LE.le Nat tries $1, where $1 = 2"; they were checked for: "LE.le Nat tries $1, where $1 = 3")
-/
#guard_msgs in
#eval why Tries Few.Tries
#guard isPossible Tries (Again.Tries 7) && isPossible Tries (Again.Attempts 3) && !isPossible Tries (Again.Attempts 2)
-- A number that is written there is another text than a constant with this value. So the copy of an old type needs a constant, as the guide says.
namespace Plain
structure Tries where
  tries : Nat
  fine : tries ≤ 3
  deriving CandidType
end Plain
#guard !isPossible Tries Plain.Tries && !isPossible Plain.Tries Tries
-- Which one of two is where does count.
structure Bounds (first last : Nat) where
  n : Nat
  ok : first ≤ n ∧ n ≤ last ∧ last ≤ 9
  deriving CandidType
structure Mixed (first last : Nat) where
  n : Nat
  ok : first ≤ n ∧ n ≤ last ∧ first ≤ 9
  deriving CandidType
#guard isPossible (Bounds 3 5) (Bounds 3 5) && !isPossible (Bounds 3 5) (Bounds 5 3) && !isPossible (Bounds 3 5) (Mixed 3 5) && isPossible (Bounds 3 3) (Bounds 3 3)
-- In a text each space counts.
namespace Wide
structure Tries where
  tries : Nat
  fine : tries ≠ 5 ∧ "a  b" ≠ "a b"
  deriving CandidType
end Wide
namespace Narrow
structure Tries where
  tries : Nat
  fine : tries ≠ 5 ∧ "a b" ≠ "a b"
  deriving CandidType
end Narrow
#guard !isPossible Wide.Tries Narrow.Tries

-- The same words about other types are another condition: 0 - 1 is 0 for a `Nat`, and -1 for an `Int`.
structure Count where
  n : Nat
  ok : n - 1 ≥ 0
  deriving CandidType
-- The value of a constant or a parameter has the names of fields and cases. So it is the same if the type gets more cases, and another one if the numbers
-- of the cases are the same by chance.
namespace First
inductive Role where
  | viewer | editor (since : Nat)
  deriving CandidType, DecidableEq, Repr
def mayWrite : List Role := [.editor 3, .viewer]
structure Post where
  author : Role
  allowed : author ∈ mayWrite
  deriving CandidType
end First
namespace More
inductive Role where
  | admin | editor (since : Nat) | viewer
  deriving CandidType, DecidableEq
def mayWrite : List Role := [.editor 3, .viewer]
structure Post where
  author : Role
  allowed : author ∈ mayWrite
  deriving CandidType
end More
namespace Other
def mayWrite : List More.Role := [.editor 3, .admin]
structure Post where
  author : More.Role
  allowed : author ∈ mayWrite
  deriving CandidType
end Other
#guard isPossible First.Post More.Post && !isPossible First.Post Other.Post
/--
info: the value has to satisfy a condition now that the values which are there were not checked for: author ∈ mayWrite, where mayWrite = [(editor {since := 3}), admin] (exactly: "Membership.mem Role (List Role) $1 author, where $1 = [(editor {since := 3}), admin]"; they were checked for: "Membership.mem Role (List Role) $1 author, where $1 = [(editor {since := 3}), viewer]")
-/
#guard_msgs in
#eval why First.Post Other.Post
-- Of a field of a constant only this field counts.
structure Limits where
  title : Nat
  text : Nat
structure AllLimits where
  notes : Limits
  users : Limits
def limits : AllLimits := { notes := { title := 10, text := 1000 }, users := { title := 20, text := 0 } }
structure Headline where
  title : String
  short : title.length ≤ limits.notes.title
  deriving CandidType
namespace Longer
def limits : AllLimits := { notes := { title := 10, text := 2000 }, users := { title := 30, text := 0 } }
structure Headline where
  title : String
  short : title.length ≤ limits.notes.title
  deriving CandidType
end Longer
namespace Shorter
def limits : AllLimits := { notes := { title := 5, text := 1000 }, users := { title := 20, text := 0 } }
structure Headline where
  title : String
  short : title.length ≤ limits.notes.title
  deriving CandidType
end Shorter
#guard isPossible Headline Longer.Headline
/--
info: the value has to satisfy a condition now that the values which are there were not checked for: title.length ≤ limits.notes.title, where limits.notes.title = 5 (exactly: "LE.le Nat (String.length title) $1, where $1 = 5"; they were checked for: "LE.le Nat (String.length title) $1, where $1 = 10")
-/
#guard_msgs in
#eval why Headline Shorter.Headline
-- An instance that is a parameter counts by its value too.
class Most where
  length : Nat
@[reducible] def ten : Most := ⟨10⟩
@[reducible] def five : Most := ⟨5⟩
structure Nickname [Most] where
  text : String
  short : text.length ≤ Most.length
  deriving CandidType
/--
info: the value has to satisfy a condition now that the values which are there were not checked for: text.length ≤ Most.length, where inst.length = 5 (exactly: "LE.le Nat (String.length text) $1, where $1 = 5"; they were checked for: "LE.le Nat (String.length text) $1, where $1 = 10")
-/
#guard_msgs in
#eval why (@Nickname ten) (@Nickname five)
/-- All kinds of values. The elements of a set are in the order of their texts. -/
structure Kinds where
  nat : Nat := 5
  int : Int := -5
  small : UInt8 × UInt16 × UInt32 × UInt64 := (200, 40000, 4000000000, 18000000000000000000)
  signed : Int8 × Int16 × Int32 × Int64 := (-100, -30000, -2000000000, -9000000000000000000)
  floats : Float × Float32 := (0.1, 0.1)
  bool : Bool := true
  text : String := "a \"b\"\n"
  principal : Principal := .anonymous
  bytes : ByteArray := ⟨#[1, 2]⟩
  nothing : Unit := ()
  options : Option (Option Nat) × Option Nat := (some none, some 3)
  result : Except String Nat := .error "e"
  roles : Array First.Role := #[.viewer, .editor 3]
  set : Std.HashSet Nat := .ofList [16, 0, 7]
  map : Std.HashMap String Nat := .ofList [("b", 1), ("a", 2)]
  tree : Std.TreeMap Nat String := .ofList [(1, "x"), (2, "y")]
  method : MethodRef .query (Nat → Nat) := ⟨.anonymous, "get"⟩
  deriving CandidType
/--
info: {int := -5, map := [{0 := "a", 1 := 2}, {0 := "b", 1 := 1}], nat := 5, set := [0, 16, 7], result := (Err "e"), method := 2vxsx-fae."get", principal := 2vxsx-fae, bool := true, floats := {0 := the float64 with the bits 4591870180066957722, 1 := the float32 with the bits 1036831949}, text := "a \"b\"\n", tree := [{0 := 1, 1 := "x"}, {0 := 2, 1 := "y"}], nothing := null, small := {0 := 200, 1 := 40000, 2 := 4000000000, 3 := 18000000000000000000}, signed := {0 := -100, 1 := -30000, 2 := -2000000000, 3 := -9000000000000000000}, bytes := [1, 2], options := {0 := some none, 1 := some 3}, roles := [viewer, (editor {since := 3})]}
-/
#guard_msgs in
#eval IO.println (Derive.textOf ({} : Kinds))
-- The same sets and maps, whose elements are in another order.
def sixteen : List (Std.HashSet Nat) := [.ofList [0, 16], .ofList [16, 0]]
#guard (sixteen.map (·.toList)).eraseDups.length == 2 && (sixteen.map Derive.textOf).eraseDups == ["[0, 16]"]
#guard Derive.textOf (Std.HashMap.ofList [(0, 1), (16, 2)]) == Derive.textOf (Std.HashMap.ofList [(16, 2), (0, 1)])
structure Few where
  set : Std.HashSet Nat
instance : CandidType Few := .via (condition := "less than 5") (·.set) fun set => if set.size < 5 then .ok ⟨set⟩ else .error "too many"
#guard ((sixteen.map Few.mk).map Derive.textOf).eraseDups == ["[0, 16]"]

-- A clause is for a copy of the old types. The instances of these have other names, which do not count, also where they are ordinary implicit arguments.
namespace Tagged
inductive Tag where
  | public_ | draft
  deriving CandidType, BEq, Hashable
structure Post where
  tags : Std.HashSet Tag
  readable : tags.contains .public_
  deriving CandidType
end Tagged
namespace Copied
inductive Tag where
  | public_ | draft
  deriving CandidType, DecidableEq, Hashable
structure Post where
  tags : Std.HashSet Tag
  readable : tags.contains .public_
  deriving CandidType
end Copied
/--
info: Eq Bool (HashSet.contains Tag tags Tag.public_) Bool.true
-/
#guard_msgs in
#eval for (_, condition) in (Schema.of (CandidType.type Tagged.Post)).conditions.take 1 do IO.println condition.key
#guard isPossible Tagged.Post Copied.Post

namespace Whole
structure Count where
  n : Int
  ok : n - 1 ≥ 0
  deriving CandidType
structure Between (α : Type) [LE α] [DecidableLE α] where
  first : α
  last : α
  ordered : first ≤ last
  deriving CandidType
end Whole
/--
info: the value has to satisfy a condition now that the values which are there were not checked for: n - 1 ≥ 0 (exactly: "GE.ge Int (HSub.hSub Int Int Int n (1 : Int)) (0 : Int)"; they were checked for: "GE.ge Nat (HSub.hSub Nat Nat Nat n (1 : Nat)) (0 : Nat)")
-/
#guard_msgs in
#eval why Count Whole.Count
/--
info: the value has to satisfy a condition now that the values which are there were not checked for: first ≤ last (exactly: "LE.le $1 first last, where $1 = int"; they were checked for: "LE.le $1 first last, where $1 = nat")
-/
#guard_msgs in
#eval why (Whole.Between Nat) (Whole.Between Int)
-- Of a type that is a parameter it counts what it is to Candid and what its parts are called, but neither in which namespace it is nor whether it is
-- another word for a type.
abbrev Day := Nat
structure Since where
  first : Day
  last : Day
  ordered : LE.le (α := Day) first last
  deriving CandidType
#guard isPossible Since Span && isPossible Span Since
structure Ticket (α : Type) where
  prices : Array α
  some : prices.size > 0
  deriving CandidType
structure Price (α : Type) where
  amount : α
  deriving CandidType
namespace Other
structure Price (α : Type) where
  amount : α
  deriving CandidType
end Other
#guard isPossible (Ticket (Price Nat)) (Ticket (Other.Price Nat)) && !isPossible (Ticket (Price Nat)) (Ticket (Price Int))
#guard isPossible (Ticket (Nat × String)) (Ticket (Nat × String)) && !isPossible (Ticket (Nat × String)) (Ticket (Int × String))
#guard !isPossible (Ticket (Option Nat)) (Ticket (Option Int)) && !isPossible (Ticket (Array (Note 5))) (Ticket (Array (Note 6)))
-- Neither is what Lean shows only if it is asked to.
def IsShort {limit : Nat} (text : String) : Prop := text.length < limit
instance : Decidable (IsShort (limit := limit) text) := inferInstanceAs (Decidable (text.length < limit))
structure Title where
  text : String
  short : IsShort (limit := 10) text
  deriving CandidType
namespace Few
structure Title where
  text : String
  short : IsShort (limit := 5) text
  deriving CandidType
end Few
#guard !isPossible Title Few.Title

-- For each `match` Lean makes a function, which is called after the first place that has the same one. That makes no difference, but its patterns do.
structure Discount where
  percent : Option Nat
  ok : (match percent with | some n => n < 100 | none => true) = true
  deriving CandidType
namespace Later
def isSmall : Option Nat → Bool | some 100 => true | some n => n < 10 | none => true
structure Discount where
  percent : Option Nat
  ok : (match percent with | some n => n < 100 | none => true) = true
  deriving CandidType
structure Hundred where
  percent : Option Nat
  ok : (match percent with | some 100 => true | some n => n < 100 | none => true) = true
  deriving CandidType
end Later
#guard isPossible Discount Later.Discount && !isPossible Discount Later.Hundred && !isPossible Later.Hundred Discount
/--
info: Eq Bool (match percent with | (Option.some Nat #1) => (Decidable.decide (LT.lt Nat #1 (100 : Nat))) | (Option.none Nat) => Bool.true) Bool.true
Eq Bool (match percent with | (Option.some Nat (100 : Nat)) => Bool.true | (Option.some Nat #1) => (Decidable.decide (LT.lt Nat #1 (100 : Nat))) | (Option.none Nat) => Bool.true) Bool.true
-/
#guard_msgs in
#eval for (_, condition) in (Schema.of (CandidType.type (Discount × Later.Hundred))).conditions do IO.println condition.key

-- Lean matches the proofs that are about the value as well. That they are there makes no difference, nor what they are called.
namespace Given
structure Discount where
  percent : Option Nat
  given : percent ≠ none
  even : percent.all (· % 2 = 0)
  ok : (match percent with | some n => n < 100 | none => true) = true
  deriving CandidType
end Given
namespace Renamed
structure Discount where
  percent : Option Nat
  isEven : percent.all (· % 2 = 0)
  isGiven : percent ≠ none
  ok : (match percent with | some n => n < 100 | none => true) = true
  deriving CandidType
end Renamed
#guard isPossible Given.Discount Renamed.Discount && isPossible Given.Discount Discount && !isPossible Discount Given.Discount
structure Matched where
  a : Option Nat
  b : Except String Nat
  given : a ≠ none
  nested : (match h : a, b with
    | some n, .ok m => (match m with | 0 => n | k + 1 => k)
    | some n, .error _ => n
    | none, _ => absurd h given) < 9
  function : ((match a with | some n => fun m => m < n | none => fun _ => true) : Nat → Bool) 3
  deriving CandidType
/--
info: Ne (Option Nat) a (Option.none Nat)
LT.lt Nat (match a, b with | (Option.some Nat #1), (Except.ok String Nat #2) => (match #2 with | (0 : Nat) => #1 | (Nat.succ #3) => #3) | (Option.some Nat #1), (Except.error String Nat #2) => #1 | (Option.none Nat), #1 => (absurd (Eq (Option Nat) a (Option.none Nat)) Nat _ _)) (9 : Nat)
Eq Bool ((match a with | (Option.some Nat #1) => (fun #2 : Nat => (Decidable.decide (LT.lt Nat #2 #1))) | (Option.none Nat) => (fun #1 : Nat => Bool.true)) (3 : Nat)) Bool.true
Ne (Option Nat) percent (Option.none Nat)
Eq Bool (Option.all Nat (fun #1 : Nat => (Decidable.decide (Eq Nat (HMod.hMod Nat Nat Nat #1 (2 : Nat)) (0 : Nat)))) percent) Bool.true
Eq Bool (match percent with | (Option.some Nat #1) => (Decidable.decide (LT.lt Nat #1 (100 : Nat))) | (Option.none Nat) => Bool.true) Bool.true
-/
#guard_msgs in
#eval for (_, condition) in (Schema.of (CandidType.type (Matched × Given.Discount))).conditions do IO.println condition.key

-- A `panic!` knows where it is in the file, and an `assert!` also what is written there.
structure Offer where
  price : Option Nat
  small : (match price with | some n => n | none => unreachable!) < 100
  even : (assert! price.isSome; price.getD 0 % 2) = 0
  other : (if price.isSome then some else panic! "no price") 5 = some 5
  applied : price.isSome ∨ (panic! "no price" : Nat → Nat) 5 = 0
  deriving CandidType
namespace Later
structure Offer where
  price : Option Nat

  small : (match price with | some n => n | none => unreachable!) < 100
  even : (assert! price.isSome -- There is one.
    price.getD 0 % 2) = 0
  other : (if price.isSome then some else panic! "There is no price.") 5 = some 5
  applied : price.isSome ∨ (panic! "There is no price." : Nat → Nat) 5 = 0
  deriving CandidType
end Later
#guard isPossible Offer Later.Offer && isPossible Later.Offer Offer
/--
info: LT.lt Nat (match price with | (Option.some Nat #1) => #1 | (Option.none Nat) => (panic Nat)) (100 : Nat)
Eq Nat (ite Nat (Eq Bool (Option.isSome Nat price) Bool.true) (HMod.hMod Nat Nat Nat (Option.getD Nat price (0 : Nat)) (2 : Nat)) (panic Nat)) (0 : Nat)
Eq (Option Nat) (ite (∀ #1 : Nat, (Option Nat)) (Eq Bool (Option.isSome Nat price) Bool.true) (Option.some Nat) (panic (∀ #1 : Nat, (Option Nat))) (5 : Nat)) (Option.some Nat (5 : Nat))
Or (Eq Bool (Option.isSome Nat price) Bool.true) (Eq Nat (panic (∀ #1 : Nat, Nat) (5 : Nat)) (0 : Nat))
-/
#guard_msgs in
#eval for (_, condition) in (Schema.of (CandidType.type Offer)).conditions do IO.println condition.key

-- Parameters that look the same, though they are not.
structure Rate (most : Float) where
  rate : Float
  ok : rate ≤ most
  deriving CandidType
structure Choice (allowed : List String) where
  name : String
  ok : name ∈ allowed
  deriving CandidType
#guard !isPossible (Rate 0.0000002) (Rate 0.0000001) && isPossible (Rate 0.0000002) (Rate 0.0000002)
#guard !isPossible (Choice ["a, b"]) (Choice ["a", "b"]) && isPossible (Choice ["a", "b"]) (Choice ["a", "b"])
/-- This has no text but the names of its constructors. -/
inductive Size where | small | large
def Size.most : Size → Nat
  | small => 5
  | large => 20
structure Sized (size : Size) where
  text : String
  short : text.length ≤ size.most
  deriving CandidType
/--
info: the value has to satisfy a condition now that the values which are there were not checked for: text.length ≤ size.most, where size = small (exactly: "LE.le Nat (String.length text) (Size.most $1), where $1 = small"; they were checked for: "LE.le Nat (String.length text) (Size.most $1), where $1 = large")
-/
#guard_msgs in
#eval why (Sized .large) (Sized .small)

-- What makes no difference to a condition: how something in it is proved, a tactic for new values, and the namespace of the types that it is about. A
-- copy of an old type, which a clause is for, has another one.
namespace V1
inductive Kind where | cash | card (number : String)
  deriving CandidType, DecidableEq
structure Payment where
  kind : Kind
  prices : Array Nat
  two : 1 < prices.size
  rising : prices[0] ≤ prices[1]
  small : prices.size ≤ 1000
  paid : kind ≠ .cash
  deriving CandidType
structure Order where
  payment : Payment
  some : payment.prices ≠ #[]
  each : ∀ price ∈ payment.prices, price > 0
  deriving CandidType
end V1
namespace V2
inductive Kind where | cash | card (number : String)
  deriving CandidType, DecidableEq
structure Payment where
  kind : Kind
  prices : Array Nat
  atLeastTwo : 1 < prices.size
  rising : prices[0] ≤ prices[1]
  small : prices.size ≤ 1000 := by decide
  paid : kind ≠ .cash
  deriving CandidType
structure Order where
  payment : Payment
  some : payment.prices ≠ #[]
  each : ∀ p ∈ payment.prices, p > 0
  deriving CandidType
end V2
#guard isPossible V1.Order V2.Order && isPossible V2.Order V1.Order
-- The exact texts.
/--
info: Ne (Array Nat) (Payment.prices payment) (List.toArray Nat (List.nil Nat))
∀ #1 : Nat, (∀ #2 : (Membership.mem Nat (Array Nat) (Payment.prices payment) #1), (GT.gt Nat #1 (0 : Nat)))
LT.lt Nat (1 : Nat) (Array.size Nat prices)
LE.le Nat (GetElem.getElem (Array Nat) Nat Nat (fun #1 : (Array Nat) => (fun #2 : Nat => (LT.lt Nat #2 (Array.size Nat #1)))) prices (0 : Nat) _) (GetElem.getElem (Array Nat) Nat Nat (fun #1 : (Array Nat) => (fun #2 : Nat => (LT.lt Nat #2 (Array.size Nat #1)))) prices (1 : Nat) _)
LE.le Nat (Array.size Nat prices) (1000 : Nat)
Ne Kind kind Kind.cash
-/
#guard_msgs in
#eval for (_, condition) in (Schema.of (CandidType.type V1.Order)).conditions do IO.println condition.key

-- A variable of a `let` counts by its value, as constants do. A private function has the name that it has in its module.
private def isOdd (n : Nat) : Bool := n % 2 = 1
def lowest : Int := -5
def separator : Char := ';'
structure Line where
  number : Nat
  text : String
  ok : let least := 3; least ≤ number ∧ lowest ≤ number ∧ text.front ≠ separator ∧ isOdd number
  deriving CandidType
/--
info: And (LE.le Nat (3 : Nat) number) (And (LE.le Int $1 (Nat.cast Int number)) (And (Ne Char (String.front text) $2) (Eq Bool (Tests.Changes.isOdd number) Bool.true))), where $1 = -5, $2 = ';'
-/
#guard_msgs in
#eval for (_, condition) in (Schema.of (CandidType.type Line)).conditions do IO.println condition.key

-- What a type has can be private although the type is not, or the other way round. The namespace of the type does not count in either case.
namespace Status
inductive Status where | todo | done
  deriving CandidType
private def Status.isFinal : Status → Bool | .done => true | _ => false
private inductive Priority where | low | high
  deriving CandidType
def Priority.isHigh : Priority → Bool | .high => true | _ => false
structure Job where
  status : Status
  priority : Priority
  result : Option Nat
  ok : status.isFinal ∨ priority.isHigh → result.isSome
  deriving CandidType
end Status
/-- info: ∀ #1 : (Or (Eq Bool (Status.isFinal status) Bool.true) (Eq Bool (Priority.isHigh priority) Bool.true)), (Eq Bool (Option.isSome Nat result) Bool.true) -/
#guard_msgs in
#eval for (_, condition) in (Schema.of (CandidType.type Status.Job)).conditions do IO.println condition.key

-- The same is so for a type that is defined as another one.
namespace Price
def Cents := Nat
deriving CandidType, LT, DecidableLT
instance : OfNat Cents n := inferInstanceAs (OfNat Nat n)
def Cents.isRound (_ : Cents) : Bool := true
def Many (α : Type) := Array α
instance [CandidType α] : CandidType (Many α) := inferInstanceAs (CandidType (Array α))
def Many.isShort (xs : Many α) : Bool := Array.size xs < 5
structure Order where
  amount : Cents
  others : Many Cents
  positive : 0 < amount
  round : amount.isRound
  few : others.isShort
  deriving CandidType
end Price
/--
info: LT.lt Cents (0 : Cents) amount
Eq Bool (Cents.isRound amount) Bool.true
Eq Bool (Many.isShort Cents others) Bool.true
-/
#guard_msgs in
#eval for (_, condition) in (Schema.of (CandidType.type Price.Order)).conditions do IO.println condition.key

-- A constant can be in an abbreviation of a type, or in the types of a `match`. One whose type is a class counts by its value as well, unless Lean has
-- found it, and so does a type that is an abbreviation of a parameter.
def maxLength : Nat := 20
structure Short (n : Nat) where
  text : String
  deriving CandidType, DecidableEq
abbrev ShortName := Short maxLength
abbrev Same (α : Type) := α
class Ceiling where
  height : Nat
@[instance_reducible] def ceiling : Ceiling := ⟨5⟩
instance : Ceiling := ⟨500⟩
structure Person (α : Type) [DecidableEq α] where
  first : ShortName
  last : ShortName
  middle : Option ShortName
  notes : Array α
  different : first ≠ last
  hasMiddle : (match middle with | some name => name = first | none => true) = true
  chosen : notes.size ≤ ceiling.height
  found : notes.size ≤ Ceiling.height
  other : ∀ note : Same α, note ∈ notes.toList → note ∈ notes
  deriving CandidType
/--
info: Ne (Short $1) first last, where $1 = 20
Eq Bool (match middle with | (Option.some (Short $1) #1) => (Decidable.decide (Eq (Short $1) #1 first)) | (Option.none (Short $1)) => Bool.true) Bool.true, where $1 = 20
LE.le Nat (Array.size $1 notes) $2, where $1 = nat, $2 = 5
LE.le Nat (Array.size $1 notes) Ceiling.height, where $1 = nat
∀ #1 : $1, (∀ #2 : (Membership.mem $1 (List $1) (Array.toList $1 notes) #1), (Membership.mem $1 (Array $1) notes #1)), where $1 = nat
-/
#guard_msgs in
#eval for (_, condition) in (Schema.of (CandidType.type (Person Nat))).conditions do IO.println condition.key

-- What a bound variable is called makes no difference, also if the same is in two places, one deeper than the other. And neither does the namespace of a
-- type that only a method of a parameter has.
structure Point where
  x : Nat
  y : Nat
  deriving CandidType
structure Away (α : Type) where
  n : Nat
  others : Array α
  ok : (∀ x : Fin 3, x.val ≠ n) ∧ ∃ z : Fin 2, z.val = 1 ∧ ∀ x : Fin 3, x.val ≠ n
  few : others.size < 3
  deriving CandidType
namespace Later
structure Point where
  x : Nat
  y : Nat
  deriving CandidType
structure Away (α : Type) where
  n : Nat
  others : Array α
  ok : (∀ i : Fin 3, i.val ≠ n) ∧ ∃ z : Fin 2, z.val = 1 ∧ ∀ j : Fin 3, j.val ≠ n
  few : others.size < 3
  deriving CandidType
end Later
#guard isPossible (Away (MethodRef .query (Point → Nat))) (Later.Away (MethodRef .query (Later.Point → Nat)))
#guard !isPossible (Away (MethodRef .query (Point → Nat))) (Later.Away (MethodRef .update (Later.Point → Nat)))
/--
info: And (∀ #1 : (Fin (3 : Nat)), (Ne Nat (Fin.val (3 : Nat) #1) n)) (Exists (Fin (2 : Nat)) (fun #1 : (Fin (2 : Nat)) => (And (Eq Nat (Fin.val (2 : Nat) #1) (1 : Nat)) (∀ #2 : (Fin (3 : Nat)), (Ne Nat (Fin.val (3 : Nat) #2) n)))))
LT.lt Nat (Array.size $1 others) (3 : Nat), where $1 = func (Point) -> (vec nat) query
And (∀ #1 : (Fin (3 : Nat)), (Ne Nat (Fin.val (3 : Nat) #1) n)) (Exists (Fin (2 : Nat)) (fun #1 : (Fin (2 : Nat)) => (And (Eq Nat (Fin.val (2 : Nat) #1) (1 : Nat)) (∀ #2 : (Fin (3 : Nat)), (Ne Nat (Fin.val (3 : Nat) #2) n)))))
LT.lt Nat (Array.size $1 others) (3 : Nat), where $1 = service {"get it" : func (nat, Point) -> (int)}
-/
#guard_msgs in
#eval for (_, condition) in (Schema.of (CandidType.type (Away (MethodRef .query (Point → Array Nat)) ×
    Away (ServiceRef (.service [("get it", Signature.type .update (Nat → Point → Int))]))))).conditions do IO.println condition.key

-- A field can have the name of a bound variable.
structure Numbered where
  «#1» : Nat
  ok : ∀ i : Fin 3, i.val ≠ «#1»
  deriving CandidType
/-- info: ∀ #1 : (Fin (3 : Nat)), (Ne Nat (Fin.val (3 : Nat) #1) «#1») -/
#guard_msgs in
#eval for (_, condition) in (Schema.of (CandidType.type Numbered)).conditions do IO.println condition.key

-- Texts and characters, and the names of parameters, are written as this library does it, whatever a version of Lean does.
structure «Ціна» where
  amount : Nat
  deriving CandidType
structure «a.b» where
  amount : Nat
  deriving CandidType
macro "declare_hidden" name:ident : command => `(
  structure Hidden where
    amount : Nat
    deriving CandidType
  abbrev $name := Hidden)
declare_hidden Known
def quote : Char := '\''
def quoted : String := "'\"\\\n\t"
structure Pair where
  id : Nat
  text : String
  deriving CandidType
def pair : Pair := ⟨1, quoted⟩
def Pair.isAbout (pair : Pair) (text : String) : Bool := pair.text != text
structure Sold (α : Type) where
  prices : Array α
  text : String
  some : prices.size > 0
  ok : text ≠ "a \"b\" \\ \n\té" ∧ text.front ≠ '\'' ∧ text.front ≠ quote ∧ text ≠ quoted ∧ pair.isAbout text
  deriving CandidType
/--
info: GT.gt Nat (Array.size $1 prices) (0 : Nat), where $1 = Ціна
And (Ne String text "a \"b\" \\ \n	é") (And (Ne Char (String.front text) (Char.ofNat 39)) (And (Ne Char (String.front text) $1) (And (Ne String text $2) (Eq Bool (Pair.isAbout $3 text) Bool.true)))), where $1 = ''', $2 = "'\"\\\n	", $3 = {id := 1, text := "'\"\\\n	"}
GT.gt Nat (Array.size $1 prices) (0 : Nat), where $1 = «a.b»
And (Ne String text "a \"b\" \\ \n	é") (And (Ne Char (String.front text) (Char.ofNat 39)) (And (Ne Char (String.front text) $1) (And (Ne String text $2) (Eq Bool (Pair.isAbout $3 text) Bool.true)))), where $1 = ''', $2 = "'\"\\\n	", $3 = {id := 1, text := "'\"\\\n	"}
GT.gt Nat (Array.size $1 prices) (0 : Nat), where $1 = Hidden
And (Ne String text "a \"b\" \\ \n	é") (And (Ne Char (String.front text) (Char.ofNat 39)) (And (Ne Char (String.front text) $1) (And (Ne String text $2) (Eq Bool (Pair.isAbout $3 text) Bool.true)))), where $1 = ''', $2 = "'\"\\\n	", $3 = {id := 1, text := "'\"\\\n	"}
-/
#guard_msgs in
#eval for (_, condition) in (Schema.of (CandidType.type (Sold «Ціна» × Sold «a.b» × Sold Known))).conditions do IO.println condition.key

-- Letters beyond ASCII are in the text as they are, and not in `«»`, as this version of Lean shows some of them.
def «є_мале» (n : Nat) : Bool := n < 10
inductive «Розмір» where
  | «малий» | «not small»
  deriving CandidType, DecidableEq
structure «Число» («розмір» : «Розмір») where
  «число» : Nat
  «dark red» : Nat
  ok : «є_мале» «число» ∧ «dark red» = 1 ∧ «розмір» = «Розмір».«малий» ∧ «розмір» ≠ .«not small»
  deriving CandidType
/--
info: And (Eq Bool (Tests.Changes.є_мале число) Bool.true) (And (Eq Nat «dark red» (1 : Nat)) (And (Eq Розмір $1 Розмір.малий) (Ne Розмір $1 Розмір.«not small»))), where $1 = малий
-/
#guard_msgs in
#eval for (_, condition) in (Schema.of (CandidType.type («Число» .«малий»))).conditions do IO.println condition.key

-- Of a condition that is long or deep Lean would show only a part. All of it counts.
open Lean Elab Term in
/-- A term with thousands of parts, and with the number deep inside the last one. -/
elab "long%" n:ident last:num : term => do
  let n ← elabTerm n (mkConst ``Nat)
  let long := (List.range 12).foldl (init := n) fun t _ => mkApp2 (mkConst ``Nat.max) t t
  let deep := (List.range 60).foldl (init := mkNatLit last.getNat) fun t _ => mkApp2 (mkConst ``Nat.max) n t
  return mkApp2 (mkConst ``Nat.max) long deep
structure NotOne where
  n : Nat
  other : n ≠ long% n 1000
  deriving CandidType
structure NotTwo where
  n : Nat
  other : n ≠ long% n 2000
  deriving CandidType
#guard !isPossible NotOne NotTwo

/-- The condition does not mention the number of columns, so another one does not make another condition. -/
structure Table (columns : Nat) where
  rows : Nat
  some : 0 < rows
  deriving CandidType
#guard isPossible (Table 3) (Table 4)
-- That of `Ticket` does mention its parameter, a type that has this number in its name.
#guard isPossible (Ticket (Table 3)) (Ticket (Table 3)) && !isPossible (Ticket (Table 3)) (Ticket (Table 4))

-- Two types can be the same to Candid, and have different conditions. If both are parts of one type, each keeps its own.
structure Box (α : Type) where
  content : α
  deriving CandidType, Repr
def areApart (F : Type → Type) [CandidType (F Nat)] [CandidType (F Even)] : Bool :=
  !isPossible (F Nat × F Nat) (F Nat × F Even) && !isPossible (F Nat × F Nat) (F Even × F Nat) && isPossible (F Nat × F Even) (F Nat × F Nat)
#guard areApart Box && areApart Array && areApart Option && areApart (String × ·) && areApart (Array <| Box ·) && areApart (Option <| Box ·)
structure Titled (most : Nat) where
  title : Note most
  deriving CandidType
#guard !isPossible (Titled 20 × Titled 20) (Titled 20 × Titled 10)
/-- They can also have different default values. -/
structure Player (level : Nat) where
  name : String
  level : Nat := level
  deriving CandidType, Repr
structure Name where
  name : String
  deriving CandidType, Repr
/-- info: Except.ok ({ name := "ann", level := 1 }, { name := "bob", level := 5 }) -/
#guard_msgs in
#eval (after (Name × Name) (⟨"ann"⟩, ⟨"bob"⟩) : Except String (Player 1 × Player 5))
-- Also if they differ in a parameter that has no text, or only in what Candid does not know of one.
structure Currency where
  code : String
  decimals : Nat
def usd : Currency := ⟨"USD", 2⟩
def btc : Currency := ⟨"BTC", 8⟩
structure Money (currency : Currency) where
  amount : Nat
  decimals : Nat := currency.decimals
  deriving CandidType, Repr
structure Amounts where
  amount : Nat
  deriving CandidType, Repr
/--
info: Except.ok ({ amount := 1, decimals := 2 }, { amount := 1, decimals := 8 })
-/
#guard_msgs in
#eval (after (Amounts × Amounts) (⟨1⟩, ⟨1⟩) : Except String (Money usd × Money btc))
structure Minutes where
  n : Nat
  deriving Repr
instance : CandidType Minutes := .via (·.n) fun n => .ok ⟨n⟩
instance : Inhabited Minutes := ⟨⟨1⟩⟩
structure Seconds where
  n : Nat
  deriving Repr
instance : CandidType Seconds := .via (·.n) fun n => .ok ⟨n⟩
instance : Inhabited Seconds := ⟨⟨60⟩⟩
structure Timer (α : Type) [Inhabited α] where
  amount : Nat
  every : α := default
  deriving CandidType, Repr
/--
info: Except.ok ({ amount := 1, every := { n := 60 } }, { amount := 1, every := { n := 1 } })
-/
#guard_msgs in
#eval (after (Amounts × Amounts) (⟨1⟩, ⟨1⟩) : Except String (Timer Seconds × Timer Minutes))
-- Also next to an argument that looks the same.
structure Board (α β : Type) [Inhabited β] where
  first : α
  second : Timer β
  deriving CandidType, Repr
structure Match where
  (first second : Amounts)
  deriving CandidType
/--
info: Except.ok ({ first := { amount := 1, every := { n := 60 } }, second := { amount := 2, every := { n := 60 } } },
 { first := { amount := 3, every := { n := 60 } }, second := { amount := 4, every := { n := 1 } } })
-/
#guard_msgs in
#eval (after (Match × Match) (⟨⟨1⟩, ⟨2⟩⟩, ⟨⟨3⟩, ⟨4⟩⟩) : Except String (Board (Timer Seconds) Seconds × Board (Timer Seconds) Minutes))
structure Post (currency : Currency) where
  title : Note currency.decimals
  deriving CandidType
#guard !isPossible (Post btc × Post btc) (Post btc × Post usd) && isPossible (Post btc × Post usd) (Post btc × Post usd)
-- A condition on what a method takes is none on the values that are there, neither on the reference nor on another one of the same type.
#guard isPossible (MethodRef .query (Box Nat → Nat) × Box Nat) (MethodRef .query (Box Even → Nat) × Box Nat)
#guard isPossible (ServiceRef (.service [("f", Signature.type .query (Box Nat → Nat))]) × Box Nat)
  (ServiceRef (.service [("f", Signature.type .query (Box Even → Nat))]) × Box Nat)
-- A reference can have a more general type, and none that says something else of the method, however it is called.
#guard isPossible (MethodRef .query (Nat → Nat)) (MethodRef .query (Nat → Int)) && !isPossible (MethodRef .query (Nat → Int)) (MethodRef .query (Nat → Nat))
#guard !isPossible (MethodRef .query (Nat → Nat)) (MethodRef .update (Nat → Nat)) && !isPossible (MethodRef .update (Nat → Nat)) (MethodRef .query (Nat → Nat))
abbrev Interface (σ : Type) [Signature σ] := ServiceRef (.service [("f", Signature.type .query σ)])
#guard isPossible (Interface (Nat → Nat)) (Interface (Nat → Int)) && !isPossible (Interface (Nat → Nat)) (Interface (String → Nat))

/-! ## What can be missing -/

/-- Two conversions of an `Option`, one of which refuses `none`. -/
structure Given where
  n : Nat
instance : CandidType Given := .via (condition := "given") (some ·.n) fun | some n => .ok ⟨n⟩ | none => .error "missing"
structure Digit where
  n? : Option Nat
  deriving Repr
instance : CandidType Digit := .via (condition := "a digit or nothing") (·.n?) fun n? => if n?.all (· < 10) then .ok ⟨n?⟩ else .error "too large"
/-- A box with a new field. -/
structure Boxes (α : Type) where
  content : Nat
  other : α
  deriving CandidType, Repr
#guard !isPossible (Box Nat) (Boxes Given)
/-- info: Except.ok { content := 5, other := { n? := none } } -/
#guard_msgs in
#eval (after (Box Nat) ⟨5⟩ : Except String (Boxes Digit))

/-- The same words about a number, and about what may be one. That the old values satisfy the first says nothing about the second. -/
structure Weight where
  n : Nat
instance : CandidType Weight := .via (condition := "allowed") (·.n) fun n => if n > 0 then .ok ⟨n⟩ else .error "nothing"
structure MaybeWeight where
  n? : Option Nat
instance : CandidType MaybeWeight := .via (condition := "allowed") (·.n?) fun n? => if n?.any (· < 5) then .ok ⟨n?⟩ else .error "too much"
#guard !isPossible Weight MaybeWeight && !isPossible (Box Weight) (Box MaybeWeight) && isPossible Weight (Option Weight) && !isPossible Nat (Option Weight)

/-- A default value is for a field that is missing. The values that are there still have to satisfy the condition. -/
structure Evens where
  content : Even := ⟨1⟩
  deriving CandidType
#guard !isPossible (Box Nat) Evens && isPossible (Box Even) Evens && isPossible Evens (Box Even)

/-- A default value that depends on another field is none for the old values. -/
structure Counter where
  content : Nat
  next : Nat := content + 1
  deriving CandidType
#guard !isPossible (Box Nat) Counter

/-! An old value does not become `none` either if the program has a default value that says something else: one that depends on another field, that a tactic
makes, or that the compiler has no code for. For an argument of a case each one but `none` is such a one. -/
namespace NotNone
structure Dependent where
  content : Nat
  next : Option Nat := some (content + 1)
  deriving CandidType
structure Tactic where
  content : Nat
  next : Option Nat := by exact some 1
  deriving CandidType
noncomputable def someday : Option Nat := some (Classical.choice ⟨1⟩)
structure WithoutCode where
  content : Nat
  next : Option Nat := someday
  deriving CandidType
structure Constant where
  content : Nat
  next : Option Nat := some 1
  deriving CandidType
/-- Its parents have none, or another one. -/
structure Parent where
  content : Nat
  next : Option Nat
  last : Option Nat := some 1
  deriving CandidType, Repr
structure Dependents extends Parent where
  next := some (content + 1)
  last := next
  deriving CandidType
structure Tactics extends Parent where
  next := by exact some 1
  last := by exact some 2
  deriving CandidType
structure Constants extends Parent where
  next := some 1
  deriving CandidType, Repr
/-- A default value of a grandparent that this one only inherits. -/
structure Grandchild extends Dependents where
  more : Option Nat
  deriving CandidType
namespace Old
structure Parent where
  content : Nat
  deriving CandidType
structure Child where
  toParent : Parent
  deriving CandidType
structure Grandchild where
  toDependents : Child
  deriving CandidType
end Old
inductive Case (α : Type) where
  | one (content : α)
  deriving CandidType
inductive Case.None where
  | one (content : Nat) (next : Option Nat := none)
  deriving CandidType
inductive Case.Constant where
  | one (content : Nat) (next : Option Nat := some 1)
  deriving CandidType
inductive Case.Tactic where
  | one (content : Nat) (next : Option Nat := by exact some 1)
  deriving CandidType
abbrev Later := Option Nat
inductive Case.Abbreviation where
  | one (content : Nat) (next : Later := some 1)
  deriving CandidType
inductive Case.Dependent where
  | one (content : Nat) (next : Option Nat := some content)
  deriving CandidType
inductive Case.GivenUp where
  | one (content : Nat) (next : Reserved := .mk) (last : Unit := ())
  deriving CandidType
#guard isPossible (Box Nat) Constant && !isPossible (Box Nat) Tactic && !isPossible (Box Nat) WithoutCode
#guard isPossible (Case Nat) Case.None && isPossible (Case Nat) Case.GivenUp && !isPossible (Case Nat) Case.Constant
#guard !isPossible (Case Nat) Case.Tactic && !isPossible (Case Nat) Case.Abbreviation && !isPossible (Case Nat) Case.Dependent
/-- info: `next` is a new field, which the values that are there do not have. They cannot have `none` there, because of a condition or a default value. In a structure, a default value that neither depends on other fields nor is made by a tactic will do -/
#guard_msgs in
#eval why (Box Nat) Dependent
/-- info: `toParent.last` is a new field, which the values that are there do not have. They cannot have `none` there, because of a condition or a default value. In a structure, a default value that neither depends on other fields nor is made by a tactic will do; `toParent.next` is a new field, which the values that are there do not have. They cannot have `none` there, because of a condition or a default value. In a structure, a default value that neither depends on other fields nor is made by a tactic will do -/
#guard_msgs in
#eval why Old.Child Dependents
/-- info: `toParent.last` is a new field, which the values that are there do not have. They cannot have `none` there, because of a condition or a default value. In a structure, a default value that neither depends on other fields nor is made by a tactic will do; `toParent.next` is a new field, which the values that are there do not have. They cannot have `none` there, because of a condition or a default value. In a structure, a default value that neither depends on other fields nor is made by a tactic will do -/
#guard_msgs in
#eval why Old.Child Tactics
/-- info: `toDependents.toParent.last` is a new field, which the values that are there do not have. They cannot have `none` there, because of a condition or a default value. In a structure, a default value that neither depends on other fields nor is made by a tactic will do; `toDependents.toParent.next` is a new field, which the values that are there do not have. They cannot have `none` there, because of a condition or a default value. In a structure, a default value that neither depends on other fields nor is made by a tactic will do -/
#guard_msgs in
#eval why Old.Grandchild Grandchild
/-- info: Except.ok { toParent := { content := 7, next := some 1, last := some 1 } } -/
#guard_msgs in
#eval (after Old.Child ⟨⟨7⟩⟩ : Except String Constants)
-- A clause says what they get.
#guard ((after (Box Nat) ⟨7⟩ [{ Old := Box Nat, convert := fun old => { content := old.content } }] : Except String Dependent).map (·.next)).toOption ==
  some (some 8)
/-! A type can be an option only by a definition or an instance. -/
def Hidden := Option Nat
instance : CandidType Hidden := inferInstanceAs (CandidType (Option Nat))
inductive Case.ByDefinition where
  | one (content : Nat) (next : Hidden := some (1 : Nat))
  deriving CandidType
inductive Case.ByInstance where
  | one (content : Nat) (next : Digit := ⟨some 1⟩)
  deriving CandidType
inductive Case.WithoutDefault where
  | one (content : Nat) (next : Hidden) (last : Digit)
  deriving CandidType
#guard !isPossible (Case Nat) Case.ByDefinition && !isPossible (Case Nat) Case.ByInstance && isPossible (Case Nat) Case.WithoutDefault
/-! The default value of an argument can be `none` in other words. If it takes too long to find that out, it counts as another one. -/
def nothing : Option Nat := none
inductive Case.InOtherWords where
  | one (content : Nat) (next : Option Nat := default) (last : Option Nat := nothing)
  deriving CandidType
inductive Case.Dear where
  | one (content : Nat) (next : Option Nat := if (List.range 3000).foldl (· + ·) 0 = 5 then none else some 1)
  deriving CandidType
def sum : Nat → Nat → Nat
  | 0, n => n
  | levels + 1, n => sum levels (2 * n) + sum levels (2 * n + 1)
set_option maxHeartbeats 2000 in -- This one takes all of them, and there have to be some for the last argument.
inductive Case.Dearer where
  | one (content : Nat) (next : Option Nat := if sum 22 1 = 5 then none else some 1) (last : Option Nat)
  deriving CandidType
#guard isPossible (Case Nat) Case.InOtherWords && !isPossible (Case Nat) Case.Dear && !isPossible (Case Nat) Case.Dearer
/-- Of these types there is only one value. So nobody has to say which one the default value is. -/
structure GivenUp where
  content : Nat
  next : Reserved := by exact .mk
  last : Unit := (fun _ => ()) content
  deriving CandidType
#guard isPossible (Box Nat) GivenUp
/-- A tactic makes a parameter that has the name of a field, and not the field. -/
structure Named (next : Nat := by exact 1) where
  content : Nat
  next : Option Nat
  deriving CandidType
#guard isPossible (Box Nat) (Named 2)
/-- The field has a default value in only one of two types. -/
structure Plain where
  content : Nat
  next : Option Nat
  deriving CandidType
/-- info: a clause `from (old : …)` has a type with the same fields, but without the default value that `next` had. It has to be the type that they had. If it is for the values of another version, add one for these -/
#guard_msgs in
#eval why Dependent Nat [{ Old := Plain, convert := (·.content) }]
/-- info: a clause `from (old : …)` has a type with the same fields, but with a default value of `next`, for which they had none. It has to be the type that they had. If it is for the values of another version, add one for these -/
#guard_msgs in
#eval why Plain Nat [{ Old := Dependent, convert := (·.content) }]
end NotNone

/-! The type of a parent's field can have no instance where a structure gives the field another default value. -/
namespace WithoutInstance
structure Handle where
  n : Nat
/-- The instance is written by hand, without the field. -/
structure Named where
  name : String
  handle : Handle := ⟨0⟩
instance : CandidType Named := .via (·.name) fun name => .ok { name }
structure Person extends Named where
  handle := ⟨1⟩
  deriving CandidType
structure Fee where
  amount : Nat
namespace Inside
/-- Nobody else knows this one. -/
scoped instance : CandidType Fee := .via (·.amount) fun n => .ok ⟨n⟩
structure Priced where
  owner : Nat
  fee : Fee := ⟨1⟩
  deriving CandidType
end Inside
structure Order extends Inside.Priced where
  fee := ⟨2⟩
  deriving CandidType
/-- Here it is the type itself that has none yet. -/
structure Labelled (α : Type) where
  name : String
  next : Option α
  deriving CandidType
structure Node extends Labelled Node where
  next := none
  deriving CandidType
namespace Old
structure Priced where
  owner : Nat
  deriving CandidType
structure Order where
  toPriced : Priced
  deriving CandidType
structure Labelled where
  name : String
  deriving CandidType
structure Node where
  toLabelled : Labelled
  deriving CandidType
end Old
-- An old value does not get the default value of the parent instead of the other one.
#guard isPossible Old.Priced Inside.Priced && !isPossible Old.Order Order && isPossible Old.Node Node
end WithoutInstance

/-- A default value can come from a parent. (This one shares a field with the other parent, so the constructor has its fields one by one.) -/
structure Dated where
  content : Nat
  day : Nat := 1
structure Undated extends Box Nat
  deriving CandidType
structure DatedBox extends Box Nat, Dated
  deriving CandidType, Repr
/-- info: Except.ok { toBox := { content := 5 }, day := 1 } -/
#guard_msgs in
#eval (after Undated { content := 5 } : Except String DatedBox)

/-- A parent is a field that is called after it. So the copy of an old type has to say what it was, if the parent has another name there. -/
structure Box' where
  content : Nat
  deriving CandidType
structure Undated' extends Box'
  deriving CandidType
structure Undated'' extends toBox : Box'
  deriving CandidType
#guard !isPossible Undated Undated' && isPossible Undated Undated''

/-- The structure can have another default value for a field of a parent, also for one of a parent of that. -/
structure Ranked (α : Type) where
  name : α
  level : Nat := 1
  rank : Option Nat := some 7
  deriving CandidType, Repr
structure Member (first : Nat) (α : Type) extends Ranked α where
  level := first
  rank := none
  deriving CandidType, Repr
structure Admin (α : Type) extends Member 5 α where
  level := 9
  deriving CandidType, Repr
/-- Here the default value depends on another field, so an old value cannot get it. -/
structure Owner extends Ranked Nat where
  level := name + 1
  deriving CandidType
namespace Old
structure Ranked (α : Type) where
  name : α
  deriving CandidType, Repr
structure Member (α : Type) extends Ranked α
  deriving CandidType, Repr
structure Admin (α : Type) extends Member α
  deriving CandidType, Repr
structure Owner extends Ranked Nat
  deriving CandidType
end Old
/--
info: Except.ok ({ name := "a", level := 1, rank := some 7 },
 { toRanked := { name := "b", level := 4, rank := none } },
 { toMember := { toRanked := { name := "c", level := 9, rank := none } } })
-/
#guard_msgs in
#eval (after (Old.Ranked String × Old.Member String × Old.Admin String) ({ name := "a" }, { name := "b" }, { name := "c" }) :
  Except String (Ranked String × Member 4 String × Admin String))
/--
info: `toRanked.level` is a new field, which the values that are there do not have. It needs an `Option` as its type or, in a structure, a default value that neither depends on other fields nor is made by a tactic
-/
#guard_msgs in
#eval why Old.Owner Owner
/-- It can also give a proof to its parent, which is no field in Candid. -/
structure Limited (most : Nat) where
  name : String
  content : Nat
  small : most ≤ 100
  deriving CandidType
structure Five extends Limited 5 where
  content := 4
  small := Nat.le_of_ble_eq_true rfl
  deriving CandidType
structure Six extends Limited 6 where
  content := 4
  small := by decide
  deriving CandidType
namespace Old
structure Limited (most : Nat) where
  name : String
  small : most ≤ 100
  deriving CandidType
structure Five extends Limited 5
  deriving CandidType
structure Six extends Limited 6
  deriving CandidType
end Old
#guard ((after (Old.Five × Old.Six) ({ name := "a", small := by decide }, { name := "b", small := by decide }) : Except String (Five × Six)).map
  fun (a, b) => (a.content, b.content)).toOption == some (4, 4)
-- Two structures give the same parent different default values.
#guard ((after (Old.Member Nat × Old.Member Nat) ({ name := 1 }, { name := 2 }) : Except String (Member 4 Nat × Member 5 Nat)).map fun (a, b) => (a.level, b.level)).toOption ==
  some (4, 5)
/-- What Candid knows of this parent has a field of the same name, but not of the same type. So the default value for it is not one for that. -/
structure Heading where
  level : Nat
  deriving Repr
structure Heading.Text where
  level : String := "none"
  deriving CandidType
instance : CandidType Heading := .via (fun h => ({ level := toString h.level } : Heading.Text)) fun t => .ok ⟨t.level.length⟩
structure Chapter extends Heading where
  level := 5
  deriving CandidType, Repr
namespace Old
structure Heading where
  deriving CandidType
structure Chapter where
  toHeading : Heading
  deriving CandidType
end Old
/--
info: Except.ok { toHeading := { level := 4 } }
-/
#guard_msgs in
#eval (after Old.Chapter ⟨{}⟩ : Except String Chapter)
/-- The same if the type is the same as well: here the length is one in meters, and to Candid it is one in centimeters. -/
structure Extent where
  length : Nat := 1
  deriving Repr
structure Extent.Centimeters where
  length : Nat := 300
  deriving CandidType, Repr
instance : CandidType Extent := .via (fun e => ({ length := e.length * 100 } : Extent.Centimeters)) fun c => .ok ⟨c.length / 100⟩
structure Rope extends Extent where
  length := 5
  deriving CandidType, Repr
structure Wire extends Rope where
  length := 7
  deriving CandidType, Repr
/-- Its parent has the Candid type of the other one, and gets the same number, but this is for centimeters. -/
structure Thread extends Extent.Centimeters where
  length := 5
  deriving CandidType, Repr
namespace Old
structure Extent where
  deriving CandidType
structure Rope where
  toExtent : Extent
  deriving CandidType
structure Wire where
  toRope : Rope
  deriving CandidType
structure Thread where
  toCentimeters : Extent
  deriving CandidType
end Old
/--
info: Except.ok ({ toExtent := { length := 3 } }, { toRope := { toExtent := { length := 3 } } })
-/
#guard_msgs in
#eval (after (Old.Rope × Old.Wire) (⟨{}⟩, ⟨⟨{}⟩⟩) : Except String (Rope × Wire))
/--
info: Except.ok ({ toExtent := { length := 3 } }, { toCentimeters := { length := 5 } })
-/
#guard_msgs in
#eval (after (Old.Rope × Old.Thread) (⟨{}⟩, ⟨{}⟩) : Except String (Rope × Thread))
/--
info: Except.ok ({ toCentimeters := { length := 5 } }, { toExtent := { length := 3 } })
-/
#guard_msgs in
#eval (after (Old.Thread × Old.Rope) (⟨{}⟩, ⟨{}⟩) : Except String (Thread × Rope))
-- To Candid these are still the types that they were.
#guard (internAll [CandidType.type (Ranked String), CandidType.type (Member 5 String), CandidType.type (Admin String)]).1.entries.size == 4

/-- A type with two instances, as if two modules had derived one each. The structure `Priced` has the first one for its fields, and `Order`, which extends it,
has the last one for their default values. These count all the same. -/
structure Fee where
  amount : Nat
  deriving Repr
namespace FirstModule
deriving instance CandidType for Fee
structure Priced where
  owner : Nat
  fee : Fee := ⟨1⟩
  tip : Fee
  discount : Option Fee := none
  deriving CandidType, Repr
end FirstModule
namespace SecondModule
deriving instance CandidType for Fee
end SecondModule
structure Order extends FirstModule.Priced where
  fee := ⟨2⟩
  tip := ⟨3⟩
  discount := some ⟨4⟩
  deriving CandidType, Repr
/-- Here the last instance makes another Candid type of a `Fee`. So `Priced` cannot read the new default values, and an old value cannot get them. For the
other field it still has its own. -/
structure Refund extends FirstModule.Priced where
  tip := ⟨3⟩
  discount := some ⟨4⟩
instance inWords : CandidType Fee := .via (condition := "a number") (toString ·.amount) fun text => match text.toNat? with
  | some n => .ok ⟨n⟩
  | none => .error "no number"
deriving instance CandidType for Refund
namespace Old
structure Priced where
  owner : Nat
  deriving CandidType
structure Order where
  toPriced : Priced
  deriving CandidType
end Old
/--
info: Except.ok { toPriced := { owner := 7,
                fee := { amount := 2 },
                tip := { amount := 3 },
                discount := some { amount := 4 } } }
-/
#guard_msgs in
#eval (after Old.Order ⟨⟨7⟩⟩ : Except String Order)
/-- info: `toPriced.tip` is a new field, which the values that are there do not have. It needs an `Option` as its type or, in a structure, a default value that neither depends on other fields nor is made by a tactic; `toPriced.discount` is a new field, which the values that are there do not have. They cannot have `none` there, because of a condition or a default value. In a structure, a default value that neither depends on other fields nor is made by a tactic will do -/
#guard_msgs in
#eval why Old.Order Refund

/-- A default value that the compiler can make no code for counts as none. -/
noncomputable def someday : Nat := Classical.choice ⟨1⟩
structure Planned where
  content : Nat
  day : Nat := someday
  deriving CandidType
#guard !isPossible (Box Nat) Planned && (encodeCandid ({ content := 1, day := 2 } : Planned)).size > 0

/-! ## Clauses -/

/-- info: Except.ok { half := 3 } -/
#guard_msgs in
#eval (after Nat 7 [{ Old := Nat, convert := fun n => ⟨n / 2⟩ }] : Except String Even)

-- A clause has to have exactly the type that the values had, or it would be for no value at all.
namespace Almost
structure Span where
  first : Nat
  last : Nat
  ordered : last ≥ first
  deriving CandidType
end Almost
/-- info: a clause `from (old : …)` has a type with the same fields, but with a condition that they did not have: last ≥ first (exactly: "GE.ge Nat last first"; they were checked for: "LE.le Nat first last"). It has to be the type that they had. If it is for the values of another version, add one for these. If the proofs of that type cannot be written any more, upgrade to a version without them first -/
#guard_msgs in
#eval why Span Nat [{ Old := Almost.Span, convert := (·.last) }]
/-- info: a clause `from (old : …)` has a type with the same fields, but without the condition that they had: first ≤ last. It has to be the type that they had. If it is for the values of another version, add one for these. If the proofs of that type cannot be written any more, upgrade to a version without them first -/
#guard_msgs in
#eval why Span Nat [{ Old := Free.Span, convert := (·.last) }]

-- The same fields or conditions in another order are the same type, and it makes no difference whether two types with the same fields have become one.
namespace Turned
structure Status where
  isActive : Option Bool
  deriving CandidType
structure Stay where
  last : Nat
  first : Nat
  before : Option Nat
  after : Option Nat := some 1
  status : Status
  earlier : Status
  short : last < first + 10
  ordered : first ≤ last
  deriving CandidType
end Turned
structure Active where
  isActive : Option Bool
  deriving CandidType
structure Stay where
  first : Nat
  last : Nat
  status : Turned.Status
  earlier : Active
  ordered : first ≤ last
  short : last < first + 10
  after : Option Nat := some 1
  before : Option Nat
  deriving CandidType
def stay : Stay := { first := 3, last := 7, status := ⟨none⟩, earlier := ⟨none⟩, ordered := by decide, short := by decide, before := none }
/-- What is read if the clause is for no value, although it could have been for all. -/
structure Days where
  first : Nat
  last : Nat
  status : Active
  earlier : Active
  before : Option Nat
  after : Option Nat
  days : Nat := 0
  deriving CandidType
/--
info: Except.ok 4
-/
#guard_msgs in
#eval (·.days) <$> (after Stay stay [{ Old := Turned.Stay, convert := fun old =>
  { first := old.first, last := old.last, status := ⟨none⟩, earlier := ⟨none⟩, before := none, after := none, days := old.last - old.first } }] :
  Except String Days)

/-- An item, and one with another default value. -/
structure Item where
  count : Nat := 0
  deriving CandidType, Repr
namespace Almost
structure Item where
  count : Nat := 1
  deriving CandidType
end Almost
-- The values could stay without the clause. So nobody would see that it is for none.
/-- info: a clause `from (old : …)` has a type with the same fields, but with another default value of `count`. It has to be the type that they had. If it is for the values of another version, add one for these -/
#guard_msgs in
#eval why Item (Option Item) [{ Old := Almost.Item, convert := fun old => some { count := old.count + 1 } }]
-- That a map has no key twice is a condition as well, but nobody has written a proof of it that could be left out.
/-- info: a clause `from (old : …)` has a type with the same fields, but with another default value of `count`. It has to be the type that they had. If it is for the values of another version, add one for these -/
#guard_msgs in
#eval why (Std.HashMap Nat Item) Nat [{ Old := Std.HashMap Nat Almost.Item, convert := (·.size) }]
-- With one for these beside it, both can stay.
/-- info: Except.ok (some 7) -/
#guard_msgs in
#eval (after Item { count := 5 } [{ Old := Almost.Item, convert := fun old => some { count := old.count + 1 } },
  { Old := Item, convert := fun old => some { count := old.count + 2 } }] : Except String (Option Item)).map (·.map (·.count))

-- One with other types of the fields is no mistake: it can be for the values of another version, which this canister never had.
namespace Other
structure Span where
  first : Int32
  last : Int32
  deriving CandidType
end Other
/-- info: Except.ok { first := 3, last := 10 } -/
#guard_msgs in
#eval (after Span week [{ Old := Other.Span, convert := fun old => ⟨old.first.toNatClampNeg, old.last.toNatClampNeg⟩ }] : Except String Free.Span)

-- What a message says of the clauses that there are.
/--
info: "the value was record { first : nat; last : nat } and is nat now. They have the type record { first : nat; last : nat }. A clause `from (old : T) => …` after the declaration, where T is the type that they had, says how to make a new value of such a one. Those that there are have other types: record { first : int32; last : int32 }"
-/
#guard_msgs in
#eval refusal Span Nat [{ Old := Other.Span, convert := (·.last.toNatClampNeg) }]

/-! ## Versions, one after the other -/

/-- A map, of which only the values are of interest here. -/
structure Values where
  generations : Array Generation := #[]
  values : Array ByteArray := #[]

/-- What a version reads whose values have the type `α`, and what it is told about them. -/
def Values.start (m : Values) (α : Type) [CandidType α] (former : List (Former α) := []) : Except String (Stored.Opened α × Array α) := do
  let used := m.generations.mapIdx fun i _ => m.values.any (Stored.generationOf · == some i)
  let (opened, _) ← openAs α m.generations former used
  return (opened, ← m.values.mapM fun bytes => (opened.stored.read bytes).mapError toString)

/-- What the version leaves if it writes these values, some in the place of others. -/
def Values.next (m : Values) (α : Type) [CandidType α] (new : List (Nat × α)) (former : List (Former α) := []) : Except String Values := do
  let ({ stored, generations, .. }, _) ← m.start α former
  let write (values : Array ByteArray) : Nat × α → Array ByteArray := fun (i, a) =>
    if i < values.size then values.set! i (stored.write a) else values.push (stored.write a)
  return { generations := if new.isEmpty then generations else noted generations, values := new.foldl write m.values }

/-- What the version reads, and what is said about it. -/
def Values.show (m : Values) (α : Type) [CandidType α] [Repr α] (former : List (Former α) := []) : IO Unit := match m.start α former with
  | .ok ({ again, .. }, values) => IO.println s!"{repr values}{match again with | .no => "" | .back => ", as they were" | .new _ => ", and the type is back"}"
  | .error e => IO.println s!"refused: {e}"

/-- Prices, later with a currency, and in the end without it again, and all of them higher. -/
structure Sum where
  amount : Nat
  currency : String := "USD"
  deriving CandidType, Repr
def dollars : Former Sum := { Old := Nat, convert := fun n => { amount := n } }
def raised : Former Nat := { Old := Sum, convert := (·.amount + 1) }
def prices : Except String Values := (({} : Values).next Nat [(0, 3), (1, 2)])
/-- With the second version, which has written the second price again, or both, or nothing. -/
def priced (again : List Nat) : Except String Values := do (← prices).next Sum (again.map fun i => (i, { amount := i + 3 })) [dollars]
def Values.shows (m : Except String Values) (α : Type) [CandidType α] [Repr α] (former : List (Former α) := []) : IO Unit := do (← IO.ofExcept m).show α former
/--
info: #[{ amount := 3, currency := "USD" }, { amount := 4, currency := "USD" }]
-/
#guard_msgs in
#eval Values.shows (priced [1]) Sum [dollars]
-- Without the clause nobody knows any more what the first one means.
/--
info: refused: an earlier version had a clause `from (old : …) => …` for them, which is needed for as long as they are there. They have the type nat. A clause `from (old : T) => …` after the declaration, where T is the type that they had, says how to make a new value of such a one
-/
#guard_msgs in
#eval Values.shows (priced [1]) Sum
-- A clause says what the old values are in this version. So a default value that it leaves out is the one of now, for the first price, which nobody has
-- written again, and not the one that the clause of the second version gave it. What shall stay has to be in the clause.
structure InEuros where
  amount : Nat
  currency : String := "EUR"
  deriving CandidType, Repr
/--
info: #[{ amount := 3, currency := "EUR" }, { amount := 4, currency := "USD" }]
-/
#guard_msgs in
#eval Values.shows (priced [1]) InEuros [{ Old := Nat, convert := fun n => { amount := n } }]
/--
info: #[{ amount := 3, currency := "USD" }, { amount := 4, currency := "USD" }]
-/
#guard_msgs in
#eval Values.shows (priced [1]) InEuros [{ Old := Nat, convert := fun n => { amount := n, currency := "USD" } }]
-- The first price is still there as it was written. For the second version it was the one that its clause has made of it, and nobody knows that any more.
/--
info: refused: by a clause `from (old : …) => …` they have become others since then, and now values have their type again. So it is not clear what they are. They have the type nat. If the old version reads all values as they should be, let it write all of them again first: what it has no place for is lost then. Otherwise, for instance if it was a mistake, make the type another one, with one more field, which can be a `Reserved` one, or with a structure around it. Then a clause can say what they are
-/
#guard_msgs in
#eval Values.shows (priced [1]) Nat [raised]
/--
info: refused: by a clause `from (old : …) => …` they have become others since then, and now values have their type again. So it is not clear what they are. They have the type nat. If the old version reads all values as they should be, let it write all of them again first: what it has no place for is lost then. Otherwise, for instance if it was a mistake, make the type another one, with one more field, which can be a `Reserved` one, or with a structure around it. Then a clause can say what they are. Or, if this version is one of that time again, leave out the clauses for types since then: nothing is left of what was written since, so they are what they were
-/
#guard_msgs in
#eval Values.shows (priced []) Nat [raised]
/--
info: #[4, 5], and the type is back
-/
#guard_msgs in
#eval Values.shows (priced [0, 1]) Nat [raised]
-- If the second version was a mistake and has written nothing, the first one can come back. Otherwise it would not know what to do with that.
/--
info: #[3, 2], as they were
-/
#guard_msgs in
#eval Values.shows (priced []) Nat
-- With a clause for that, the first price would still be in the way, as above. So the message says at once what does help.
/--
info: refused: the value was record { currency : text; amount : nat } and is nat now. They have the type record { currency : text; amount : nat }. Other values have the type that values have now, or count as values of it. So make the type another one, with one more field, which can be a `Reserved` one, or with a structure around it. Then a clause `from (old : T) => …` for each of the two types says how to make a new value of such a one
-/
#guard_msgs in
#eval Values.shows (priced [1]) Nat
structure Dollars where
  dollars : Nat
  deriving CandidType, Repr
/-- info: #[{ dollars := 3 }, { dollars := 4 }] -/
#guard_msgs in
#eval Values.shows (priced [1]) Dollars [{ Old := Nat, convert := (⟨·⟩) }, { Old := Sum, convert := (⟨·.amount⟩) }]

-- What a mistake has given up is there again, also in values that are older than the version before it. They would have lost it if the types were just
-- compared one after the other.
structure Contact where
  name : String
  email : String
  deriving CandidType, Repr
namespace WithOption
structure Contact where
  name : String
  email : Option String
  deriving CandidType, Repr
end WithOption
namespace WithoutEmail
structure Contact where
  name : String
  email : Reserved
  deriving CandidType, Repr
end WithoutEmail
def contacts (later : List (Nat × WithoutEmail.Contact)) : Except String Values := do
  let first ← ({} : Values).next Contact [(0, ⟨"ann", "ann@example.org"⟩), (1, ⟨"bob", "bob@example.org"⟩)]
  let second ← first.next WithOption.Contact []
  second.next WithoutEmail.Contact later
/--
info: #[{ name := "ann", email := some "ann@example.org" }, { name := "bob", email := some "bob@example.org" }], as they were
-/
#guard_msgs in
#eval Values.shows (contacts []) WithOption.Contact
/--
info: refused: a version since then has given up `email` (`Reserved`), and now there is a place for it again. So it is not clear whether that is for the same. They have the type record { name : text; email : text }. A clause `from (old : T) => …` after the declaration, where T is the type that they had, says how to make a new value of such a one
-/
#guard_msgs in
#eval Values.shows (contacts [(1, ⟨"bob", .mk⟩)]) WithOption.Contact

/-- Here the third version has the first type again, and has added 100 to each amount that was there. -/
structure Noted where
  amount : Nat
  note : Option String
  deriving CandidType, Repr
def withBonus : Former Amounts := { Old := Noted, convert := fun old => ⟨old.amount + 100⟩ }
def twice (again : List (Nat × Amounts)) : Except String Values := do
  let first ← ({} : Values).next Amounts [(0, ⟨3⟩)]
  let second ← first.next Noted []
  second.next Amounts again [withBonus]
def withCurrency : Former Sum := { Old := Amounts, convert := fun old => { amount := old.amount } }
def withCurrencyAndBonus : Former Sum := { Old := Noted, convert := fun old => { amount := old.amount + 100 } }
/-- info: #[{ amount := 103 }, { amount := 200 }] -/
#guard_msgs in
#eval Values.shows (twice [(1, ⟨200⟩)]) Amounts [withBonus]
-- A clause for that type cannot tell the amounts of the first version from those of the third one, which have the bonus already.
/--
info: refused: by a clause `from (old : …) => …` they have become others since then, which had their type again. So it is not clear for which of the two a clause for this type is. They have the type record { amount : nat }. If the old version reads all values as they should be, let it write all of them again first: what it has no place for is lost then. Otherwise let a version in between do so, one that reads all of them as they should be and has no clause for this type
-/
#guard_msgs in
#eval Values.shows (twice [(1, ⟨200⟩)]) Sum [withCurrency, withCurrencyAndBonus]
-- If the bonus of 100 was a mistake, the third version would write it. But one with its type and the right clause reads all amounts as they should be.
/-- info: #[{ amount := 13 }, { amount := 200 }] -/
#guard_msgs in
#eval Values.shows (twice [(1, ⟨200⟩)]) Amounts [{ Old := Noted, convert := fun old => ⟨old.amount + 10⟩ }]
-- Without it, all are read as before.
/-- info: #[{ amount := 103, currency := "USD" }, { amount := 200, currency := "USD" }] -/
#guard_msgs in
#eval Values.shows (twice [(1, ⟨200⟩)]) Sum [withCurrencyAndBonus]
-- If the third version has written all of them again, there is nothing to tell apart any more.
/-- info: #[{ amount := 103, currency := "USD" }, { amount := 200, currency := "USD" }] -/
#guard_msgs in
#eval Values.shows (twice [(0, ⟨103⟩), (1, ⟨200⟩)]) Sum [withCurrency]
-- No value may have the second type any more, and it still needs a clause: the one of the first version has become another one with it.
def written : Except String Values := do (← twice [(1, ⟨200⟩)]).next Amounts [(1, ⟨201⟩)] [withBonus]
/-- info: refused: an earlier version had a clause `from (old : …) => …` for them, which is needed for as long as they are there. They have the type record { amount : nat }, and since an upgrade they count as values of the type record { note : opt text; amount : nat }. A clause `from (old : T) => …` after the declaration, where T is the second one of these types, says how to make a new value of such a one -/
#guard_msgs in
#eval Values.shows written Amounts
/-- info: #[{ amount := 103 }, { amount := 201 }] -/
#guard_msgs in
#eval Values.shows written Amounts [withBonus]

-- A canister can go from the first version to the third one. If that has a clause for values of the second one, nothing says that it is for those of the first
-- one as well, which would have been others in between.
/-- info: refused: a clause `from (old : …) => …` is for values of the type record { note : opt text; amount : nat }. They would have had it if a version with that type had been in between. So it is not clear whether they need a clause as well. They have the type record { amount : nat }. A clause `from (old : T) => …` after the declaration, where T is the type that they had, says how to make a new value of such a one -/
#guard_msgs in
#eval Values.shows (({} : Values).next Amounts [(0, ⟨3⟩)]) Sum [{ Old := Noted, convert := fun old => { amount := old.amount + 100 } }]
/-- info: #[{ amount := 103, currency := "USD" }] -/
#guard_msgs in
#eval Values.shows (({} : Values).next Amounts [(0, ⟨3⟩)]) Sum [{ Old := Noted, convert := fun old => { amount := old.amount + 100 } },
  { Old := Amounts, convert := fun old => { amount := old.amount + 100 } }]
-- Also if it comes later: here a version without it could start.
/-- info: refused: a clause `from (old : …) => …` is for values of the type record { note : opt text; amount : nat }. They would have had it if a version with that type had been in between. So it is not clear whether they need a clause as well. They have the type record { amount : nat }. A clause `from (old : T) => …` after the declaration, where T is the type that they had, says how to make a new value of such a one -/
#guard_msgs in
#eval Values.shows (do (← ({} : Values).next Amounts [(0, ⟨3⟩)]).next Sum [(1, { amount := 4 })]) Sum
  [{ Old := Noted, convert := fun old => { amount := old.amount + 100 } }]
-- The same if values had that type before these. The second version has only given the amount a default value here, but that makes it another type. The author
-- of the third one has a clause for the first one, and may not know this.
namespace WithDefault
structure Amounts where
  amount : Nat := 1
  deriving CandidType, Repr
end WithDefault
def withDefault : Except String Values := do (← ({} : Values).next Amounts [(0, ⟨3⟩)]).next WithDefault.Amounts [(1, { amount := 4 })]
def doubled : Former Sum := { Old := Amounts, convert := fun old => { amount := old.amount * 2 } }
/-- info: refused: a clause `from (old : …)` has a type with the same fields, but without the default value that `amount` had. It has to be the type that they had. If it is for the values of another version, add one for these. They have the type record { amount : nat } -/
#guard_msgs in
#eval Values.shows withDefault Sum [doubled]
/-- info: #[{ amount := 6, currency := "USD" }, { amount := 8, currency := "USD" }] -/
#guard_msgs in
#eval Values.shows withDefault Sum [doubled, { Old := WithDefault.Amounts, convert := fun old => { amount := old.amount * 2 } }]
-- The two types look the same. So where both are in a message, it also says what is different.
def fromDefault : Former Sum := { Old := WithDefault.Amounts, convert := fun old => { amount := old.amount * 2 } }
/-- info: refused: an earlier version had a clause `from (old : …) => …` for them, which is needed for as long as they are there. They have the type record { amount : nat }. A clause `from (old : T) => …` after the declaration, where T is the type that they had, says how to make a new value of such a one. Those that there are have other types: record { amount : nat }, with a default value of `amount`, for which they had none -/
#guard_msgs in
#eval Values.shows (do (← withDefault).next Sum [(2, { amount := 5 })] [doubled, fromDefault]) Sum [fromDefault]
/-- info: refused: the value was record { amount : nat } and is nat now. They have the type record { amount : nat }, and since an upgrade they count as values of the type record { amount : nat }, with a default value of `amount`, for which they had none. A clause `from (old : T) => …` after the declaration, where T is the second one of these types, says how to make a new value of such a one -/
#guard_msgs in
#eval Values.shows (do (← ({} : Values).next Amounts [(0, ⟨3⟩)]).next WithDefault.Amounts []) Nat
/-- info: (some [record { amount : nat }, with a default value of `amount`, for which they had none]) -/
#guard_msgs in
#eval IO.println s!"{(do return (← openAs Sum (noted (← openAs Amounts #[]).1.generations) [doubled, fromDefault]).1.unused : Except String (List String)).toOption}"
-- And they can look the same because a message does not show all of a type. Then it shows more than usual.
abbrev Nested (α : Type) := Array (Array (Array (Array α)))
/-- info: refused: the value was vec vec vec … and is nat now. They have the type vec vec vec vec nat, and since an upgrade they count as values of the type vec vec vec vec int. A clause `from (old : T) => …` after the declaration, where T is the second one of these types, says how to make a new value of such a one -/
#guard_msgs in
#eval Values.shows (do (← ({} : Values).next (Nested Nat) [(0, #[])]).next (Nested Int) []) Nat
/-- info: refused: the value was vec vec vec … and is nat now. They have the type vec vec vec vec int. A clause `from (old : T) => …` after the declaration, where T is the type that they had, says how to make a new value of such a one. Those that there are have other types: vec vec vec vec nat -/
#guard_msgs in
#eval Values.shows (({} : Values).next (Nested Int) [(0, #[])]) Nat [{ Old := Nested Nat, convert := (·.size) }]
-- Here the type of the clause looks like the first one of the two in the message, and then like the second one.
namespace Alike
structure First (α : Type) where
  content : Array (Array (Array α))
  deriving CandidType
structure Second (α : Type) where
  content : Array (Array (Array α))
  mark : Option String
  deriving CandidType
def values : Except String Values := do (← ({} : Values).next (First Nat) [(0, ⟨#[]⟩)]).next (Second Nat) []
/-- info: refused: the value was record { content : vec vec …; mark : opt text } and is nat now. They have the type record { content : vec vec vec nat }, and since an upgrade they count as values of the type record { content : vec vec …; mark : opt text }. A clause `from (old : T) => …` after the declaration, where T is the second one of these types, says how to make a new value of such a one. Those that there are have other types: record { content : vec vec vec text } -/
#guard_msgs in
#eval Values.shows values Nat [{ Old := First String, convert := (·.content.size) }]
/-- info: refused: the value was record { content : vec vec …; mark : opt text } and is nat now. They have the type record { content : vec vec … }, and since an upgrade they count as values of the type record { content : vec vec vec nat; mark : opt text }. A clause `from (old : T) => …` after the declaration, where T is the second one of these types, says how to make a new value of such a one. Those that there are have other types: record { content : vec vec vec text; mark : opt text } -/
#guard_msgs in
#eval Values.shows values Nat [{ Old := Second String, convert := (·.content.size) }]
end Alike
/-- info: refused: a clause `from (old : …) => …` is for values of the type vec vec vec vec int. They would have had it if a version with that type had been in between. So it is not clear whether they need a clause as well. They have the type vec vec vec vec nat. A clause `from (old : T) => …` after the declaration, where T is the type that they had, says how to make a new value of such a one -/
#guard_msgs in
#eval Values.shows (({} : Values).next (Nested Nat) [(0, #[])]) (Option (Nested Int)) [{ Old := Nested Int, convert := fun _ => none }]
/-- info: (some [vec vec vec vec nat]) -/
#guard_msgs in
#eval IO.println s!"{(do return (← openAs Nat (noted (← openAs (Nested Int) #[]).1.generations)
  [{ Old := Nested Nat, convert := (·.size) }, { Old := Nested Int, convert := (·.size) }]).1.unused : Except String (List String)).toOption}"
/-- info: the value was func (vec vec vec vec nat) -> () and is func (vec vec vec vec int) -> () now -/
#guard_msgs in
#eval why (MethodRef .update (Nested Nat → Unit)) (MethodRef .update (Nested Int → Unit))
-- Here the values of the first version have become ones of the second one, and that is the type which the clause is for, almost.
namespace NoteForgotten
structure Noted where
  amount : Nat
  note : Option String := "none"
  deriving CandidType, Repr
end NoteForgotten
/-- info: refused: a clause `from (old : …)` has a type with the same fields, but with a default value of `note`, for which they had none. It has to be the type that they had. If it is for the values of another version, add one for these. They have the type record { amount : nat }, and since an upgrade they count as values of the type record { note : opt text; amount : nat }. The type of the clause has to be the second one of these -/
#guard_msgs in
#eval Values.shows (twice []) Amounts [{ Old := NoteForgotten.Noted, convert := fun old => ⟨old.amount + 100⟩ }]
-- The bonus from above once more, which a clause for the first type must not miss. Here that type comes back twice, and only the second time with the bonus.
/--
info: refused: by a clause `from (old : …) => …` they have become others since then, which had their type again. So it is not clear for which of the two a clause for this type is. They have the type record { amount : nat }. If the old version reads all values as they should be, let it write all of them again first: what it has no place for is lost then. Otherwise let a version in between do so, one that reads all of them as they should be and has no clause for this type
-/
#guard_msgs in
#eval Values.shows (do (← (← (← withDefault).next Amounts []).next Noted []).next Amounts [(2, ⟨200⟩)] [withBonus]) Sum
  [withCurrency, withCurrencyAndBonus, { Old := WithDefault.Amounts, convert := fun old => { amount := old.amount } }]
-- And here one more version, which has written nothing, is between the one with the note and the one with the bonus.
structure NotedTwice where
  amount : Nat
  note : Option String
  more : Option String
  deriving CandidType, Repr
/--
info: refused: by a clause `from (old : …) => …` they have become others since then, which had their type again. So it is not clear for which of the two a clause for this type is. They have the type record { amount : nat }. If the old version reads all values as they should be, let it write all of them again first: what it has no place for is lost then. Otherwise let a version in between do so, one that reads all of them as they should be and has no clause for this type
-/
#guard_msgs in
#eval Values.shows (do (← (← (← ({} : Values).next Amounts [(0, ⟨3⟩)]).next Noted []).next NotedTwice []).next Amounts [(1, ⟨200⟩)] [withBonus]) Sum
  [withCurrency, withCurrencyAndBonus, { Old := WithDefault.Amounts, convert := fun old => { amount := old.amount } }]
-- Or it has a condition less, so that no value of the second version can have the type of the first one.
def withoutOrder : Except String Values := do (← ({} : Values).next Span [(0, week)]).next Free.Span [(1, ⟨9, 5⟩)]
/-- info: refused: a clause `from (old : …)` has a type with the same fields, but with a condition that they did not have: first ≤ last. It has to be the type that they had. If it is for the values of another version, add one for these. They have the type record { first : nat; last : nat } -/
#guard_msgs in
#eval Values.shows withoutOrder (Option Free.Span) [{ Old := Span, convert := fun old => some ⟨old.first, old.last + 1⟩ }]
/-- info: #[some { first := 3, last := 10 }, some { first := 9, last := 5 }] -/
#guard_msgs in
#eval Values.shows withoutOrder (Option Free.Span)
-- And there can have been another version since. No value ever had the type of this clause, because the first version did not have the condition.
structure Labelled where
  first : Nat
  last : Nat
  label : Option String
  deriving CandidType, Repr
/--
info: refused: a clause `from (old : …)` has a type with the same fields, but with a condition that they did not have: first ≤ last. It has to be the type that they had. If it is for the values of another version, add one for these. They have the type record { first : nat; last : nat }
-/
#guard_msgs in
#eval Values.shows (do (← ({} : Values).next Free.Span [(0, ⟨3, 9⟩)]).next (Option Free.Span) [(1, some ⟨9, 5⟩)]) (Option Labelled)
  [{ Old := Span, convert := fun old => some ⟨old.first, old.last, "in order"⟩ }]
-- If a clause that is right for older values seems to be for these as well, it has to be said why it is not.
def ordered : Except String Values := do
  let first ← ({} : Values).next Free.Span [(0, ⟨9, 5⟩)]
  first.next Span [(1, week)] [{ Old := Free.Span, convert := fun old => ⟨old.first, old.first + old.last, Nat.le_add_right ..⟩ }]
/-- info: refused: a clause `from (old : …) => …` is for values of the type record { first : nat; last : nat; label : opt text }. They would have had it if a version with that type had been in between. So it is not clear whether they need a clause as well. They have the type record { first : nat; last : nat }. A clause `from (old : T) => …` after the declaration, where T is the type that they had, says how to make a new value of such a one. Those that there are have other types: record { first : nat; last : nat }, without the condition that they had: first ≤ last -/
#guard_msgs in
#eval Values.shows ordered (Option Labelled) [{ Old := Free.Span, convert := fun _ => none }, { Old := Labelled, convert := fun _ => none }]
-- But if the second version has more than the first one, it is another type for everybody. Here only what the first version has written gets a mark.
structure Marked where
  amount : Nat
  note : Option String
  isOld : Bool := false
  deriving CandidType, Repr
/-- info: #[{ amount := 3, note := none, isOld := true }, { amount := 4, note := some "four", isOld := false }] -/
#guard_msgs in
#eval Values.shows (do (← ({} : Values).next Amounts [(0, ⟨3⟩)]).next Noted [(1, ⟨4, "four"⟩)]) Marked
  [{ Old := Amounts, convert := fun old => { amount := old.amount, note := none, isOld := true } }]
-- If the version before had the same clause, it is for one before that. Here the notes went away with it, in a canister that never had any.
def withoutNote : Former Amounts := { Old := Noted, convert := fun old => ⟨old.amount⟩ }
/-- info: #[{ amount := 3, currency := "USD" }] -/
#guard_msgs in
#eval Values.shows (({} : Values).next Amounts [(0, ⟨3⟩)] [withoutNote]) Sum [{ Old := Noted, convert := fun old => { amount := old.amount } }]
-- The type of the clause can lack a field that these have, if a version before it has given that up. Here the program knows that the note is not needed any more. It
-- has a clause for the version after that, which had none. So it has to say as well whether the amount is doubled if the canister never had that version.
structure SumOnly where
  amount : Nat
  currency : String := "USD"
  note : Reserved := .mk
  deriving CandidType, Repr
/-- info: refused: a clause `from (old : …) => …` is for values of the type record { amount : nat }. They would have had it if a version with that type had been in between. So it is not clear whether they need a clause as well. They have the type record { note : opt text; amount : nat }. A clause `from (old : T) => …` after the declaration, where T is the type that they had, says how to make a new value of such a one -/
#guard_msgs in
#eval Values.shows (({} : Values).next Noted [(0, ⟨3, "three"⟩)]) SumOnly [{ Old := Amounts, convert := fun old => { amount := old.amount * 2 } }]
/-- info: #[{ amount := 6, currency := "USD", note := IC.Reserved.mk }] -/
#guard_msgs in
#eval Values.shows (({} : Values).next Noted [(0, ⟨3, "three"⟩)]) SumOnly
  [{ Old := Amounts, convert := fun old => { amount := old.amount * 2 } }, { Old := Noted, convert := fun old => { amount := old.amount * 2 } }]
-- A case can have lost all of its arguments like this, and then it has none.
namespace Doors
inductive Since where
  | opened (since : Option Nat)
  | closed
  deriving CandidType
inductive Plain where
  | opened
  | closed
  deriving CandidType
inductive By where
  | opened (since : Reserved) (who : Option String)
  | closed
  deriving CandidType, Repr
def nobody : Former By := { Old := Plain, convert := fun | .opened => .opened .mk "nobody" | .closed => .closed }
/-- info: refused: a clause `from (old : …) => …` is for values of the type variant { closed; opened }. They would have had it if a version with that type had been in between. So it is not clear whether they need a clause as well. They have the type variant { closed; opened : record { since : opt nat } }. A clause `from (old : T) => …` after the declaration, where T is the type that they had, says how to make a new value of such a one -/
#guard_msgs in
#eval Values.shows (({} : Values).next Since [(0, .opened (some 3))]) By [nobody]
/-- info: #[Tests.Changes.Doors.By.opened (IC.Reserved.mk) none] -/
#guard_msgs in
#eval Values.shows (({} : Values).next Since [(0, .opened (some 3))]) By
end Doors
-- It makes no difference if several versions were left out. Here the second one has a count with a default value, and the third one has it without.
structure Several where
  amount : Nat
  count : Nat
  deriving CandidType
structure SeveralSum where
  amount : Nat
  count : Nat := 1
  currency : String := "USD"
  deriving CandidType, Repr
structure SeveralLess where
  amount : Nat
  count : Reserved := .mk
  deriving CandidType
def fromSeveral : Former SeveralSum := { Old := Several, convert := fun old => { amount := old.amount * 2, count := old.count } }
/-- info: refused: a clause `from (old : …) => …` is for values of the type record { count : nat; amount : nat }. They would have had it if a version with that type had been in between. So it is not clear whether they need a clause as well. They have the type record { amount : nat }. A clause `from (old : T) => …` after the declaration, where T is the type that they had, says how to make a new value of such a one -/
#guard_msgs in
#eval Values.shows (({} : Values).next Amounts [(0, ⟨3⟩)]) SeveralSum [fromSeveral]
/-- info: #[{ amount := 6, count := 1, currency := "USD" }] -/
#guard_msgs in
#eval Values.shows (({} : Values).next Amounts [(0, ⟨3⟩)]) SeveralSum [fromSeveral, { Old := Amounts, convert := fun old => { amount := old.amount * 2 } }]
-- But this canister had the type of the clause, and gave up a field of it since. The other values never had this field, so the clause is not for them.
/-- info: #[{ amount := 1, currency := "EUR" }, { amount := 3, currency := "USD" }] -/
#guard_msgs in
#eval Values.shows (do (← (← ({} : Values).next Several [(0, ⟨1, 7⟩)]).next SeveralLess []).next Amounts [(1, ⟨3⟩)]) Sum
  [{ Old := Several, convert := fun old => { amount := old.amount, currency := "EUR" } }]
-- And the canister can have had the type of the clause before these values. They could have got it again: from a version that gave up the note, and one that left
-- it out.
/-- info: refused: a clause `from (old : …) => …` is for values of the type record { amount : nat }. They would have had it if a version with that type had been in between. So it is not clear whether they need a clause as well. They have the type record { note : opt text; amount : nat }. A clause `from (old : T) => …` after the declaration, where T is the type that they had, says how to make a new value of such a one -/
#guard_msgs in
#eval Values.shows (do (← ({} : Values).next Amounts [(0, ⟨1⟩)]).next Noted [(1, ⟨3, "three"⟩)]) SumOnly
  [{ Old := Amounts, convert := fun old => { amount := old.amount * 2 } }]
-- And if a value cannot have had the type of the clause, there was no such version in between.
/-- info: #[{ amount := 3, currency := "USD" }] -/
#guard_msgs in
#eval Values.shows (({} : Values).next Noted [(0, ⟨3, "three"⟩)]) Sum
  [{ Old := Amounts, convert := fun old => { amount := old.amount } }, { Old := Noted, convert := fun old => { amount := old.amount } }]
/-- info: #[{ amount := 3, currency := "USD" }] -/
#guard_msgs in
#eval Values.shows (({} : Values).next Sum [(0, { amount := 3 })]) InEuros [{ Old := Noted, convert := fun old => { amount := old.amount } }]
-- A field that only the type of the clause has can have come with a default value, unless this canister had that type. Then it has been given up since. Here
-- all values have been written again without the count, and a clause for those with one stays for other canisters.
structure Uncounted where
  amount : Nat
  count : Reserved := .mk
  deriving CandidType
/-- info: #[{ amount := 3, note := none }] -/
#guard_msgs in
#eval Values.shows (do (← ({} : Values).next Several [(0, ⟨3, 2⟩)]).next Uncounted [(0, { amount := 3 })]) Noted
  [{ Old := Several, convert := fun old => ⟨old.amount, s!"{old.count} of them"⟩ }]

-- A clause that is almost right for some values is for those of another canister if these have the type that values have now, or if one is right for them.
structure Counted where
  count : Nat := 0
  note : Reserved := .mk
  deriving CandidType
structure Item' extends Item where
  price : Option Nat := none
  deriving CandidType, Repr
def counted : Except String Values := do (← ({} : Values).next Item [(0, { count := 5 })]).next Counted [(1, { count := 6 })]
/-- info: #[{ count := 5 }, { count := 6 }], and the type is back -/
#guard_msgs in
#eval Values.shows counted Item [{ Old := Almost.Item, convert := fun old => { count := old.count + 1 } }, { Old := Counted, convert := fun old => { count := old.count } }]
/-- info: #[{ toItem := { count := 7 }, price := none }, { toItem := { count := 8 }, price := none }] -/
#guard_msgs in
#eval Values.shows (do (← counted).next Item []) Item'
  [{ Old := Almost.Item, convert := fun old => { count := old.count + 1 } }, { Old := Item, convert := fun old => { count := old.count + 2 } }]

-- After a version that was a mistake, a better one can follow. It is as if the mistake had never been.
structure Level where
  name : String
  level : Nat := 1
  deriving CandidType, Repr
structure Levels where
  name : String
  level : Nat := 2
  best : Option Nat
  deriving CandidType, Repr
/--
info: #[{ name := "ann", level := 2, best := none }, { name := "bob", level := 2, best := none }]
-/
#guard_msgs in
#eval Values.shows (do (← (← ({} : Values).next Name [(0, ⟨"ann"⟩)]).next Level []).next Name [(1, ⟨"bob"⟩)]) Levels
-- Here the mistake was a third version, which had a clause for the values of the first one. If the better one has a clause for them too, that counts, and
-- they are not what they were.
structure Graded where
  amount : Nat
  note : Option String
  grade : Nat := 1
  deriving CandidType, Repr
def graded : Except String Values := do
  let first ← ({} : Values).next Amounts [(0, ⟨3⟩)]
  let second ← first.next Noted [(1, ⟨4, none⟩)]
  second.next Graded [] [{ Old := Amounts, convert := fun old => ⟨old.amount, "dear", 2⟩ }]
/--
info: #[{ amount := 3, note := none }, { amount := 4, note := none }], as they were
-/
#guard_msgs in
#eval Values.shows graded Noted
/--
info: #[{ amount := 3, note := some "cheap" }, { amount := 4, note := none }], as they were
-/
#guard_msgs in
#eval Values.shows graded Noted [{ Old := Amounts, convert := fun old => ⟨old.amount, "cheap"⟩ }]
-- A canister that has left out the version for whose values there is a clause can have had one after that. Here the default grade was wrong in it, so all values
-- without a grade get another one.
namespace Better
structure Graded where
  amount : Nat
  note : Option String
  grade : Nat := 5
  deriving CandidType, Repr
end Better
def ungraded : Former Better.Graded := { Old := Noted, convert := fun old => ⟨old.amount, old.note, 5⟩ }
/-- info: #[{ amount := 3, note := none, grade := 5 }, { amount := 4, note := none, grade := 1 }] -/
#guard_msgs in
#eval Values.shows (do (← (← ({} : Values).next Amounts [(0, ⟨3⟩)]).next Noted []).next Graded [(1, ⟨4, none, 1⟩)]) Better.Graded [ungraded]
/-- info: refused: a clause `from (old : …) => …` is for values of the type record { note : opt text; amount : nat }. They would have had it if a version with that type had been in between. So it is not clear whether they need a clause as well. They have the type record { amount : nat }. A clause `from (old : T) => …` after the declaration, where T is the type that they had, says how to make a new value of such a one -/
#guard_msgs in
#eval Values.shows (do (← ({} : Values).next Amounts [(0, ⟨3⟩)]).next Graded [(1, ⟨4, none, 1⟩)]) Better.Graded [ungraded]
/-- info: #[{ amount := 3, note := none, grade := 5 }, { amount := 4, note := none, grade := 1 }] -/
#guard_msgs in
#eval Values.shows (do (← ({} : Values).next Amounts [(0, ⟨3⟩)]).next Graded [(1, ⟨4, none, 1⟩)]) Better.Graded
  [ungraded, { Old := Amounts, convert := fun old => ⟨old.amount, none, 5⟩ }]
-- The mistake can have a clause for the same values as the version before it. That one still needs its own.
def cheap : Former Noted := { Old := Amounts, convert := fun old => ⟨old.amount, "cheap"⟩ }
def regraded : Except String Values := do
  let first ← ({} : Values).next Amounts [(0, ⟨3⟩)]
  let second ← first.next Noted [(1, ⟨4, none⟩)] [cheap]
  second.next Graded [] [{ Old := Amounts, convert := fun old => ⟨old.amount, "dear", 2⟩ }]
/--
info: refused: an earlier version had a clause `from (old : …) => …` for them, which is needed for as long as they are there. They have the type record { amount : nat }. A clause `from (old : T) => …` after the declaration, where T is the type that they had, says how to make a new value of such a one
-/
#guard_msgs in
#eval Values.shows regraded Noted
/--
info: #[{ amount := 3, note := some "cheap" }, { amount := 4, note := none }], as they were
-/
#guard_msgs in
#eval Values.shows regraded Noted [cheap]
-- Here it has made a field `Reserved`. A version that has written nothing leaves no trace.
structure Dropped where
  amount : Nat
  note : Reserved := .mk
  deriving CandidType, Repr
def dropped (new : List (Nat × Dropped)) : Except String Values := do
  (← ({} : Values).next Noted [(0, ⟨1, some "important"⟩), (1, ⟨2, none⟩)]).next Dropped new
/--
info: #[{ amount := 1, note := some "important" }, { amount := 2, note := none }], as they were
-/
#guard_msgs in
#eval Values.shows (dropped []) Noted
/--
info: refused: a version since then has given up `note` (`Reserved`), and now values have their type again. So it is not clear whether they are as they were. They have the type record { note : opt text; amount : nat }. Make the type another one, with one more field, which can be a `Reserved` one, or with a structure around it. Then a clause can say what they are
-/
#guard_msgs in
#eval Values.shows (dropped [(1, { amount := 3 })]) Noted
-- Nothing is left of what it has written over, and so nothing can get lost any more.
/--
info: #[{ amount := 4, note := none }, { amount := 3, note := none }], and the type is back
-/
#guard_msgs in
#eval Values.shows (dropped [(0, { amount := 4 }), (1, { amount := 3 })]) Noted
-- A clause for the second type does not help. It says nothing of what the first one had, and nobody would see that this is lost.
def noted (Old : Type) [CandidType Old] (amount : Old → Nat) : Former Noted := { Old, convert := fun old => ⟨amount old, none⟩ }
/-- info: refused: a version since then has given up `note` (`Reserved`), and now values have their type again. So it is not clear whether they are as they were. They have the type record { note : opt text; amount : nat }. Make the type another one, with one more field, which can be a `Reserved` one, or with a structure around it. Then a clause can say what they are -/
#guard_msgs in
#eval Values.shows (dropped [(1, { amount := 3 })]) Noted [noted Dropped (·.amount)]
/-- info: refused: a version since then has given up `note` (`Reserved`), and now values have their type again. So it is not clear whether they are as they were. They have the type record { note : opt text; amount : nat }. Make the type another one, with one more field, which can be a `Reserved` one, or with a structure around it. Then a clause can say what they are. Or, if this version is one of that time again, leave out the clauses for types since then: nothing is left of what was written since, so they are what they were -/
#guard_msgs in
#eval Values.shows (dropped []) Noted [noted Dropped (·.amount)]
-- If the types do not fit without a clause either, the message says at once what does help.
structure Memo where
  amount : Nat
  note : String
  deriving CandidType, Repr
/-- info: refused: `note` is a new field, which the values that are there do not have. It needs an `Option` as its type or, in a structure, a default value that neither depends on other fields nor is made by a tactic. They have the type record { note : reserved; amount : nat }. Other values have the type that values have now, or count as values of it. So make the type another one, with one more field, which can be a `Reserved` one, or with a structure around it. Then a clause `from (old : T) => …` for each of the two types says how to make a new value of such a one -/
#guard_msgs in
#eval Values.shows (do (← ({} : Values).next Memo [(0, ⟨1, "important"⟩)]).next Dropped [(1, { amount := 3 })]) Memo
/-- info: refused: a version since then has given up `note` (`Reserved`), and now values have their type again. So it is not clear whether they are as they were. They have the type record { note : text; amount : nat }. Make the type another one, with one more field, which can be a `Reserved` one, or with a structure around it. Then a clause can say what they are -/
#guard_msgs in
#eval Values.shows (do (← ({} : Values).next Memo [(0, ⟨1, "important"⟩)]).next Dropped [(1, { amount := 3 })]) Memo
  [{ Old := Dropped, convert := fun old => ⟨old.amount, ""⟩ }]
-- That is not so if the older ones have another type: then a clause is enough.
/--
info: refused: `note` is a new field, which the values that are there do not have. It needs an `Option` as its type or, in a structure, a default value that neither depends on other fields nor is made by a tactic. They have the type record { note : reserved; amount : nat }. A clause `from (old : T) => …` after the declaration, where T is the type that they had, says how to make a new value of such a one
-/
#guard_msgs in
#eval Values.shows (do (← ({} : Values).next Amounts [(0, ⟨1⟩)]).next Dropped [(1, { amount := 3 })]) Memo
structure Memo' extends Memo where
  extra : Reserved := .mk
  deriving CandidType
instance : Repr Memo' := ⟨fun memo _ => repr memo.toMemo⟩
/-- info: #[{ amount := 1, note := "important" }, { amount := 3, note := "" }] -/
#guard_msgs in
#eval Values.shows (do (← ({} : Values).next Memo [(0, ⟨1, "important"⟩)]).next Dropped [(1, { amount := 3 })]) Memo'
  [{ Old := Memo, convert := fun old => { toMemo := old } }, { Old := Dropped, convert := fun old => { amount := old.amount, note := "" } }]
-- If there has been another version since, which wrote nothing, the clause has to be for its type. The message names three types then.
def forgotten : Except String Values := do
  (← (← ({} : Values).next Memo [(0, ⟨1, "important"⟩)]).next Dropped [(1, { amount := 3 })]).next SumOnly []
/-- info: refused: `note` is a new field, which the values that are there do not have. It needs an `Option` as its type or, in a structure, a default value that neither depends on other fields nor is made by a tactic; `currency` of the type text is not there any more. If it is not needed, give it the type `Reserved`. They have the type record { note : reserved; amount : nat }, and since an upgrade they count as values of the type record { note : reserved; currency : text; amount : nat }. Other values have the type that values have now, or count as values of it. So make the type another one, with one more field, which can be a `Reserved` one, or with a structure around it. Then a clause `from (old : T) => …` for the second one of these types, and one for the type that values have now, says how to make a new value of such a one -/
#guard_msgs in
#eval Values.shows forgotten Memo
/-- info: #[{ amount := 1, note := "important" }, { amount := 3, note := "USD" }] -/
#guard_msgs in
#eval Values.shows forgotten Memo'
  [{ Old := Memo, convert := fun old => { toMemo := old } }, { Old := SumOnly, convert := fun old => { amount := old.amount, note := old.currency } }]
-- Here the third version has no place for the notes, which was a mistake. If it writes all values again, they are lost for good, and nothing says so but this
-- message. What helps is a version in between that reads everything and has no clause for the type of the first one.
def withoutNotes : Except String Values := do
  let second ← (← ({} : Values).next Amounts [(0, ⟨1⟩)]).next Noted [(1, ⟨2, some "important"⟩)]
  second.next Amounts [(2, ⟨3⟩)] [withoutNote]
def Values.writeAll (m : Values) (α : Type) [CandidType α] (former : List (Former α)) : Except String Values := do
  let (_, values) ← m.start α former
  m.next α (values.toList.zipIdx.map fun (a, i) => (i, a)) former
def memoOf (Old : Type) [CandidType Old] (amount : Old → Nat) (note : Old → Option String) : Former Memo :=
  { Old, convert := fun old => ⟨amount old, (note old).getD ""⟩ }
def memos : List (Former Memo) := [memoOf Amounts (·.amount) fun _ => none, memoOf Noted (·.amount) (·.note)]
/-- info: refused: by a clause `from (old : …) => …` they have become others since then, which had their type again. So it is not clear for which of the two a clause for this type is. They have the type record { amount : nat }. If the old version reads all values as they should be, let it write all of them again first: what it has no place for is lost then. Otherwise let a version in between do so, one that reads all of them as they should be and has no clause for this type -/
#guard_msgs in
#eval Values.shows withoutNotes Memo memos
/-- info: #[{ amount := 1, note := "" }, { amount := 2, note := "" }, { amount := 3, note := "" }] -/
#guard_msgs in
#eval Values.shows (do (← withoutNotes).writeAll Amounts [withoutNote]) Memo memos
/-- info: #[{ amount := 1, note := "" }, { amount := 2, note := "important" }, { amount := 3, note := "" }] -/
#guard_msgs in
#eval Values.shows (do (← withoutNotes).writeAll NotedTwice [{ Old := Noted, convert := fun old => ⟨old.amount, old.note, none⟩ }]) Memo
  [memoOf NotedTwice (·.amount) (·.note)]
-- If nothing has been lost up to where a clause takes the values, it makes no difference what other versions have lost since.
structure Yearly where
  amount : Nat
  note : String
  year : Nat := 2026
  deriving CandidType, Repr
def lostLater : Except String Values := do
  let second ← (← ({} : Values).next Memo [(0, ⟨1, "important"⟩)]).next Yearly [(1, ⟨2, "also", 2027⟩)]
  second.next Dropped [(2, { amount := 3 })] [{ Old := Yearly, convert := fun old => { amount := old.amount } }]
def undated : Former Memo := { Old := Yearly, convert := fun old => ⟨old.amount, old.note⟩ }
/-- info: #[{ amount := 1, note := "important" }, { amount := 2, note := "also" }, { amount := 3, note := "lost" }], and the type is back -/
#guard_msgs in
#eval Values.shows lostLater Memo [undated, { Old := Dropped, convert := fun old => ⟨old.amount, "lost"⟩ }]
-- So the messages ask for these two, one after the other, and not for another type.
/-- info: refused: `note` is a new field, which the values that are there do not have. It needs an `Option` as its type or, in a structure, a default value that neither depends on other fields nor is made by a tactic. They have the type record { note : reserved; amount : nat }. A clause `from (old : T) => …` after the declaration, where T is the type that they had, says how to make a new value of such a one -/
#guard_msgs in
#eval Values.shows lostLater Memo
/-- info: refused: an earlier version had a clause `from (old : …) => …` for them, which is needed for as long as they are there. They have the type record { note : text; year : nat; amount : nat }. A clause `from (old : T) => …` after the declaration, where T is the type that they had, says how to make a new value of such a one -/
#guard_msgs in
#eval Values.shows lostLater Memo [{ Old := Dropped, convert := fun old => ⟨old.amount, "lost"⟩ }]
/-- info: refused: `note` is a new field, which the values that are there do not have. It needs an `Option` as its type or, in a structure, a default value that neither depends on other fields nor is made by a tactic. They have the type record { note : reserved; amount : nat }. A clause `from (old : T) => …` after the declaration, where T is the type that they had, says how to make a new value of such a one -/
#guard_msgs in
#eval Values.shows lostLater Memo [undated]
-- An earlier version that comes back forgets those since then, if nothing is left of them, but not one that it has a clause for. So with a clause for the first
-- value here, the second one would have lost its note. (The clause that is there has almost the type of the second one, and does nothing.)
def droppedAgain : Except String Values := do
  (← (← ({} : Values).next Dropped [(0, { amount := 1 })]).next Noted [(1, ⟨2, some "two"⟩)]).next Dropped []
/-- info: #[{ amount := 1, note := none }, { amount := 2, note := some "two" }], as they were -/
#guard_msgs in
#eval Values.shows droppedAgain Noted
/-- info: refused: a clause `from (old : …) => …` is for values of the type record { note : opt text; amount : nat }. They would have had it if a version with that type had been in between. So it is not clear whether they need a clause as well. They have the type record { note : reserved; amount : nat }. Other values have the type that values have now, or count as values of it. So make the type another one, with one more field, which can be a `Reserved` one, or with a structure around it. Then a clause `from (old : T) => …` for each of the two types says how to make a new value of such a one -/
#guard_msgs in
#eval Values.shows droppedAgain Noted [{ Old := NoteForgotten.Noted, convert := fun old => ⟨old.amount, old.note⟩ }]
-- The same if a version that comes after it has another type. So if the field was given up by mistake, and is there again, nobody loses a note without a word.
structure Sent where
  amount : Nat
  note : Option String
  sender : Option Nat
  deriving CandidType, Repr
/--
info: refused: a version since then has given up `note` (`Reserved`), and now there is a place for it again. So it is not clear whether that is for the same. They have the type record { note : opt text; amount : nat }. A clause `from (old : T) => …` after the declaration, where T is the type that they had, says how to make a new value of such a one
-/
#guard_msgs in
#eval Values.shows (dropped [(1, { amount := 3 })]) Sent
def noteSent : Former Sent := { Old := Noted, convert := fun old => ⟨old.amount, old.note, none⟩ }
/-- info: refused: a clause `from (old : …) => …` is for values of the type record { note : opt text; amount : nat }. They would have had it if a version with that type had been in between. So it is not clear whether they need a clause as well. They have the type record { note : reserved; amount : nat }. A clause `from (old : T) => …` after the declaration, where T is the type that they had, says how to make a new value of such a one -/
#guard_msgs in
#eval Values.shows (dropped [(1, { amount := 3 })]) Sent [noteSent]
/-- info: #[{ amount := 1, note := some "important", sender := none }, { amount := 3, note := some "lost", sender := none }] -/
#guard_msgs in
#eval Values.shows (dropped [(1, { amount := 3 })]) Sent [noteSent, { Old := Dropped, convert := fun old => ⟨old.amount, "lost", none⟩ }]
-- If the version that has dropped the field is not the one whose values need a clause, the message still says what helps.
/-- info: refused: `sender` of the type opt nat is not there any more. If it is not needed, give it the type `Reserved`. They have the type record { note : opt text; sender : opt nat; amount : nat }. Other values have the type that values have now, or count as values of it. So make the type another one, with one more field, which can be a `Reserved` one, or with a structure around it. Then a clause `from (old : T) => …` for each of the two types says how to make a new value of such a one -/
#guard_msgs in
#eval Values.shows (do (← dropped []).next Sent [(1, ⟨4, none, some 7⟩)] [noteSent]) Noted
-- And this is the way out for the first one, if the second was a mistake: another type, and a clause for each of the two.
structure Remarked where
  amount : Nat
  remark : Option String
  deriving CandidType, Repr
/--
info: refused: a clause `from (old : …) => …` is for values of the type record { note : opt text; amount : nat }. They would have had it if a version with that type had been in between. So it is not clear whether they need a clause as well. They have the type record { note : reserved; amount : nat }. A clause `from (old : T) => …` after the declaration, where T is the type that they had, says how to make a new value of such a one
-/
#guard_msgs in
#eval Values.shows (dropped [(1, { amount := 3 })]) Remarked [{ Old := Noted, convert := fun old => ⟨old.amount, old.note⟩ }]
/-- info: #[{ amount := 1, remark := some "important" }, { amount := 3, remark := some "lost" }] -/
#guard_msgs in
#eval Values.shows (dropped [(1, { amount := 3 })]) Remarked [{ Old := Noted, convert := fun old => ⟨old.amount, old.note⟩ },
  { Old := Dropped, convert := fun old => ⟨old.amount, "lost"⟩ }]

-- The field can be anywhere in the values. Here only one of two parts of the same type has lost it, and here a part that has become an `Option` with that.
/--
info: refused: a version since then has given up `1.note` (`Reserved`), and now values have their type again. So it is not clear whether they are as they were. They have the type record { 0 : record { note : opt text; amount : nat }; 1 : record { note : opt text; amount : nat } }. Make the type another one, with one more field, which can be a `Reserved` one, or with a structure around it. Then a clause can say what they are
-/
#guard_msgs in
#eval Values.shows (do (← ({} : Values).next (Noted × Noted) [(0, ⟨1, "one"⟩, ⟨2, "two"⟩)]).next (Noted × Dropped) [(1, ⟨3, none⟩, { amount := 4 })])
  (Noted × Noted)
/--
info: refused: a version since then has given up `1.note` (`Reserved`), and now there is a place for it again. So it is not clear whether that is for the same. They have the type record { 0 : nat; 1 : record { note : opt text; amount : nat } }. A clause `from (old : T) => …` after the declaration, where T is the type that they had, says how to make a new value of such a one
-/
#guard_msgs in
#eval Values.shows (do (← ({} : Values).next (Nat × Noted) [(0, 1, ⟨2, "two"⟩)]).next (Nat × Option Dropped) [(1, 3, none)]) (Nat × Option Noted)

-- A version that has been undone is as if it had never been. If it is installed again, it comes directly after the first one here, so its clause is not for
-- the values that there are. They would have an empty array in the place of their note, which would be lost with that.
structure Noticed where
  amount : Nat
  note : Reserved := .mk
  notes : Array String := #[]
  sender : Option Nat
  deriving CandidType, Repr
def noticed : Former Noticed := { Old := Sent, convert := fun old => { amount := old.amount, notes := old.note.toArray, sender := old.sender } }
def sent : Except String Values := do (← ({} : Values).next Noted [(0, ⟨1, some "important"⟩)]).next Sent []
/-- info: #[{ amount := 1, note := IC.Reserved.mk, notes := #["important"], sender := none }] -/
#guard_msgs in
#eval Values.shows sent Noticed [noticed]
/-- info: #[{ amount := 1, note := some "important" }], as they were -/
#guard_msgs in
#eval Values.shows (do (← sent).next Noticed [] [noticed]) Noted
/-- info: refused: a clause `from (old : …) => …` is for values of the type record { note : opt text; sender : opt nat; amount : nat }. They would have had it if a version with that type had been in between. So it is not clear whether they need a clause as well. They have the type record { note : opt text; amount : nat }. A clause `from (old : T) => …` after the declaration, where T is the type that they had, says how to make a new value of such a one -/
#guard_msgs in
#eval Values.shows (do (← (← sent).next Noticed [] [noticed]).next Noted []) Noticed [noticed]
/-- info: #[{ amount := 1, note := IC.Reserved.mk, notes := #["important"], sender := none }] -/
#guard_msgs in
#eval Values.shows (do (← (← sent).next Noticed [] [noticed]).next Noted []) Noticed
  [noticed, { Old := Noted, convert := fun old => { amount := old.amount, notes := old.note.toArray, sender := none } }]

-- If a field comes and goes, the values have the type of the first version again. Nothing that these had was lost on the way, so all can be read.
def comesAndGoes : Except String Values := do
  let first ← ({} : Values).next Amounts [(0, ⟨1⟩)]
  let second ← first.next Noted [(1, ⟨2, some "gone"⟩)]
  second.next Dropped [(2, { amount := 3 })]
/-- info: #[{ amount := 1 }, { amount := 2 }, { amount := 3 }], and the type is back -/
#guard_msgs in
#eval Values.shows comesAndGoes Amounts
-- And also if the field had a default value only while there were values without it.
structure Leveled where
  name : String
  level : Nat
  deriving CandidType, Repr
structure Unleveled where
  name : String
  level : Reserved
  deriving CandidType, Repr
/-- info: #[{ name := "ann" }, { name := "bob" }, { name := "cyd" }, { name := "dan" }], and the type is back -/
#guard_msgs in
#eval Values.shows (do
  let first ← ({} : Values).next Name [(0, ⟨"ann"⟩)]
  let second ← first.next Level [(1, ⟨"bob", 2⟩)]
  let third ← second.next Leveled [(2, ⟨"cyd", 3⟩)]
  third.next Unleveled [(3, ⟨"dan", .mk⟩)]) Name

/-! ### Another meaning

The first version has dollars, and a note. The second one has cents, and none. If the first one is installed again, it must not take cents for dollars, also
if no value is left that it has written itself. -/

def inCents : Former Amounts := { Old := Noted, convert := fun old => ⟨old.amount * 100⟩ }
def inDollars : Former Noted := { Old := Amounts, convert := fun old => ⟨old.amount / 100, "rounded"⟩ }
/-- The first version has written one value, and the second one this value and these. -/
def rewritten (more : List (Nat × Amounts) := []) : Except String Values := do
  (← ({} : Values).next Noted [(0, ⟨3, "three"⟩)]).next Amounts ((0, ⟨300⟩) :: more) [inCents]
/-- info: refused: because of a clause `from (old : …) => …` of an earlier version they can mean something else than the values of this one. So they need a clause as well. They have the type record { amount : nat }. A clause `from (old : T) => …` after the declaration, where T is the type that they had, says how to make a new value of such a one -/
#guard_msgs in
#eval Values.shows rewritten Noted
-- With a clause, it is a new version, which knows of the second one.
/-- info: #[{ amount := 3, note := some "rounded" }], and the type is back -/
#guard_msgs in
#eval Values.shows rewritten Noted [inDollars]

-- An earlier version still has its clause, which is for the values from before it. If a version since then had the type of those, the clause is not for what
-- that one has read. So here the cents of the second version stay what they are, whatever the third one says of them.
/-- info: #[{ amount := 300 }], as they were -/
#guard_msgs in
#eval Values.shows (do (← rewritten).next Noted [] [inDollars]) Amounts [inCents]
/-- info: refused: by a clause `from (old : …) => …` they have become others since then, and now values have their type again. So it is not clear what they are. They have the type record { amount : nat }. If the old version reads all values as they should be, let it write all of them again first: what it has no place for is lost then. Otherwise, for instance if it was a mistake, make the type another one, with one more field, which can be a `Reserved` one, or with a structure around it. Then a clause can say what they are -/
#guard_msgs in
#eval Values.shows (do (← rewritten [(1, ⟨400⟩)]).next Noted [(1, ⟨4, none⟩)] [inDollars]) Amounts [inCents]
/-- info: #[{ amount := 300 }], and the type is back -/
#guard_msgs in
#eval Values.shows (do (← rewritten).next Noted [(0, ⟨3, none⟩)] [inDollars]) Amounts [inCents]
-- The same if the types are such that one cannot become the other without a clause.
/-- info: #[{ amount := 3, currency := "USD" }, { amount := 4, currency := "USD" }], as they were -/
#guard_msgs in
#eval Values.shows (do (← priced [0, 1]).next Nat [] [raised]) Sum [dollars]

-- A program can have a clause for a type that the values of this canister never had. If a version with this type is installed all the same, it has to say
-- what the values are for it.
def cameLate (amounts : List (Nat × Amounts)) : Except String Values := ({} : Values).next Amounts amounts [inCents]
/-- info: refused: because of a clause `from (old : …) => …` of an earlier version they can mean something else than the values of this one. So they need a clause as well. They have the type record { amount : nat }. A clause `from (old : T) => …` after the declaration, where T is the type that they had, says how to make a new value of such a one -/
#guard_msgs in
#eval Values.shows (cameLate [(0, ⟨300⟩)]) Noted
/-- info: #[{ amount := 3, note := some "rounded" }] -/
#guard_msgs in
#eval Values.shows (cameLate [(0, ⟨300⟩)]) Noted [inDollars]
-- If the first version comes back after that, its clause is for what the other one has written, and not for its own values.
/-- info: #[{ amount := 300 }], and the type is back -/
#guard_msgs in
#eval Values.shows (do (← cameLate []).next Noted [(0, ⟨3, none⟩)]) Amounts [inCents]
/-- info: #[{ amount := 300 }], as they were -/
#guard_msgs in
#eval Values.shows (do (← cameLate [(0, ⟨300⟩)]).next Noted [] [inDollars]) Amounts [inCents]
/-- info: refused: by a clause `from (old : …) => …` they have become others since then, and now values have their type again. So it is not clear what they are. They have the type record { amount : nat }. If the old version reads all values as they should be, let it write all of them again first: what it has no place for is lost then. Otherwise, for instance if it was a mistake, make the type another one, with one more field, which can be a `Reserved` one, or with a structure around it. Then a clause can say what they are -/
#guard_msgs in
#eval Values.shows (do (← cameLate [(0, ⟨300⟩)]).next Noted [(1, ⟨4, none⟩)] [inDollars]) Amounts [inCents]
-- No rule can see that a type means something else when it comes back. So it must not. Here there were dollars without a note first, then dollars with one,
-- and then cents without a note. The second version takes these for dollars.
/-- info: #[{ amount := 300, note := none }], and the type is back -/
#guard_msgs in
#eval Values.shows (do (← (← ({} : Values).next Amounts [(0, ⟨3⟩)]).next Noted []).next Amounts [(0, ⟨300⟩)] [inCents]) Noted

-- An earlier version is one also if there was another with its type and without its clause in between. That one has written the first value here.
def inBetween : Except String Values := do
  let second ← (← ({} : Values).next Amounts [(0, ⟨1⟩)]).next Noted []
  let third ← second.next Amounts [(0, ⟨2⟩)] [withBonus]
  let fifth ← (← third.next Graded []).next Amounts [(0, ⟨3⟩)] [{ Old := Graded, convert := fun old => ⟨old.amount⟩ }]
  fifth.next Noted [(1, ⟨4, none⟩)]
/-- info: refused: by a clause `from (old : …) => …` they have become others since then, and now values have their type again. So it is not clear what they are. They have the type record { amount : nat }. If the old version reads all values as they should be, let it write all of them again first: what it has no place for is lost then. Otherwise, for instance if it was a mistake, make the type another one, with one more field, which can be a `Reserved` one, or with a structure around it. Then a clause can say what they are -/
#guard_msgs in
#eval Values.shows inBetween Amounts [withBonus]

-- The third version here has cents as well, and has written nothing. The fourth one has dollars again, and a clause for the second one only. So nobody has
-- said how dollars become the cents of the third one.
def onceMore : Except String Values := do
  let third ← (← rewritten).next Dropped []
  third.next Noted [(1, ⟨4, none⟩)] [inDollars]
/-- info: refused: because of a clause `from (old : …) => …` of an earlier version they can mean something else than the values of this one. So they need a clause as well. They have the type record { note : opt text; amount : nat }. A clause `from (old : T) => …` after the declaration, where T is the type that they had, says how to make a new value of such a one -/
#guard_msgs in
#eval Values.shows onceMore Dropped
/-- info: #[{ amount := 300, note := IC.Reserved.mk }, { amount := 400, note := IC.Reserved.mk }], and the type is back -/
#guard_msgs in
#eval Values.shows onceMore Dropped [{ Old := Amounts, convert := fun old => { amount := old.amount } }, { Old := Noted, convert := fun old => { amount := old.amount * 100 } }]

-- The number of a generation takes a second byte from 128 on.
#guard [0, 1, 127, 128, 255, 256, 300, 20000].all fun n => Stored.generationOf (pushNat n .empty) == some n

/-! ## Values that are nested deeply -/

inductive Chain where
  | stop
  | link (n : Nat) (next : Chain)
  deriving CandidType
def chain (links : Nat) : Chain := links.fold (fun i _ next => .link i next) .stop
/-- A message, and the answers to it. -/
structure Message where
  text : String
  answers : Array Message
  deriving CandidType
def thread (messages : Nat) : Message := messages.fold (fun _ _ m => { text := "I do not agree", answers := #[{ text := "Nor do I", answers := #[] }, m] }) { text := "", answers := #[] }
/-- Would a map take this value? If its type does not contain itself, there is nothing to ask. -/
def isAccepted [CandidType α] (a : α) : Option Bool := do
  let stored := (← (openAs α #[]).toOption).1.stored
  return !(← stored.isTooDeep?) (stored.write a)
-- A case is one level, with its arguments, unless there is nothing in it. An answer is two: a structure, and the array that it is in.
#guard isAccepted (chain 1000) == some true && isAccepted (chain 1001) == some false
#guard isAccepted (thread 499) == some true && isAccepted (thread 500) == some false
-- What is around it counts as well, but no option.
#guard isAccepted (some (chain 1000)) == some true && isAccepted (some (chain 999), 5) == some true && isAccepted (some (chain 1000), 5) == some false
#guard isAccepted (#[chain 999, chain 3]) == some true && isAccepted (#[chain 3, chain 1000]) == some false && isAccepted (#[chain 998, chain 3], 5) == some true
#guard isAccepted (List.replicate 2000 (some 5)) == none && isAccepted (Tests.Changes.ann, week) == none
-- A method that takes chains is no chain.
#guard isAccepted (⟨.anonymous, "add"⟩ : MethodRef .update (Chain → Unit)) == none
/-- What a new version adds to a value that was accepted is no level, so that it can be written again: options, fields with most default values, and arguments
of a case that had none. -/
inductive Longer where
  | stop (reason : Option String) (longer : Option Longer)
  | link (n : Int) (next : Option Longer)
  deriving CandidType
structure Settings where
  color : String := "red"
  sizes : Array Nat := #[1, 2]
  deriving CandidType
inductive Tags where
  | none
  | one (tag : String) (more : Tags)
  deriving CandidType
structure Answered where
  text : String
  answers : Option (Array Answered)
  settings : Settings := {}
  others : Array Answered := #[]
  tags : Tags := .none
  deriving CandidType
-- The arguments of `link` are a structure now, and an optional one.
mutual
structure Link where
  n : Nat
  next : Linked
inductive Linked where
  | stop
  | link : Option Link → Linked
end
deriving instance CandidType for Link, Linked
#guard ((after _ (chain 1000) : Except String Linked).toOption.bind isAccepted) == some true
#guard ((after _ (chain 1000) : Except String Longer).toOption.bind isAccepted) == some true
#guard ((after _ (thread 499) : Except String Answered).toOption.bind isAccepted) == some true
#guard isAccepted (chain 999, thread 499) == some true && isAccepted (chain 1000, thread 499) == some false
#guard ((after _ (chain 999, thread 499) : Except String (Longer × Answered)).toOption.bind isAccepted) == some true

-- What is wrong with a clause whatever values there are.
/-- info: some (some 1, "There is a clause for this type already") -/
#guard_msgs in
#eval Stored.problem? (α := Nat) [{ Old := String, convert := String.length }, { Old := String, convert := fun _ => 0 }]
/--
info: some
  (some 0,
    "The old values have the type that values have now. The type is all that tells the ones from the others. If a field means something else now, give it another name")
-/
#guard_msgs in
#eval Stored.problem? (α := Nat) [{ Old := Nat, convert := (· + 1) }]

end Tests.Changes

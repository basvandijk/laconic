/-
Mistakes in declarations of `stable state`, and what Lean says to them.
-/
import Tests.StableImported
open IC

namespace Tests.StableRejected

/-! ## What is no structure -/

/-- error: A `stable state` is a `StableMap κ α`, a `StableSet κ` or a `StableArray α`, and not a single value. For this there is `state count : Nat := 0`, which an upgrade keeps as well -/
#guard_msgs in
stable state count : Nat := 0
/-- error: `Std.TreeMap Nat
  String` is a type of the heap. In stable memory this is a `StableMap Nat
  String`: `stable state inHeap : StableMap Nat String` -/
#guard_msgs in
stable state inHeap : Std.TreeMap Nat String := {}
/-- error: `Array Nat` is a type of the heap. In stable memory this is a `StableArray Nat`: `stable state list : StableArray Nat` -/
#guard_msgs in
stable state list : Array Nat
/-- error: `Std.HashSet Nat` is a type of the heap. In stable memory this is a `StableSet Nat`: `stable state seen : StableSet Nat` -/
#guard_msgs in
stable state seen : Std.HashSet Nat
/-- error: a `stable state` needs a type: `stable state withoutType : StableMap κ α` -/
#guard_msgs in
stable state withoutType
/-- error: a `stable state` begins without entries, so it has no initial value -/
#guard_msgs in
stable state withValue : StableMap Nat Nat := {}
/-- error: A `StableMap Nat Nat` is in stable memory, and has no initial value: `stable state notStable : StableMap Nat Nat` -/
#guard_msgs in
state notStable : StableMap Nat Nat := {}
/-- error: A `StableSet Nat` is in stable memory, and has no initial value: `former stable state notStableEither : StableSet Nat` -/
#guard_msgs in
former state notStableEither : StableSet Nat
/-- error: the type of a `stable state` must be complete -/
#guard_msgs in
stable state incomplete : StableMap _ Nat
/-- error: A `StableMap`, a `StableSet` or a `StableArray` cannot be a part of another type. Each of them is a `stable state` of its own -/
#guard_msgs in
stable state perhaps : Option (StableMap Nat Nat)
structure Database where
  users : StableMap Nat String
  admins : StableSet Nat
/-- error: A `StableMap`, a `StableSet` or a `StableArray` cannot be a part of another type. Each of them is a `stable state` of its own -/
#guard_msgs in
stable state database : Database
-- Also if it has another name there.
abbrev Users := StableMap Nat String
/-- error: A `StableMap`, a `StableSet` or a `StableArray` cannot be a part of another type. Each of them is a `stable state` of its own -/
#guard_msgs in
stable state perhapsUsers : Option Users
structure Site where
  users : Users
/-- error: A `StableMap`, a `StableSet` or a `StableArray` cannot be a part of another type. Each of them is a `stable state` of its own -/
#guard_msgs in
stable state site : Site
/-- error: `Tests.StableRejected.Archive.mk`: `years` has the type
  Array (StableArray String)
which has no Candid type. A `StableMap`, a `StableSet` or a `StableArray` cannot be a part of another type. Each of them is a `stable state` of its own -/
#guard_msgs in
structure Archive where
  name : String
  years : Array (StableArray String)
  deriving CandidType
/-- error: `Tests.StableRejected.Team.mk`: `users` has the type
  Option Users
which has no Candid type. A `StableMap`, a `StableSet` or a `StableArray` cannot be a part of another type. Each of them is a `stable state` of its own -/
#guard_msgs in
structure Team where
  users : Option Users
  deriving CandidType
def Scores := StableMap String Nat
/-- error: `Scores` is a `StableMap String
  Nat`, but a `def` is not looked up here. With `abbrev` instead of `def` it is, and can be the type of a `stable state` -/
#guard_msgs in
stable state scores : Scores
/-- error: A `StableMap String
  Nat` is in stable memory, and has no initial value: `stable state scoresInHeap : StableMap String Nat` -/
#guard_msgs in
state scoresInHeap : Scores := {}
/-- error: Values in stable memory are written as Candid values, but `Scores` has no `CandidType` instance. A `stable state` cannot be a part of another one. Take the keys of both together: `StableMap (κ₁ × κ₂) α` instead of `StableMap κ₁ (StableMap κ₂ α)`. Then `m.under k₁` is what belongs to one of the first. -/
#guard_msgs in
stable state scoresOfYears : StableMap Nat Scores
/-- error: a `state` was in the heap, and had another type. If this was a `stable state` with another name, the declaration begins with `stable "name" state` -/
#guard_msgs in
stable state scoresBefore : StableMap String Nat
  from state (old : Scores)
def ScoresAndNames := StableMap Nat Nat × StableSet String
/-- error: A `StableMap`, a `StableSet` or a `StableArray` cannot be a part of another type. Each of them is a `stable state` of its own -/
#guard_msgs in
stable state scoresAndNames : ScoresAndNames
def Table := Std.TreeMap Nat Nat
/-- error: `Table` is a type of the heap. In stable memory this is a `StableMap Nat Nat`: `stable state table : StableMap Nat Nat` -/
#guard_msgs in
stable state table : Table
/-- error: A `Region` of stable memory needs no `state`: `def memory : Region := region 0` -/
#guard_msgs in
stable state memory : Region
/-- error: A `StableMap Nat Nat` is in stable memory, and cannot be certified. A `CertifiedMap`, which is in the heap, can -/
#guard_msgs in
certified state certifiedMap : StableMap Nat Nat := {}
/-- error: a variable of a canister cannot be `protected` -/
#guard_msgs in
protected stable state guarded : StableMap Nat Nat

/-! ## Keys and values -/

structure Name where
  name : String

/-- error: Keys in stable memory are found by their bytes, but `Name` has no `StableKey` instance.

`deriving StableKey` at the end of the definition of `Tests.StableRejected.Name` gives it one. If the definition is not yours, `deriving instance StableKey for Tests.StableRejected.Name` does. -/
#guard_msgs in
stable state byName : StableMap Name Nat
/-- error: A `StableMap Name Nat` is in stable memory, and has no initial value: `stable state byNameInHeap : StableMap Name Nat` -/
#guard_msgs in
state byNameInHeap : StableMap Name Nat := {}
/-- error: Values in stable memory are written as Candid values, but `Name`, a part of `Option Name`, has no `CandidType` instance.

`deriving CandidType` at the end of the definition of `Tests.StableRejected.Name` gives it one. If the definition is not yours, `deriving instance CandidType for Tests.StableRejected.Name` does. -/
#guard_msgs in
stable state namesOf : StableMap Nat (Option Name)
/-- error: failed to synthesize instance of type class
  BEq Name

Hint: Adding the command `deriving instance BEq for Tests.StableRejected.Name` may allow Lean to derive the missing instance. -/
#guard_msgs in
stable state listsOf : StableMap Nat (Std.HashMap Name Nat)
/-- error: failed to synthesize instance of type class
  CandidType Name

Hint: Adding the command `deriving instance IC.CandidType for Tests.StableRejected.Name` may allow Lean to derive the missing instance. -/
#guard_msgs in
abbrev Names := StableMap Nat Name
-- What is wrong is not said again where the type is used.
#guard_msgs in
stable state abbreviated : Names
/-- What an instance is a parameter of is a part as well, and Lean says that it has none. -/
structure Box (α : Type) [CandidType α] where
  content : α
  deriving CandidType
/-- error: failed to synthesize instance of type class
  CandidType (Nat ⊕ Nat)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
stable state boxes : StableMap Nat (Box (Nat ⊕ Nat))
/-- error: Keys in stable memory are found by their bytes, but `Float`, a part of `Nat ×
  Float`, has no `StableKey` instance. (A number with a fractional part has no order that all of its values are in: `NaN` is neither less than another one nor equal to itself.) -/
#guard_msgs in
stable state byNumber : StableMap (Nat × Float) Nat
/-- error: Keys in stable memory are found by their bytes, but `Array
  Nat` has no `StableKey` instance. Keys of a map in stable memory are small as a rule: maybe this should be in its values. -/
#guard_msgs in
stable state byList : StableMap (Array Nat) Nat
/-- error: Values in stable memory are written as Candid values, but `StableMap Nat
  Nat` has no `CandidType` instance. A `stable state` cannot be a part of another one. Take the keys of both together: `StableMap (κ₁ × κ₂) α` instead of `StableMap κ₁ (StableMap κ₂ α)`. Then `m.under k₁` is what belongs to one of the first. -/
#guard_msgs in
stable state nested : StableMap Nat (StableMap Nat Nat)

/-- error: Candid has no such type: a schema cannot be read: the type table is not well formed at entry 0. Is there a reference to a `oneway` method in it? Such a method has no result, as in `MethodRef .oneway (Nat → Unit)` -/
#guard_msgs in
stable state callbacks : StableArray (MethodRef .oneway (Nat → Nat))
-- If it is the type of a clause, the error is there.
/--
@ +2:14...43
error: Candid has no such type: a schema cannot be read: the type table is not well formed at entry 0. Is there a reference to a `oneway` method in it? Such a method has no result, as in `MethodRef .oneway (Nat → Unit)`
-/
#guard_msgs (positions := true) in
stable state callbacksBefore : StableArray Nat
  from (old : MethodRef .oneway (Nat → Nat)) => 1

/-- The condition mentions a function, which has no text. -/
structure Root (f : Nat → Nat) where
  n : Nat
  ok : f n = 0
  deriving CandidType, StableKey
/-- error: Nobody could see in a later version whether this condition on the values is still the same, since something in it has no text: f n = 0, where f = (without a text). A value has a text if its type has a `CandidType` instance -/
#guard_msgs in
stable state roots : StableMap Nat (Root id)
/-- error: Nobody could see in a later version whether this condition on the keys is still the same, since something in it has no text: f n = 0, where f = (without a text). A value has a text if its type has a `CandidType` instance -/
#guard_msgs in
stable state byRoot : StableMap (Root id) Nat
-- The same further inside.
inductive Case where
  | all
  | under (root : Down (Root id))
  deriving StableKey
/-- error: Nobody could see in a later version whether this condition on the keys is still the same, since something in it has no text: f n = 0, where f = (without a text). A value has a text if its type has a `CandidType` instance -/
#guard_msgs in
stable state byCase : StableMap (Nat × Option Case) Nat
structure Small where
  root : Root id
  small : root.n < 5
  deriving StableKey
/-- error: Nobody could see in a later version whether this condition on the keys is still the same, since something in it has no text: f n = 0, where f = (without a text). A value has a text if its type has a `CandidType` instance -/
#guard_msgs in
stable state bySmall : StableMap Small Nat
/-- error: Nobody could see in a later version whether this condition on the keys is still the same, since something in it has no text: f n = 0, where f = (without a text). A value has a text if its type has a `CandidType` instance -/
#guard_msgs in
stable state setOfRoots : StableSet (Root id)

-- And without a condition, since two types that differ only by such a value could change places.
inductive Kind where
  | user
  | group (number : Nat)
structure Member (kind : Kind) where
  number : Nat
  deriving StableKey
/-- error: Nobody could see in a later version whether this type in the keys is still the same, since a parameter of it has no text: Tests.StableRejected.Member((without a text)). A value has a text if its type has a `CandidType` instance, and a type if it is in `Type` -/
#guard_msgs in
stable state members : StableSet (Member .user × Member (.group 1))
structure Marked (α : Type) where
  number : Nat
  deriving StableKey
/-- error: Nobody could see in a later version whether this type in the keys is still the same, since a parameter of it has no text: Tests.StableRejected.Marked(Option Tests.StableRejected.Member((without a text))). A value has a text if its type has a `CandidType` instance, and a type if it is in `Type` -/
#guard_msgs in
stable state byMarked : StableMap (Nat × Option (Marked (Option (Member .user)))) Nat
structure Friends where
  first : Member .user
  second : Nat
  deriving StableKey
/-- error: Nobody could see in a later version whether this type in the keys is still the same, since a parameter of it has no text: Tests.StableRejected.Member((without a text)). A value has a text if its type has a `CandidType` instance, and a type if it is in `Type` -/
#guard_msgs in
stable state friends : StableSet Friends
inductive Owner where
  | nobody
  | member (member : Member .user)
  deriving StableKey
/-- error: Nobody could see in a later version whether this type in the keys is still the same, since a parameter of it has no text: Tests.StableRejected.Member((without a text)). A value has a text if its type has a `CandidType` instance, and a type if it is in `Type` -/
#guard_msgs in
stable state byOwner : StableSet Owner
-- A proposition has no text either, nor has a type in another universe. A `def` whose type is a class can only be a parameter because the program says so.
structure Guarded (p : Prop) where
  number : Nat
  deriving StableKey
/-- error: Nobody could see in a later version whether this type in the keys is still the same, since a parameter of it has no text: Tests.StableRejected.Guarded((without a text)). A value has a text if its type has a `CandidType` instance, and a type if it is in `Type` -/
#guard_msgs in
stable state guarded : StableSet (Guarded (1 = 1) × Guarded (1 = 2))
structure Phantom (α : Type 1) where
  number : Nat
  deriving StableKey
/-- error: Nobody could see in a later version whether this type in the keys is still the same, since a parameter of it has no text: Tests.StableRejected.Phantom((without a text)). A value has a text if its type has a `CandidType` instance, and a type if it is in `Type` -/
#guard_msgs in
stable state phantoms : StableSet (Phantom (ULift Nat) × Phantom (ULift Int))
class Limits where
  most : Nat
@[instance_reducible] def few : Limits := ⟨5⟩
def Limits.allow [Limits] (n : Nat) : Bool := n ≤ Limits.most
structure Below (limits : Limits) where
  number : Nat
  deriving StableKey
/-- error: Nobody could see in a later version whether this type in the keys is still the same, since a parameter of it has no text: Tests.StableRejected.Below((without a text)). A value has a text if its type has a `CandidType` instance, and a type if it is in `Type` -/
#guard_msgs in
stable state below : StableSet (Below few)
-- Also if the parameter is an instance.
structure Within [Limits] where
  number : Nat
  deriving StableKey
/-- error: Nobody could see in a later version whether this type in the keys is still the same, since a parameter of it has no text: Tests.StableRejected.Within((without a text)). A value has a text if its type has a `CandidType` instance, and a type if it is in `Type` -/
#guard_msgs in
stable state within : StableSet (@Within few)
deriving instance CandidType for Kind
structure Member' (kind : Kind) where
  number : Nat
  deriving StableKey
#guard ((StableKey.format (Member' (.group 1))).typeName.short.contains "group") && !((StableKey.format (Member' (.group 1))).typeName.short.contains IC.Candid.Derive.unknown)
-- And the same for a constant. A `Repr` instance is not enough, since what it shows can be the same for two values.
structure Config where
  max : Nat
  factor : Float
  deriving Repr, Inhabited
def Config.allows (config : Config) (n : Nat) : Bool := n < config.max && n.toFloat < config.factor
def config : Config := ⟨10, 0.0000001⟩
initialize atStart : Config ← pure config
structure Limited where
  n : Nat
  small : config.allows n
  deriving StableKey, CandidType
structure LimitedAtStart where
  n : Nat
  small : atStart.allows n
  deriving CandidType
/-- error: Nobody could see in a later version whether this condition on the keys is still the same, since something in it has no text: config.allows n = true, where config = (without a text). A value has a text if its type has a `CandidType` instance -/
#guard_msgs in
stable state byLimited : StableSet Limited
/-- error: Nobody could see in a later version whether this condition on the values is still the same, since something in it has no text: config.allows n = true, where config = (without a text). A value has a text if its type has a `CandidType` instance -/
#guard_msgs in
stable state limitedValues : StableArray Limited
/-- error: Nobody could see in a later version whether this condition on the values is still the same, since something in it has no text: atStart.allows n = true, where atStart = (without a text). A value has a text if its type has a `CandidType` instance -/
#guard_msgs in
stable state limitedAtStart : StableArray LimitedAtStart
-- What a condition mentions can also be a proposition, an instance that Lean would not find, or a constant that is in many universes.
structure Unless (p : Prop) [Decidable p] where
  n : Nat
  small : p ∨ n < 5
  deriving CandidType
/-- error: Nobody could see in a later version whether this condition on the values is still the same, since something in it has no text: p ∨ n < 5, where p = (without a text). A value has a text if its type has a `CandidType` instance -/
#guard_msgs in
stable state withoutText : StableArray (Unless (1 = 1))
structure Chosen where
  n : Nat
  few : few.allow n
  deriving CandidType
/-- error: Nobody could see in a later version whether this condition on the values is still the same, since something in it has no text: Limits.allow n = true, where few = (without a text). A value has a text if its type has a `CandidType` instance -/
#guard_msgs in
stable state chosen : StableArray Chosen
structure Given (limits : Limits) where
  n : Nat
  few : limits.allow n
  deriving CandidType
/-- error: Nobody could see in a later version whether this condition on the values is still the same, since something in it has no text: Limits.allow n = true, where limits = (without a text). A value has a text if its type has a `CandidType` instance -/
#guard_msgs in
stable state given : StableArray (Given few)
def five : ULift Nat := ⟨5⟩
structure InUniverses where
  n : Nat
  small : n ≤ five.{0}.down
  deriving CandidType
/-- error: Nobody could see in a later version whether this condition on the values is still the same, since something in it has no text: n ≤ five.down, where five.down = (without a text). A value has a text if its type has a `CandidType` instance -/
#guard_msgs in
stable state inUniverses : StableArray InUniverses

/-- A conversion that refuses values has to say which ones it takes. -/
structure Even where
  half : Nat
/--
error: could not synthesize default value for parameter 'condition' using tactics
---
error: This conversion seems to refuse some values. If it does, say which ones it takes, as in `.via (condition := "32 bytes") …`: a `stable state` remembers that, so that a later version cannot demand something else of the values that are there. If it does not, prove that: `.via (condition := .all (by …)) …`.
⊢ Candid.Takes (∀ (a : Nat), ∃ b, (if a % 2 = 0 then Except.ok { half := a / 2 } else Except.error "odd") = Except.ok b)
-/
#guard_msgs in
instance : CandidType Even := .via (2 * ·.half) fun n => if n % 2 = 0 then .ok ⟨n / 2⟩ else .error "odd"
/--
error: could not synthesize default value for parameter 'condition' using tactics
---
error: This conversion seems to refuse some values, or to make the same key of two. If it does, say which ones it takes, as in `.via (condition := "32 bytes") …`: a `stable state` remembers that, so that a later version cannot demand something else of the values that are there. If it does not, prove that: `.via (condition := .all (by …)) …`.
⊢ Candid.Takes
    (∀ (b : Nat), Option.map (fun x => 2 * x.half) (if b % 2 = 0 then some { half := b / 2 } else none) = some b)
-/
#guard_msgs in
instance : StableKey Even := .via (2 * ·.half) (fun n => if n % 2 = 0 then some ⟨n / 2⟩ else none) (h := fun ⟨n⟩ => by simp)
-- So has one that makes the same key of two values: a map would not find what is under the second one.
structure Day where
  number : Nat
/--
error: could not synthesize default value for parameter 'condition' using tactics
---
error: This conversion seems to refuse some values, or to make the same key of two. If it does, say which ones it takes, as in `.via (condition := "32 bytes") …`: a `stable state` remembers that, so that a later version cannot demand something else of the values that are there. If it does not, prove that: `.via (condition := .all (by …)) …`.
⊢ Candid.Takes (∀ (b : Nat), Option.map (fun x => x.number * 86400) (some { number := b / 86400 }) = some b)
-/
#guard_msgs in
instance : StableKey Day := .via (·.number * 86400) (fun time => some ⟨time / 86400⟩)
#guard_msgs in
instance : StableKey Day := .via (condition := "the beginning of a day") (·.number * 86400) (fun time => some ⟨time / 86400⟩)
-- And so has one that takes all values, if Lean does not see that. Or it proves it.
inductive Size where
  | small
  | large
def Size.of (n : Nat) : Except String Size := if n < 10 then .ok .small else .ok .large
/--
error: could not synthesize default value for parameter 'condition' using tactics
---
error: This conversion seems to refuse some values. If it does, say which ones it takes, as in `.via (condition := "32 bytes") …`: a `stable state` remembers that, so that a later version cannot demand something else of the values that are there. If it does not, prove that: `.via (condition := .all (by …)) …`.
⊢ Candid.Takes (∀ (a : Nat), ∃ b, Size.of a = Except.ok b)
-/
#guard_msgs in
instance : CandidType Size := .via (fun | .small => 0 | .large => 10) Size.of
#guard_msgs in
instance : CandidType Size := .via (condition := .all fun n => by unfold Size.of; split <;> exact ⟨_, rfl⟩) (fun | .small => 0 | .large => 10) Size.of
#guard (CandidType.type (α := Size)).key == (CandidType.type (α := Nat)).key
-- One of which Lean sees that need not.
#guard_msgs in
instance : CandidType Even := .via (·.half) (.ok ⟨·⟩)
#guard_msgs in
instance : StableKey Even := .via (·.half) (some ⟨·⟩)
-- Nor need one between types of which nothing is known.
structure Wrapped (α : Type) where
  value : α
#guard_msgs in
instance [StableKey α] : StableKey (Wrapped α) := .via (·.value) (some ⟨·⟩)
-- Or if the conversion tells cases apart.
inductive Side where
  | buy
  | sell
structure Price where
  amount : Nat
  side : Side
inductive Season where
  | spring
  | summer
  | autumn
  | winter
#guard_msgs in
instance : StableKey Side := .via (· matches .buy) fun isBuy => some (if isBuy then .buy else .sell)
#guard_msgs in
instance : StableKey Price := .via (fun p => (p.amount, p.side matches .buy)) (fun (amount, isBuy) => some { amount, side := if isBuy then .buy else .sell })
  (h := fun ⟨_, side⟩ => by cases side <;> rfl)
#guard_msgs in
instance : StableKey Season := .via (fun | .spring => (0 : Fin 4) | .summer => 1 | .autumn => 2 | .winter => 3)
  fun | 0 => some .spring | 1 => some .summer | 2 => some .autumn | 3 => some .winter

/-! ## Another instance than that of the declaration

It writes other bytes, so a map would not find its own keys, and an array would make something else of its elements. -/

structure Route where
  source : Nat
  target : Nat
  deriving CandidType, StableKey
stable state lengths : StableMap Route Nat
stable state closed : StableSet Route
stable state driven : StableArray Route
section
local instance byTarget : StableKey Route := .via (fun r => (r.target, r.source)) fun (target, source) => some { source, target }
local instance asPair : CandidType Route := .via (fun r => (r.target, r.source)) fun (target, source) => .ok { source, target }
/-- error: synthesized type class instance is not definitionally equal to expression inferred by typing rules, synthesized
  byTarget
inferred
  instStableKeyRoute -/
#guard_msgs in
example : Read (Option Nat) := lengths.get? { source := 1, target := 2 }
/-- error: synthesized type class instance is not definitionally equal to expression inferred by typing rules, synthesized
  byTarget
inferred
  instStableKeyRoute -/
#guard_msgs in
example : Read Bool := closed.contains { source := 1, target := 2 }
/-- error: synthesized type class instance is not definitionally equal to expression inferred by typing rules, synthesized
  asPair
inferred
  instCandidTypeRoute -/
#guard_msgs in
example : Write Unit := driven.push { source := 1, target := 2 }
end

/-! ## Parts -/

-- The positions in a part of an array could be those in the part, or those in the array. So it has no ranges.
section
variable (log : StableArray Nat)
#guard_msgs (drop info) in
#check_failure log.reverse[0...3]
#guard_msgs (drop info) in
#check_failure log[2...8][1...=3]
#guard_msgs (drop info) in
#check_failure log.reverse[*...*]
end

-- An array has no holes, so a part of it cannot be cleared, also not by way of the map that has its elements.
stable state log : StableArray Nat
/-- error: Field `part` from structure `IC.StableArray.Slice` is private -/
#guard_msgs in
def withHoles : Write Unit := log[0...2].part.clear

/-! ## `deriving StableKey` and `deriving OrderedKey` -/

/-- error: `Tests.StableRejected.Folder.mk`: `parent` has the type
  Option Folder
so `Tests.StableRejected.Folder` contains itself, which a key cannot -/
#guard_msgs in
structure Folder where
  parent : Option Folder
  deriving StableKey
/-- error: `Tests.StableRejected.Page.mk`: the type of `line` depends on another argument, which that of a part of a key cannot -/
#guard_msgs in
structure Page where
  lines : Nat
  line : Fin lines
  deriving StableKey
/-- error: `Tests.StableRejected.Measure.mk`: `value` has the type
  Float
which cannot be a part of a key. `deriving StableKey` or `StableKey.via` makes it one. (A number with a fractional part has no order that all of its values are in: `NaN` is neither less than another one nor equal to itself.) -/
#guard_msgs in
structure Measure where
  value : Float
  deriving StableKey
/-- error: `Tests.StableRejected.Tagged.mk`: `tags` has the type
  List String
which cannot be a part of a key. `deriving StableKey` or `StableKey.via` makes it one. Keys of a map in stable memory are small as a rule: maybe this should be in its values. -/
#guard_msgs in
structure Tagged where
  tags : List String
  deriving StableKey
/-- error: `Tests.StableRejected.Hidden.mk`: the argument `n` is implicit, so a key cannot have it -/
#guard_msgs in
inductive Hidden where
  | mk {n : Nat} (m : Nat)
  deriving StableKey
/-- error: `Tests.StableRejected.Claim.mk`: the argument `claim` is a type, so a key cannot have it -/
#guard_msgs in
structure Claim where
  claim : Prop
  deriving StableKey
/-- error: `Tests.StableRejected.Any` is not in `Type`, so its values cannot be keys -/
#guard_msgs in
inductive Any where
  | mk (α : Type) (m : Nat)
  deriving StableKey
/-- error: `Tests.StableRejected.Never` has no values, so a map cannot have keys of it -/
#guard_msgs in
inductive Never
  deriving StableKey
macro "declare_id" name:ident : command => `(
  structure Number where
    n : Nat
    deriving StableKey
  abbrev $name := Number)
/-- error: `Tests.StableRejected.Number` is a name that only the macro knows which declares this type. An upgrade knows the types in a key by their names, so the macro needs the name as an argument -/
#guard_msgs in
declare_id UserId
macro "declare_color" type:ident color:ident : command => `(
  inductive $type where
    | red
    | green
    | $color:ident
    deriving StableKey)
#guard_msgs in
declare_color Color blue
/-- error: `Tests.StableRejected.OtherColor` has two constructors with the name `red`, by which an upgrade knows them -/
#guard_msgs in
declare_color OtherColor red
/-- error: `Tests.StableRejected.Row` is a family of types, which cannot be keys -/
#guard_msgs in
inductive Row : Nat → Type where
  | empty : Row 0
  deriving StableKey
/-- error: the types of a `mutual` block cannot be keys -/
#guard_msgs in
mutual
inductive One where
  | next (n : Other)
  | none
  deriving StableKey
inductive Other where
  | next (n : One)
  deriving StableKey
end


/-- The newest come first, but not in a map. -/
structure Newest where
  time : Nat
  deriving StableKey
instance : Ord Newest := ⟨fun a b => compare b.time a.time⟩
/-- error: Lean cannot see that the order of the `Ord` instance of `Tests.StableRejected.Newest` is that of its bytes, which is the one of `deriving Ord`: the fields time, compared one after the other. The order in a map is that of the bytes. If it is the same order, make the instance with `deriving Ord`, or prove it with `OrderedKey.via` -/
#guard_msgs in
deriving instance OrderedKey for Newest

/-! ## Clauses -/

/-- error: There is a clause for this type already -/
#guard_msgs in
stable state twice : StableMap Nat Nat
  from (old : String) => old.length
  from (old : String) => 0
/-- error: The old values have the type that values have now. The type is all that tells the ones from the others. If a field means something else now, give it another name -/
#guard_msgs in
stable state notOld : StableMap Nat Nat
  from (old : Nat) => old + 1
/-- error: say what to make of an old value: `from (old : String) => …` -/
#guard_msgs in
stable state withoutResult : StableMap Nat Nat
  from (old : String)
/-- error: Type mismatch
  old
has type
  String
but is expected to have type
  Nat -/
#guard_msgs in
stable state wrongResult : StableMap Nat Nat
  from (old : String) => old
/-- error: Unknown identifier `_old` -/
#guard_msgs in
stable state withoutName : StableMap Nat Nat
  from (_ : Bool) => if _old then 1 else 0
/-- error: An old value is read as a Candid value, but `Nat → Nat` has no `CandidType` instance -/
#guard_msgs in
stable state noCandid : StableMap Nat Nat
  from (old : Nat → Nat) => old 1
/-- error: the elements of a set are found by their bytes, so they cannot change where they are. Give the new set another name, and copy what `former stable state elements : …` gives access to -/
#guard_msgs in
stable state elements : StableSet Nat
  from (old : String) => old.length
/-- error: the elements of a set are found by their bytes, so they cannot change where they are. Give the new set another name, and copy what `former stable "old elements" state elements : …` gives access to -/
#guard_msgs in
stable "old elements" state elements : StableSet Nat
  from (old : String) => old.length
/-- error: there is a clause `from state` already -/
#guard_msgs in
stable state twoStates : StableMap Nat Nat
  from state (old : Std.TreeMap Nat Nat)
  from state (old : Std.HashMap Nat Nat)
/-- error: The old variable has values of the type `String`, but a `StableMap Nat
  Nat` needs values of the type `Nat`: `from state (old : Std.TreeMap Nat String) => old.map fun _ value => (… : Nat)` -/
#guard_msgs in
stable state otherValues : StableMap Nat Nat
  from state (old : Std.TreeMap Nat String)
/-- error: The old variable has keys of the type `String`, but a `StableMap Nat
  Nat` needs keys of the type `Nat`: `from state (old : Std.HashMap String
  Nat) => old.toArray.map fun (key, value) => (… : Nat × Nat)` -/
#guard_msgs in
stable state otherKeys : StableMap Nat Nat
  from state (old : Std.HashMap String Nat)
/-- error: The old variable has elements of the type `String`, but a `StableSet
  Nat` needs elements of the type `Nat`: `from state (old : Array String) => old.map fun x => (… : Nat)` -/
#guard_msgs in
stable state otherPairs : StableSet Nat
  from state (old : Array String)
/-- error: The old variable is a `Std.TreeSet String
  compare`, whose elements cannot become those of a `StableArray
  String`. They can if it is an array or a list, with elements of the type `String`: `from state (old : Std.TreeSet
  String) => …` -/
#guard_msgs in
stable state otherCollection : StableArray String
  from state (old : Std.TreeSet String)
/-- error: What is made of the old variable has elements of the type `Char`, but a `StableArray
  Nat` needs elements of the type `Nat` -/
#guard_msgs in
stable state otherElements : StableArray Nat
  from state (old : String) => old.toList
/-- error: invalid {...} notation, structure type expected
  Nat -/
#guard_msgs in
stable state otherResult : StableMap Nat Nat
  from state (old : Std.TreeMap Nat String) => old.map fun _ text => { length := text.length }
/-- error: a `state` was in the heap, and had another type. If this was a `stable state` with another name, the declaration begins with `stable "name" state` -/
#guard_msgs in
stable state notInHeap : StableMap Nat Nat
  from state (old : StableMap Nat Nat)
/-- error: this clause is about one value, and not about all of them: `from (old : String) => …` -/
#guard_msgs in
stable state wholeMap : StableMap Nat Nat
  from (old : StableMap Nat String) => 0
/-- error: the type of what there was before must be complete -/
#guard_msgs in
stable state unknownBefore : StableMap Nat Nat
  from state (old : Std.TreeMap Nat _)
-- Lean looks at a clause several times, but warns once.
@[deprecated "Count them." (since := "2026-12-28")] def lengthOf (text : String) : Nat := text.length
/-- warning: `Tests.StableRejected.lengthOf` has been deprecated: Count them. -/
#guard_msgs in
stable state withWarning : StableMap Nat Nat
  from (old : String) => lengthOf old
/-- warning: `Tests.StableRejected.lengthOf` has been deprecated: Count them. -/
#guard_msgs in
stable state withAnotherWarning : StableMap Nat Nat
  from state (old : Std.TreeMap Nat String) => old.map fun _ text => lengthOf text
/-- error: only a `stable state` takes the entries of a `state`, and not a former one -/
#guard_msgs in
former stable state formerWithState : StableMap Nat Nat
  from state (old : Std.TreeMap Nat Nat)
/-- error: without a type the old entries are dropped, so there are no values to convert -/
#guard_msgs in
former stable state dropped
  from (old : String) => old.length

-- `{ text, valid }` can be a set as well, and Lean decides that before it knows the type.
def isName (text : String) : Bool := !text.isEmpty
structure Valid where
  text : String
  valid : isName text
  deriving StableKey
/-- error: What is made of the old variable needs the type of its elements, which Lean cannot find out here. Write it down for one of them, as in `(… : Valid ×
  Nat)` -/
#guard_msgs in
stable state unclear : StableMap Valid Nat
  from state (old : Std.TreeMap String Nat) => old.toArray.filterMap fun (text, n) => if valid : isName text then some ({ text, valid }, n) else none
stable state clear : StableMap Valid Nat
  from state (old : Std.TreeMap String Nat) => old.toArray.filterMap fun (text, n) => if valid : isName text then some (({ text, valid } : Valid), n) else none

/-! ## Names -/
macro "stable_state_with_a_long_name" : command => do
  -- Each of these letters has two bytes. With the namespace before them, that is one byte too many.
  let name := Lean.mkIdent (.mkSimple ("".pushn 'α' ((8193 - "Tests.StableRejected.".length) / 2)))
  `(stable state $name : StableMap Nat Nat)
/-- error: the name of a `stable state` can have 8192 bytes -/
#guard_msgs in
stable_state_with_a_long_name

stable state one : StableMap Nat Nat
/-- error: `Tests.StableRejected.one` has already been declared -/
#guard_msgs in
stable state one : StableMap Nat Nat
/-- error: `Tests.StableRejected.one` has already been declared -/
#guard_msgs in
state one : Nat := 0
former stable state begun
/-- error: there is a `stable state begun` already, maybe a former one. To drop an old one and begin again, give the new one another name, or drop the old one a version earlier -/
#guard_msgs in
stable state begun : StableMap Nat Nat
-- What the commands declare beside a variable or a structure can be there already.
def two.structure := 0
/-- error: `Tests.StableRejected.two.structure` has already been declared, and the declaration of `two` needs this name as well. Give one of the two another name -/
#guard_msgs in
stable state two : StableMap Nat Nat
def four.persistent := 0
/-- error: `Tests.StableRejected.four.persistent` has already been declared, and the declaration of `four` needs this name as well. Give one of the two another name -/
#guard_msgs in
state four : Nat := 0

-- An upgrade also has to find what is in the modules that this one imports.
private stable state _root_.Tests.StableImported.cache : StableMap Nat Nat
/-- error: the maps, sets or arrays `Tests.StableImported.cache` of the module `Tests.StableImported` and `Tests.StableImported.cache` of the module `Tests.StableRejected` have the same name, "Tests.StableImported.cache", under which an upgrade finds one of them. `stable "other" state` gives one of them another -/
#guard_msgs in
export_canister
-- A macro can declare two with the same name, which only Lean tells apart. The error has that name, without the marks that Lean adds to it.
macro "declares_total" : command => `(state total : Nat := 0)
/-- error: the variables `Tests.StableRejected.total` of the module `Tests.StableRejected` and `Tests.StableRejected.total` of the module `Tests.StableRejected` have the same name, "Tests.StableRejected.total", under which an upgrade finds one of them. Give one of them another name -/
#guard_msgs in
run_cmd Lean.withoutModifyingEnv do for command in [← `(declares_total), ← `(declares_total), ← `(export_canister)] do Lean.Elab.Command.elabCommand command
stable "Tests.StableImported.count" state three : StableMap Nat Nat
  from state (old : Std.TreeMap Nat Nat)
/-- error: the variables `Tests.StableImported.count` and `Tests.StableRejected.three` have the same name, "Tests.StableImported.count", under which an upgrade finds one of them. Give one of them another name -/
#guard_msgs in
export_canister

section
variable (α : Type) [CandidType α]
/-- error: the type of a `stable state` cannot depend on a `variable` -/
#guard_msgs in
stable state generic : StableMap Nat α
end

/-! ## Parameters and answers -/

/-- error: `@[query]`: the parameter `scores` has the type
  StableMap Nat Nat
which has no Candid type. Nobody can send what is in stable memory. The method can use the `stable state` itself, by its name -/
#guard_msgs in
@[query] def best (scores : StableMap Nat Nat) : Query (Option (Nat × Nat)) := scores.maxEntry?

/-- error: `@[query]`: the result has the type
  StableMap Nat Nat
which has no Candid type. `toArray` gives what is in it -/
#guard_msgs in
@[query] def everything : Query (StableMap Nat Nat) := return one
-- Also if it is only a part of the type, under another name.
/-- error: `@[query]`: the parameter `years` has the type
  Array Users
which has no Candid type. Nobody can send what is in stable memory. The method can use the `stable state` itself, by its name -/
#guard_msgs in
@[query] def countYears (years : Array Users) : Query Nat := return years.size
/-- error: `@[query]`: the result has the type
  Option Users
which has no Candid type. `toArray` gives what is in it -/
#guard_msgs in
@[query] def noUsers : Query (Option Users) := return none

/-! ## Regions -/
-- The structures are in region 253, and what is in the heap is in region 254 during an upgrade.
/--
error: could not synthesize default value for parameter '_free' using tactics
---
error: a program has the regions 0 to 252: the library keeps its own data in 253 and 254
⊢ 253 < 253
-/
#guard_msgs in
def mine : Region := region 253

deriving instance CandidType for StableImported.Options, StableImported.Folder

end Tests.StableRejected

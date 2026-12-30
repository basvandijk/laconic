import Std.Data.HashMap.Basic
import Std.Data.HashSet.Basic
import IC.Candid.Reference
import IC.Candid.Derive

/-!
Types of values that stay where they are when the canister is upgraded.

A `Schema` has what it takes to read a value later, when the program may have another type: the header of a Candid message
with such a value, and three things that Candid does not know. These are the names of fields and alternatives, of which a header
has only hashes, the conditions that Lean's types put on their values, and what a field is if it is missing.

`Known.changeTo` compares a type with the one that follows it. It is stricter than Candid's subtyping, which allows whatever two
parties can go on with that do not know of each other: there a field that the receiver does not know is dropped, and an optional
one of another type becomes `null`. Here both types are of one program, and what is dropped is lost. So

* a field may be new if it can be missing (`opt`) or has a default value, unless nobody can say what that is, and may not go away. One that
  is not needed any more gets the type `Reserved`, which says so. The version after that can leave it out;
* the value of an `opt` has to be kept too, and a type may become an `opt` of it;
* an alternative may be new, and may not go away;
* a condition may not be new, since nobody has checked it for the values that are there.

If nothing would get lost, the answer is how to make the new value of an old one (`Step`). This changes the bytes of its Candid form,
without a value in between, since the program that runs has neither of the two types if there have been others since.
-/

namespace IC.Candid

open _root_.Candid (Primitive Slot FieldId DecodeError hashFieldName)

/-! ## What is said of a type beside its Candid form -/

deriving instance CandidType for Condition

/-- The conditions on the values of a type, without those on their parts. -/
partial def Ty.conditions : Ty → List Condition
  | .where condition _ t => condition () :: t.conditions
  | .withDefault _ t | .parent _ t => t.conditions
  | .named _ _ _ body _ => (body ()).conditions
  | _ => []

/-- What a field of this type is if it is missing, in its Candid form, or `none` if it must not be missing. -/
partial def Ty.missing? : Ty → Option ByteArray
  -- If there is only one value, which has no bytes, nobody has to say which one the default value is.
  | .withDefault value t => value () <|> t.missing?.filter (·.isEmpty)
  | .where _ null t => if null () then t.missing? else none
  | .named _ _ _ body _ => (body ()).missing?
  | .parent _ t => t.missing?
  | .opt _ => some ⟨#[0]⟩
  | .prim .null | .prim .reserved => some .empty
  | _ => none

/-- The type without what is said of the place that it is at. What is said of its fields stays. -/
def Ty.unplaced : Ty → Ty
  | .where _ _ t | .withDefault _ t => t.unplaced
  | .parent fields t => .parent fields t.unplaced
  | t => t

/-- What a type is called, or "" if it has no name. -/
def Ty.name : Ty → String
  | .named name .. => name
  | .where _ _ t | .withDefault _ t | .parent _ t => t.name
  | _ => ""

/-- The type of the structure `name` in which some fields have other default values (`Ty.parent`). A structure whose Candid type is not that of its fields
(`CandidType.via`) stays as it is. -/
def Ty.withDefaults (changed : List (List (String × Label) × Ty)) (name : String) : Ty → Ty
  | .record fs => .record <| fs.map fun (l, t) =>
    match changed.filterMap fun (path, new) => if path.head? == some (name, l) then some (path.tail, new) else none with
    | [] => (l, t)
    | ([], new) :: _ =>
      let t := if let .withDefault _ t := t then t else t
      -- The bytes of the value are from the instance that its type has here. The parent can have another one. If that has another Candid type, it cannot
      -- read them.
      (l, match new with
        | .withDefault value new => .withDefault (if header [new] == header [t] then value else fun _ => none) t
        | _ => t)
    | inside => (l, .parent inside t)
  | t => t

/-- The type under its names, whose fields have the default values that they have in this place. -/
partial def Ty.bodyWithDefaults (t : Ty) : Ty := match t with
  | .where _ _ t | .withDefault _ t => t.bodyWithDefaults
  | .named _ _ _ body _ => (body ()).bodyWithDefaults
  | .parent changed t => t.bodyWithDefaults.withDefaults changed t.name
  | t => t

/-- A place in a value: the field or alternative with this id in an entry of the type table. The elements of a vector and the
value of an option have the id 0. The whole value has no such place. -/
abbrev Place := Option (Nat × FieldId)

/-- What is kept of the type of values. -/
structure Schema where
  /-- What a Candid message with such a value has before it. -/
  header : ByteArray
  /-- The names of fields and alternatives. -/
  names : List String
  /-- The conditions on the values at each place. -/
  conditions : List (Place × Condition)
  /-- What a field is if it is missing, in its Candid form. The others must not be missing. -/
  missing : List (Nat × FieldId × ByteArray)
  deriving BEq, Inhabited, CandidType

namespace Schema

/-- The schema of a type that the program has. -/
def of (type : Ty) : Schema :=
  -- Two types with other conditions or default values have two entries.
  let view : View := { bare := Ty.unplaced, key := (·.key (all := true)), body := Ty.bodyWithDefaults }
  let (slot, { entries, types, .. }) := (type.slot view).run {}
  let types := (types.mapIdx fun i t => (i, t.bodyWithDefaults)).toList
  let members := types.flatMap fun (i, t) => match t with
    | .opt t | .vec t => [(i, .id 0, t)]
    | .record fs | .variant fs => fs.map fun (l, t) => (i, l, t)
    | _ => []
  { header := headerOf entries [slot]
    names := (members.filterMap fun (_, l, _) => match l with
      | .name name => some name
      | .id _ => none).mergeSort.eraseReps
    conditions := type.conditions.map (none, ·) ++ members.flatMap fun (i, l, t) => t.conditions.map (some (i, l.fieldId), ·)
    missing := types.flatMap fun (i, t) => match t with
      | .record fs => fs.filterMap fun (l, t) => t.missing?.map (i, l.fieldId, ·)
      | _ => [] }

/-- A schema whose header has been read. -/
structure Known where
  schema : Schema
  table : Table
  type : Slot
  deriving Inhabited

def read (schema : Schema) : Except String Known := do
  let { table, types, .. } ← (readHeader schema.header).mapError fun e => s!"a schema cannot be read: {e.message}"
  let some type := types[0]? | throw "a schema has no type"
  return { schema, table, type }

namespace Known
variable (known : Known)

def conditionsAt (place : Place) : List Condition := known.schema.conditions.filterMap fun (p, condition) => if p == place then some condition else none

def missing? (entry : Nat) (id : FieldId) : Option ByteArray :=
  (known.schema.missing.find? fun (e, i, _) => e == entry && i == id).map (·.2.2)

def nameOf (id : FieldId) : String := (known.schema.names.find? (hashFieldName · == id)).getD (toString id)

/-- A type for a message. -/
partial def shown (t : Slot) (depth : Nat := 3) : String :=
  match t with
  | .primitive p => primitiveName p
  | .ref i => if depth = 0 then "…" else match known.table[i]! with
    | .opt t => s!"opt {shown t (depth - 1)}"
    | .vec (.primitive .nat8) => "blob"
    | .vec t => s!"vec {shown t (depth - 1)}"
    | .record fs => "record {" ++ fields fs ++ "}"
    | .variant fs => "variant {" ++ fields fs ++ "}"
    | .func arguments results annotations =>
      let annotations := annotations.toList.map fun | .query => " query" | .oneway => " oneway" | .compositeQuery => " composite_query"
      s!"func {types arguments} -> {types results}{String.join annotations}"
    | .service methods => s!"service \{{members (methods.toList.map fun (name, t) => s!"{name} : {shown t (depth - 1)}")}}"
    | e => e.kind
where
  members (texts : List String) : String := if texts.isEmpty then "" else s!" {"; ".intercalate texts} "
  fields (fs : Array (FieldId × Slot)) : String := members <| fs.toList.map fun
    | (id, .primitive .null) => known.nameOf id
    | (id, t) => s!"{known.nameOf id} : {shown t (depth - 1)}"
  types (ts : Array Slot) : String := s!"({", ".intercalate (ts.toList.map (shown · (depth - 1)))})"

/-- How deep a type has to be shown so that it does not look like another one: as deep as usual, or up to twice as deep. -/
def depthApart (t : Slot) (other : Known) (u : Slot) : Nat :=
  [3, 4, 5, 6].find? (fun depth => known.shown t depth != other.shown u depth) |>.getD 3

def isOption : Slot → Bool
  | .ref i => (known.table[i]! matches .opt _)
  | .primitive _ => false

/-! ### Is it the same type? -/

/-- What comparing two types has come to. -/
private structure Compared where
  /-- The pairs of entries that have been compared, or are being compared. -/
  seen : Std.HashSet (Nat × Nat) := {}
  differences : Array String := #[]

private abbrev CompareM := StateT Compared Option

/-- Notes which conditions only one of the two has. -/
private def compareConditions (old new : Known) (p q : Place) : CompareM Unit := do
  let (had, has) := (old.conditionsAt p, new.conditionsAt q)
  let note (difference : String) : CompareM Unit := modify fun c => { c with differences := c.differences.push difference }
  for condition in has do
    unless had.contains condition do note s!"with a condition that they did not have: {condition.shownBeside had}"
  for condition in had do
    unless has.contains condition do note s!"without the condition that they had: {condition.shown}"

/-- Goes through both types at once. It fails if they have other fields or alternatives, and notes what else is different. -/
private partial def compare (old new : Known) (s t : Slot) : CompareM Unit := do
  let all (ss ts : Array Slot) : CompareM Unit := do
    guard (ss.size == ts.size)
    for s in ss, t in ts do compare old new s t
  let members (i j : Nat) (fs gs : Array (FieldId × Slot)) : CompareM Unit := do
    guard (fs.map (·.1) == gs.map (·.1))
    for (id, s) in fs, (_, t) in gs do
      compareConditions old new (some (i, id)) (some (j, id))
      compare old new s t
  match s, t with
  | .primitive p, .primitive q => guard (p == q)
  | .ref i, .ref j =>
    if (← get).seen.contains (i, j) then return
    modify fun c => { c with seen := c.seen.insert (i, j) }
    match old.table[i]!, new.table[j]! with
    | .opt s, .opt t | .vec s, .vec t => members i j #[(0, s)] #[(0, t)]
    | .record fs, .record gs =>
      members i j fs gs
      for (id, s) in fs, (_, t) in gs do
        let (had, has) := (old.missing? i id, new.missing? j id)
        unless had == has do
          -- An `Option` without a default value is `none`. If it must not be missing, it has one that nobody can say, or there is a condition.
          let hasNone (known : Known) (t : Slot) (value? : Option ByteArray) : Bool := value? == if known.isOption t then some ⟨#[0]⟩ else none
          let difference := if hasNone old s had then s!"with a default value of `{old.nameOf id}`, for which they had none"
            else if hasNone new t has then s!"without the default value that `{old.nameOf id}` had" else s!"with another default value of `{old.nameOf id}`"
          modify fun c => { c with differences := c.differences.push difference }
    | .variant fs, .variant gs => members i j fs gs
    | .func args rets annotations, .func args' rets' annotations' =>
      guard (annotations == annotations')
      all args args'
      all rets rets'
    | .service ms, .service ms' =>
      guard (ms.map (·.1) == ms'.map (·.1))
      all (ms.map (·.2)) (ms'.map (·.2))
    | _, _ => failure
  | _, _ => failure

/-- What a type with the same fields and alternatives has different beside them: conditions and default values. The order of the fields is not a
difference, and it makes none whether a type that occurs twice has one entry or two. It is `none` if the fields or alternatives are not the same. -/
def differences? (old new : Known) : Option (Array String) :=
  ((do compareConditions old new none none; compare old new old.type new.type : CompareM Unit).run {}).map (·.2.differences)

def same (old new : Known) : Bool := old.differences? new == some #[]

end Known

/-! ## Changes -/

/-- What becomes of an old value. -/
inductive Change where
  /-- It stays as it is. Its type is needed to find its end. -/
  | keep (old : Slot)
  /-- Nothing is left of it: the new type is `reserved`. -/
  | drop (old : Slot)
  /-- A `nat` becomes an `int`. -/
  | toInt
  /-- What has no bytes becomes something that is always the same: an option without a value, or a structure in which all fields can be missing. -/
  | new (bytes : ByteArray)
  /-- What was no option becomes the value of one. -/
  | toSome (change : Change)
  /-- That of a type with parts, which has a number, since the type can contain itself. -/
  | parts (number : Nat)
  deriving Inhabited

/-- What becomes of the parts of an old value. -/
inductive Parts where
  | opt (value : Change)
  | vec (element : Change)
  /-- For the fields of both records, in the order of their ids: the change of an old one, or the bytes of a new one. -/
  | record (fields : Array (Change ⊕ ByteArray))
  /-- For each alternative its place among the new ones, and the change of its value. -/
  | variant (alternatives : Array (Nat × Change))
  deriving Inhabited

/-- What becomes of the values of a type when another one takes its place. -/
structure Step where
  /-- What the old values are read with. -/
  table : Table
  common : Common
  change : Change
  parts : Array Parts

/-! ### Comparing types -/

namespace Comparison

structure State where
  /-- The pairs of entries that have been compared, or are being compared, with the numbers of their changes. -/
  seen : Std.HashMap (Nat × Nat) Nat := {}
  /-- The changes by their numbers, each with the old entry. -/
  parts : Array (Nat × Parts) := #[]
  /-- What would get lost, the last one first. -/
  losses : List String := []
  /-- The maps and sets, the last one first: where each is, whether it is a map, and what becomes of it. -/
  distinct : List (List String × Bool × Change) := []
  /-- Where the keys of the maps and the elements of the sets are. -/
  keys : List (List String) := []
  /-- Fields that can be missing in the new type. -/
  givenUp : List FieldId := []
  /-- Can a new field have had a default value that it does not have any more? -/
  hadDefaults : Bool := false

abbrev M := StateM State

/-- Where a value is, such as `owner.subaccount`, from the inside to the outside. -/
abbrev Path := List String

/-- Has a value of this type nothing that could get lost? -/
def isNothing : Slot → Bool
  | .primitive .null | .primitive .reserved | .primitive .empty => true
  | _ => false

/-- Can two different values become the same one? That is so if a part of them gets lost. -/
partial def isLossy (parts : Array (Nat × Parts)) (change : Change) : Bool := (visit change).run' #[]
where
  visit : Change → StateM (Array Nat) Bool
    | .drop s => return !isNothing s
    | .toSome change => visit change
    | .parts number => do
      if (← get).contains number then return false
      modify (·.push number)
      match parts[number]!.2 with
      | .opt change | .vec change => visit change
      | .record fields => fields.anyM fun
        | .inl change => visit change
        | .inr _ => return false
      | .variant alternatives => alternatives.anyM fun (_, change) => visit change
    | .keep _ | .toInt | .new _ => return false

def Path.shown (path : Path) : String :=
  let place := path.foldl (init := "") fun inner part => if inner.isEmpty || inner.startsWith "[]" then part ++ inner else s!"{part}.{inner}"
  if place.isEmpty then "the value" else s!"`{place}`"

def lose (path : Path) (text : String) : M Unit := modify fun s => { s with losses := s!"{path.shown} {text}" :: s.losses }

/-- Notes that keys which were different could be the same one now. -/
def loseKeys : M Unit := do
  let { parts, distinct, .. } ← get
  let partsOf : Change → Option Parts
    | .parts number => some parts[number]!.2
    | _ => none
  for (path, isMap, change) in distinct.reverse do
    let some (.vec element) := partsOf change | continue
    let key := if !isMap then element else match partsOf element with
      | some (.record fields) => (fields[0]?.bind (·.getLeft?)).getD element
      | _ => element
    if isLossy parts key then
      lose path s!"is a {if isMap then "map whose keys" else "set whose elements"} could be equal now, since a part of them is gone or `Reserved`"

variable (old new : Known)

mutual

/-- Compares the types `s` and `t`. The old values satisfy the conditions `had`, and the new type is at `place`. A value can become an option, but
not an option of an option: which of the two would be `none`? -/
partial def value (path : Path) (s : Slot) (had : List Condition) (t : Slot) (place : Place) : M Change := do
  -- There is no such value.
  if s matches .primitive .empty then return .keep s
  -- A condition on an option is not one on the value in it, even if it is put in the same words.
  let checked := if new.isOption t && !old.isOption s then [] else had
  for condition in new.conditionsAt place do
    if !checked.contains condition then
      lose path s!"has to satisfy a condition now that the values which are there were not checked for: {condition.shownBeside checked}"
  let changed : M Change := do
    let depth := old.depthApart s new t
    lose path s!"was {old.shown s depth} and is {new.shown t depth} now"
    return .keep s
  match s, t with
  | _, .primitive .reserved => return .drop s
  | .primitive p, .primitive q =>
    if p == q || p == .reserved && q == .null then return .keep s else if p == .nat && q == .int then return .toInt else changed
  | .ref i, .primitive q => match q, old.table[i]! with
    | .principal, .service _ => return .keep s
    | .null, .record fs =>
      let { givenUp, .. } ← get
      if fs.all fun (id, t) => isNothing t || givenUp.contains id then return .new .empty else changed
    | _, _ => changed
  | s, .ref j =>
    let numbered (i : Nat) (compare : M Parts) : M Change := do
      if let some number := (← get).seen[(i, j)]? then return .parts number
      let number := (← get).parts.size
      modify fun s => { s with seen := s.seen.insert (i, j) number, parts := s.parts.push (i, default) }
      let parts ← compare
      modify fun s => { s with parts := s.parts.set! number (i, parts) }
      return .parts number
    let option (t : Slot) : M Change := do
      if isNothing s then return .new ⟨#[0]⟩
      if isNothing t || new.isOption t then changed else return .toSome (← value path s had t (some (j, 0)))
    match s, new.table[j]! with
    | .ref i, u => match old.table[i]!, u with
      | .opt s, .opt t =>
        if new.isOption t && !old.isOption s then changed else
          numbered i do return .opt (← value path s (old.conditionsAt (some (i, 0))) t (some (j, 0)))
      | .vec s, .vec t => do
        let inside := "[]" :: path
        let isMap? := (new.conditionsAt place).findSome? fun condition =>
          if condition == noKeyTwice then some true else if condition == noElementTwice then some false else none
        if let some isMap := isMap? then modify fun s => { s with keys := (if isMap then "0" :: inside else inside) :: s.keys }
        let change ← numbered i do return .vec (← value inside s (old.conditionsAt (some (i, 0))) t (some (j, 0)))
        if let some isMap := isMap? then modify fun s => { s with distinct := (path, isMap, change) :: s.distinct }
        return change
      | .record fs, .record gs => numbered i do return .record (← fields path i j fs.toList gs.toList #[])
      | .variant fs, .variant gs => numbered i do return .variant (← fs.mapM fun (id, s) => do
          let path := old.nameOf id :: path
          if let some place := gs.findIdx? (·.1 == id) then
            return (place, ← value path s (old.conditionsAt (some (i, id))) gs[place]!.2 (some (j, id)))
          unless s matches .primitive .empty do lose path "is a case that is not there any more, and there may be values of it"
          return (0, .keep s))
      | _, .opt t => option t
      | .func .., .func .. | .service _, .service _ => if isSubtype ⟨old.table, s⟩ ⟨new.table, t⟩ then return .keep s else changed
      | _, _ => changed
    | .primitive _, .opt t => option t
    | .primitive _, .record gs => if !isNothing s then changed else do
      let added ← fields path 0 j [] gs.toList #[]
      return .new (added.foldl (init := .empty) fun bytes field => match field with | .inl _ => bytes | .inr value => bytes ++ value)
    | .primitive _, _ => changed

/-- Compares the fields of two records, both in ascending order. -/
partial def fields (path : Path) (i j : Nat) (fs gs : List (FieldId × Slot)) (changes : Array (Change ⊕ ByteArray)) :
    M (Array (Change ⊕ ByteArray)) := do
  match fs, gs with
  | [], [] => return changes
  | (id, s) :: fs, [] => without id s fs []
  | [], (id, t) :: gs => added id t [] gs
  | (id, s) :: fs', (id', t) :: gs' =>
    if id < id' then without id s fs' gs
    else if id' < id then added id' t fs gs'
    -- A field that was `Reserved` is as good as none.
    else if isNothing s && !same s t then added id t fs' gs'
    else
      let change ← value (old.nameOf id :: path) s (old.conditionsAt (some (i, id))) t (some (j, id))
      fields path i j fs' gs' (changes.push (.inl change))
where
  same : Slot → Slot → Bool
    | .primitive p, .primitive q => p == q
    | _, _ => false
  without (id : FieldId) (s : Slot) (fs gs : List (FieldId × Slot)) : M (Array (Change ⊕ ByteArray)) := do
    if isNothing s || (← get).givenUp.contains id then return ← fields path i j fs gs changes
    let place := old.nameOf id :: path
    let isInKey := (← get).keys.any (·.isSuffixOf place)
    lose place <| s!"of the type {old.shown s} is not there any more" ++ if isInKey then
      ", and two keys or elements could be equal without it" else ". If it is not needed, give it the type `Reserved`"
    -- If keys have this type as well, it is not compared once more for them. Then `loseKeys` has to know of it.
    fields path i j fs gs (if isInKey then changes else changes.push (.inl (.drop s)))
  added (id : FieldId) (t : Slot) (fs gs : List (FieldId × Slot)) : M (Array (Change ⊕ ByteArray)) := do
    match new.missing? j id with
    | some value => fields path i j fs gs (if value.isEmpty then changes else changes.push (.inr value))
    | none =>
      if (← get).hadDefaults then return ← fields path i j fs gs changes
      let constant := "a default value that neither depends on other fields nor is made by a tactic"
      let remedy := if new.isOption t then s!"They cannot have `none` there, because of a condition or a default value. In a structure, {constant} will do" else
        s!"It needs an `Option` as its type or, in a structure, {constant}"
      lose (new.nameOf id :: path) s!"is a new field, which the values that are there do not have. {remedy}"
      fields path i j fs gs changes

end

/-! What stays the same as a whole is copied as a whole. -/

/-- Does this change nothing, if those of the numbered ones that `none` has do not? -/
def _root_.IC.Candid.Schema.Change.isNone (none : Array Bool) : Change → Bool
  | .keep _ => true
  | .parts number => none[number]!
  | .drop s => isNothing s
  | _ => false

/-- Which of the numbered changes change nothing? Those that come down only to others like them. -/
partial def unchanged (parts : Array (Nat × Parts)) (none : Array Bool) : Array Bool :=
  let next := parts.mapIdx fun i (_, parts) => none[i]! && match parts with
    | .opt change | .vec change => change.isNone none
    | .record fields => fields.all fun
      | .inl change => change.isNone none
      | .inr _ => false
    | .variant alternatives => (alternatives.mapIdx fun i (place, change) => i == place && change.isNone none).all id
  if next == none then none else unchanged parts next

end Comparison

/-- The fields that are `Reserved`, wherever they are. -/
def Known.reserved (known : Known) : List FieldId := known.table.toList.flatMap fun
  | .record fields => fields.toList.filterMap fun (id, t) => if t == .primitive .reserved then some id else none
  | _ => []

/-- What becomes of the values of a type when the type `new` takes its place, or what would get lost. Fields that are `givenUp` can be missing in it: a type
in between could have made them `Reserved`. And if it says so, one in between could have had a default value for a new field (`hadDefaults`). -/
def Known.changeTo (old new : Known) (givenUp : List FieldId := []) (hadDefaults : Bool := false) : Except (List String) Step :=
  let compare : Comparison.M Change := do
    let change ← Comparison.value old new [] old.type (old.conditionsAt none) new.type none
    Comparison.loseKeys
    return change
  let (change, { parts, losses, .. }) := compare.run { givenUp, hadDefaults }
  if !losses.isEmpty then .error losses.reverse else
  let same := Comparison.unchanged parts (.replicate parts.size true)
  let rec simple : Change → Change
    | .parts number => if same[number]! then .keep (.ref parts[number]!.1) else .parts number
    | .toSome change => .toSome (simple change)
    | change => change
  .ok {
    table := old.table
    common := { memory := .new [], dear := 0, strict := true }
    change := simple change
    parts := parts.map fun (_, parts) => match parts with
      | .opt change => .opt (simple change)
      | .vec change => .vec (simple change)
      | .record fields => .record (fields.map fun
        | .inl change => .inl (simple change)
        | .inr value => .inr value)
      | .variant alternatives => .variant (alternatives.map fun (place, change) => (place, simple change)) }

/-- If values of the type `old` have become ones of the type `between`, by any number of such changes, one after the other: which part have they lost that the
type `new` has a place for? A part is lost if its type became `Reserved`. After that it can be missing. -/
partial def Known.lost? (old between new : Known) : Option Comparison.Path := (visit [] old.type between.type new.type).run' #[]
where
  inOption (known : Known) : Slot → Slot
    | .ref i => match known.table[i]! with
      | .opt t => t
      | _ => .ref i
    | t => t
  visit (path : Comparison.Path) (s : Slot) (t? u? : Option Slot) : StateM (Array (Nat × Slot × Slot)) (Option Comparison.Path) := do
    -- What there is for values of the type `s`: they can have become the ones of an option.
    let place (known : Known) (t? : Option Slot) := (if old.isOption s then t? else t?.map (inOption known)).filter (· != .primitive .reserved)
    let some u := place new u? | return none
    if Comparison.isNothing s then return none
    let some t := place between t? | return path
    let .ref i := s | return none
    if (← get).contains (i, t, u) then return none
    modify (·.push (i, t, u))
    match old.table[i]!, t, u with
    | .opt s, t, u => visit path s (inOption between t) (inOption new u)
    | node, .ref j, .ref k => match node, between.table[j]!, new.table[k]! with
      | .vec s, .vec t, .vec u => visit ("[]" :: path) s t u
      | .record fs, .record gs, .record hs | .variant fs, .variant gs, .variant hs =>
        let typeOf (members : Array (FieldId × Slot)) (id : FieldId) : Option Slot := (members.find? (·.1 == id)).map (·.2)
        fs.findSomeM? fun (id, s) => visit (old.nameOf id :: path) s (typeOf gs id) (typeOf hs id)
      | _, _, _ => return none
    | _, _, _ => return none

/-! ### Changing values -/

/-- How many values a value may consist of: no less than there is room for. It is the largest number that Lean has no object for where
addresses have 32 bits. -/
def _root_.IC.Candid.storedFuel : Nat := 2 ^ 31 - 1

/-- What has been made of an old value: the bytes before it and those of the new one. -/
inductive Changed where
  /-- `pos` is where the old value ends. -/
  | ok (pos : Nat) (bytes : ByteArray)
  | error (e : DecodeError)
  deriving Inhabited

namespace Step

mutual

/-- Appends the new value for the old one at `pos`. -/
partial def value (step : @& Step) (input : @& Input) (change : @& Change) (pos : Nat) (bytes : ByteArray) : Changed :=
  match change with
  | .keep t => match skip input t 0 pos storedFuel with
    | .ok next _ => .ok next (input.bytes.copySlice pos bytes bytes.size (next - pos) (exact := false))
    | .error e => .error e
  | .drop t => match skip input t 0 pos storedFuel with
    | .ok next _ => .ok next bytes
    | .error e => .error e
  | .toInt => match readNat input.bytes pos with
    | .ok n next => .ok next (pushInt n bytes)
    | .error e => .error e
  | .new value => .ok pos (bytes ++ value)
  | .toSome change => step.value input change pos (bytes.push 1)
  | .parts number => match step.parts[number]! with
    | .opt change => match readByte input.bytes pos with
      | .ok 0 pos => .ok pos (bytes.push 0)
      | .ok 1 pos => step.value input change pos (bytes.push 1)
      | .ok tag _ => .error (notAnOptTag pos tag)
      | .error e => .error e
    | .vec change => match readCount input.bytes pos with
      | .ok n pos => step.elements input change n pos (pushNat n bytes)
      | .error e => .error e
    | .record changes => step.fields input changes 0 pos bytes
    | .variant alternatives => match readNat input.bytes pos with
      | .ok index next => match alternatives[index]? with
        | some (place, change) => step.value input change next (pushNat place bytes)
        | none => .error (variantIndexOutOfRange pos index alternatives.size)
      | .error e => .error e

/-- As in `skipElements`, this has to be a function that calls itself last. -/
partial def elements (step : @& Step) (input : @& Input) (change : @& Change) (n pos : Nat) (bytes : ByteArray) : Changed :=
  if n = 0 then .ok pos bytes else match step.value input change pos bytes with
  | .ok pos bytes => step.elements input change (n - 1) pos bytes
  | .error e => .error e

partial def fields (step : @& Step) (input : @& Input) (changes : @& Array (Change ⊕ ByteArray)) (next pos : Nat) (bytes : ByteArray) : Changed :=
  if h : next < changes.size then match changes[next] with
    | .inl change => match step.value input change pos bytes with
      | .ok pos bytes => step.fields input changes (next + 1) pos bytes
      | .error e => .error e
    | .inr value => step.fields input changes (next + 1) pos (bytes ++ value)
  else .ok pos bytes

end

/-- Does it leave all values as they are? -/
def isNone (step : Step) : Bool := step.change matches .keep _

@[noinline] def bytesAfterValue (pos size : Nat) : DecodeError :=
  { position := pos, rejection := .bytesAfterValues, message := s!"{size - pos} bytes after the value" }

/-- The new value for the old one whose bytes are those from `start` on. -/
def run (step : Step) (bytes : ByteArray) (start : Nat) : Except DecodeError ByteArray :=
  let size := bytes.size
  match step.value { bytes, table := step.table, common := step.common, room := 0 } step.change start (.emptyWithCapacity (size - start + 32)) with
  | .ok pos new => if pos = size then .ok new else .error (bytesAfterValue pos size)
  | .error e => .error e

end Step
end Schema
end IC.Candid

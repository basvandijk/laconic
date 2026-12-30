/-
Type tables, which have one entry for all places where a type is. So two types must not be taken for the same one if they are not, whatever their
parameters are (`Ty.named`, `Ty.key`): types, values that have a text, and what has none, such as a function, an instance or a type inside of a value.
Nor must a type that has two instances, with other ones for its parts.

`tables` puts such types into each other while it runs, and compares what the tables say with what the types say themselves.
-/
import IC.Candid.Schema
import Tests.Random

namespace Tests.Types

open IC IC.Candid
open _root_.Candid (Slot FieldId)

/-! ## Types with parameters of all kinds -/

/-- A type with its instance, as a value. -/
structure Chosen where
  type : Type
  instance_ : CandidType type
instance (a : Chosen) : CandidType a.type := a.instance_

/-- A function from types to types, as a value. -/
structure Maker where
  apply : Type → Type
  instance_ : (α : Type) → [CandidType α] → CandidType (apply α)
instance (f : Maker) (α : Type) [CandidType α] : CandidType (f.apply α) := f.instance_ α

structure Box (α : Type) where
  content : α
  deriving CandidType
structure Both (α β : Type) where
  first : α
  second : β
  deriving CandidType
structure Page (α : Type) (most : Nat) where
  items : Array α
  few : items.size ≤ most
  next : Option α
  deriving CandidType
structure Setting (α : Type) [Inhabited α] where
  value : α := default
  deriving CandidType
structure Given (α : Type) [CandidType α] where
  content : α
  deriving CandidType
/-- With an instance for another type than a parameter, so none of the parameters says which one it is. -/
structure Packed (α : Type) [CandidType (Array α)] where
  contents : Array α
  deriving CandidType
structure Holder (a : Chosen) where
  content : a.type
  deriving CandidType
structure Applied (f : Maker) (α : Type) where
  content : f.apply α
  deriving CandidType
-- Those that contain themselves, also as a parameter of another type.
inductive Tree (a : Chosen) where
  | leaf (value : a.type)
  | node (children : Array (Tree a)) (first : Option (Box (Tree a)))
  deriving CandidType
inductive Rose (α : Type) (n : Nat) where
  | leaf (value : α) (small : 2 < n)
  | node (children : Array (Both (Rose α n) α))
  deriving CandidType
inductive Chain (α : Type) (a : Chosen) where
  | done
  | link (first : α) (value : a.type) (rest : Chain α a)
  deriving CandidType
structure Nest (a : Chosen) where
  value : a.type
  chain : Chain (Nest a) a
  deriving CandidType
mutual
inductive Even (a : Chosen) (n : Nat) where
  | zero (value : a.type)
  | next (before : Odd a n)
inductive Odd (a : Chosen) (n : Nat) where
  | next (before : Even a n) (all : Array (Box (Even a n)))
end
deriving instance CandidType for Even, Odd
-- One whose instance is derived twice, and one whose instance has another one as a parameter, since that is a `variable`.
structure Amount where
  value : Int
structure Bill where
  amount : Amount
@[reducible] def Amount.asNat : CandidType Amount := .via (·.value.toNat) (.ok ⟨·⟩)
@[reducible] def Amount.asInt : CandidType Amount := .via (·.value) (.ok ⟨·⟩)
namespace WithNat
attribute [local instance] Amount.asNat
deriving instance CandidType for Bill
end WithNat
namespace WithInt
attribute [local instance] Amount.asInt
deriving instance CandidType for Bill
end WithInt
section
variable [CandidType Amount]
structure Line (α : Type) where
  item : Both Amount α
  deriving CandidType
inductive Lines where
  | none
  | one (item : Both Amount Lines)
  deriving CandidType
end
-- A `variable` that is about another one can become a parameter as well: if its class says which one that is …
class Counted (unit : outParam Type) extends CandidType Amount
section
variable {unit : Type} [Counted unit]
structure Row (α : Type) where
  item : Both Amount α
  deriving CandidType
end
-- … if the other one is only in the name of an abbreviation …
abbrev CandidFor (_ : Type) := CandidType Amount
section
variable {α : Type} [CandidFor α]
structure Seat (β : Type) where
  item : Both Amount β
  deriving CandidType
end
#guard (@instCandidTypeSeat Nat Amount.asNat Nat _).type.key != (@instCandidTypeSeat Nat Amount.asInt Nat _).type.key
-- … or in what an instance takes itself.
section
variable {α : Type} [Inhabited α] [∀ [Inhabited α], CandidType Amount]
structure Ticket (β : Type) where
  item : Both Amount β
  deriving CandidType
end
#guard (@instCandidTypeTicket Nat _ Amount.asNat Nat _).type.key != (@instCandidTypeTicket Nat _ Amount.asInt Nat _).type.key
-- One that a type does not use makes no difference to it. The texts of types in one another would grow with each level, and a `state` could not be saved.
section
variable {m : Type → Type} [Monad m] [CandidType Amount]
structure Plain (α : Type) where
  item : Both Nat α
  deriving CandidType
inductive Plains where
  | none
  | one (item : Both Nat Plains)
  deriving CandidType
end
#guard (CandidType.type (Plain Nat)).key.endsWith "»(nat)" && (CandidType.type Plains).key.endsWith "»"
-- If types that are declared together have such an instance, each one has the bodies of all of them. For a large block Lean would need too long to elaborate
-- these again for each type. For this one that would take more than 60,000 heartbeats, and it takes less than 32,000.
section
variable [CandidType Amount]
open Lean Elab Command in
run_cmd do
  let name (i : Nat) := s!"Part{i % 14}"
  let types := (List.range 14).map fun i => s!"inductive {name i} (α : Type) where | none | some (amount : Both Amount α) (next : Option ({name (i + 1)} α))
    (others : Option ({name (i + 4)} α)) (numbers texts : Array Nat)"
  for command in [s!"mutual {"\n".intercalate types} end",
      s!"set_option maxHeartbeats 45000 in deriving instance CandidType for {", ".intercalate ((List.range 14).map name)}"] do
    elabCommand (← ofExcept (Parser.runParserCategory (← getEnv) `command command))
end
#guard (@instCandidTypePart0 Amount.asNat Nat _).type.key != (@instCandidTypePart0 Amount.asInt Nat _).type.key

/-! ## One of these types -/

mutual
/-- Says which type is meant. -/
inductive Choice where
  | nat | int | text
  | array (a : Choice)
  | option (a : Choice)
  | box (a : Choice)
  | both (a b : Choice)
  | page (a : Choice) (most : Nat)
  | setting (value : Nat)
  | given (a : Choice)
  /-- Arrays of `a` are to have the Candid type of `b`. -/
  | packed (a b : Choice)
  | holder (a : Choice)
  | applied (f : Function) (a : Choice)
  | tree (a : Choice)
  | rose (a : Choice) (n : Nat)
  | chain (a b : Choice)
  | nest (a : Choice)
  | even (a : Choice) (n : Nat)
  | odd (a : Choice) (n : Nat)
  /-- An amount in these is a `nat` or an `int`. -/
  | bill (isNat : Bool)
  | line (isNat : Bool) (a : Choice)
  | lines (isNat : Bool)
  | row (isNat : Bool) (a : Choice)
/-- And which function. -/
inductive Function where
  | option
  | array
  | box
  | always (a : Choice)
  | besides (a : Choice)
  | applied (f : Function)
end
deriving instance Repr for Choice, Function
instance : Inhabited Choice := ⟨.nat⟩
instance : Inhabited Function := ⟨.option⟩

def chosen (α : Type) [i : CandidType α] : Chosen := ⟨α, i⟩

mutual
def Choice.get : Choice → Chosen
  | .nat => chosen Nat
  | .int => chosen Int
  | .text => chosen String
  | .array a => chosen (Array a.get.type)
  | .option a => chosen (Option a.get.type)
  | .box a => chosen (Box a.get.type)
  | .both a b => chosen (Both a.get.type b.get.type)
  | .page a most => chosen (Page a.get.type most)
  | .setting value => chosen (@Setting Nat ⟨value⟩)
  | .given a => chosen (Given a.get.type)
  | .packed a b => chosen (@Packed a.get.type { (inferInstance : CandidType (Array a.get.type)) with type := b.get.instance_.type })
  | .holder a => chosen (Holder a.get)
  | .applied f a => chosen (Applied f.get a.get.type)
  | .tree a => chosen (Tree a.get)
  | .rose a n => chosen (Rose a.get.type n)
  | .chain a b => chosen (Chain a.get.type b.get)
  | .nest a => chosen (Nest a.get)
  | .even a n => chosen (Even a.get n)
  | .odd a n => chosen (Odd a.get n)
  | .bill isNat => ⟨Bill, if isNat then WithNat.instCandidTypeBill else WithInt.instCandidTypeBill⟩
  | .line isNat a => ⟨Line a.get.type, @instCandidTypeLine (if isNat then Amount.asNat else Amount.asInt) _ _⟩
  | .lines isNat => ⟨Lines, @instCandidTypeLines (if isNat then Amount.asNat else Amount.asInt)⟩
  | .row isNat a => ⟨Row a.get.type, if isNat then @instCandidTypeRow Nat { Amount.asNat with } _ _ else @instCandidTypeRow Int { Amount.asInt with } _ _⟩
def Function.get : Function → Maker
  | .option => ⟨Option, fun _ => inferInstance⟩
  | .array => ⟨Array, fun _ => inferInstance⟩
  | .box => ⟨Box, fun _ => inferInstance⟩
  | .always a => ⟨fun _ => a.get.type, fun _ => inferInstance⟩
  | .besides a => ⟨fun α => Both α a.get.type, fun _ => inferInstance⟩
  | .applied f => ⟨fun α => Applied f.get α, fun _ => inferInstance⟩
end

def Choice.type (choice : Choice) : Ty := CandidType.type choice.get.type

mutual
partial def anyChoice (depth : Nat) : Gen Choice := do
  if depth == 0 || (← once 5) then return ← pick #[.nat, .int, .text]
  let a ← anyChoice (depth - 1)
  match ← below 20 with
  | 0 => return .array a
  | 1 => return .option a
  | 2 => return .box a
  | 3 => return .both a (← anyChoice (depth - 1))
  | 4 => return .page a (← below 2)
  | 5 => return .setting (← below 2)
  | 6 => return .holder a
  | 7 => return .applied (← anyFunction (depth - 1)) a
  | 8 => return .tree a
  | 9 => return .rose a (← below 2)
  | 10 => return .chain a (← anyChoice (depth - 1))
  | 11 => return .nest a
  | 12 => return .even a (← below 2)
  | 13 => return .odd a (← below 2)
  | 14 => return .given a
  | 15 => return .bill (← once 2)
  | 16 => return .line (← once 2) a
  | 17 => return .lines (← once 2)
  | 18 => return .row (← once 2) a
  | _ => return .packed a (← anyChoice (depth - 1))
partial def anyFunction (depth : Nat) : Gen Function := do
  if depth == 0 then return ← pick #[.option, .array, .box]
  match ← below 6 with
  | 0 => return .option
  | 1 => return .array
  | 2 => return .box
  | 3 => return .always (← anyChoice (depth - 1))
  | 4 => return .besides (← anyChoice (depth - 1))
  | _ => return .applied (← anyFunction (depth - 1))
end

/-! ## What the tables say -/

/-- Where the table of a schema, for values of these types, does not say what they say. It looks at some places, first at those that are less deep. With `all`
it also looks at conditions, and at what a field is if it is missing. -/
def difference? (schema : Schema) (types : List Ty) (all : Bool) : Option String := Id.run do
  let .ok { table, types := slots, .. } := readHeader schema.header | return some "the table cannot be read"
  let mut places : Array (Place × Slot × Ty) := (slots.toList.zip types).toArray.map fun (slot, t) => (none, slot, t)
  for next in [0:300] do
    let some (place, slot, t) := places[next]? | break
    let wrong (what : String) : Option String := some s!"place {next}: {what}, and not of the type {t.key all}"
    if all then
      let conditions := schema.conditions.filterMap fun (p, condition) => if p == place then some condition else none
      if conditions != t.conditions then return wrong s!"it has the conditions {conditions.map (·.key)}"
    match slot, if all then t.bodyWithDefaults else t.body with
    | .primitive p, .prim q => if p != q then return wrong s!"it is a {primitiveName p}"
    | .ref i, body =>
      let members (ss : Array (FieldId × Slot)) (ts : List (Label × Ty)) : Option (Array (Place × Slot × Ty)) :=
        let ts := ts.mergeSort fun (l, _) (m, _) => l.fieldId ≤ m.fieldId
        if ss.toList.map (·.1) != ts.map (·.1.fieldId) then none
        else some ((ss.toList.zip ts).toArray.map fun ((id, slot), (_, t)) => (some (i, id), slot, t))
      let parts? := match table[i]!, body with
        | .opt slot, .opt t | .vec slot, .vec t => some #[(some (i, 0), slot, t)]
        | .record ss, .record ts | .variant ss, .variant ts => members ss ts
        | _, _ => none
      let some parts := parts? | return wrong "it has other parts"
      if all && body matches .record _ then
        for (part, _, t) in parts do
          let missing? := (schema.missing.find? fun (entry, id, _) => some (entry, id) == part).map (·.2.2)
          if missing? != t.missing? then return wrong "one of its fields is something else if it is missing"
      places := places ++ parts
    | _, _ => return wrong "it is a primitive type"
  return none

/-- The header of a message, and what is kept of values in stable memory. -/
def tables : Gen (Option String) := do
  let choices ← times (1 + (← below 3)) (anyChoice 4)
  let types := choices.map (·.type)
  let message : Schema := { header := header types, names := [], conditions := [], missing := [] }
  let type : Ty := .record (types.zipIdx.map fun (t, i) => (.id i.toUInt32, t))
  let wrong? := (difference? message types false).map ("in a message, " ++ ·) <|> (difference? (.of type) [type] true).map ("in stable memory, " ++ ·)
  return wrong?.map fun wrong => s!"{wrong}\n{repr choices}"

-- Types that look the same, beside and inside of each other.
#guard (Choice.holder (.holder .nat)).type.key != (Choice.holder (.holder .text)).type.key
#guard (Choice.applied (.applied .option) .nat).type.key != (Choice.applied (.applied .array) .nat).type.key
#guard (Choice.applied .option (.applied .array .nat)).type.key != (Choice.applied .option (.applied .option .nat)).type.key
#guard (Choice.tree (.tree .nat)).type.key != (Choice.tree .nat).type.key
#guard (Choice.packed .nat .nat).type.key != (Choice.packed .nat .text).type.key
#guard (Choice.bill true).type.key != (Choice.bill false).type.key
#guard (Choice.line true .nat).type.key != (Choice.line false .nat).type.key
#guard (Choice.lines true).type.key != (Choice.lines false).type.key
#guard (Choice.row true .nat).type.key != (Choice.row false .nat).type.key
-- `Name.toString` gives both of these the same text.
structure _root_.«?a.b» where
  n : Nat
  deriving CandidType
structure _root_.«?a».b where
  n : Int
  deriving CandidType
#guard (CandidType.type «?a.b»).key != (CandidType.type «?a».b).key
-- The instances for its parameters say no more of a type than these do.
#guard (Choice.given .nat).type.key.endsWith "»(nat)"
-- The text of a type with another parameter gets about twice as long with each level, if the type has what it is for in two fields.
#guard
  let length (depth : Nat) : Nat := ((depth.repeat (.page · 1) .nat : Choice).type.key (all := true)).length
  2 * length 6 < 5 * length 5

end Tests.Types

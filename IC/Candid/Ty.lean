import Candid.Wire
import IC.Candid.Label

/-!
Candid types as programs describe them: with the names of fields, methods and types, which
the type tables of messages do not have (dfinity's `Candid.Composite` keeps only the hash of
a name).

A `Ty` is what the `CandidType` of a Lean type says about it. Two things are made from it:
the type table at the head of a message (`header`, `table`), and the text of a `.did` file
(`IC.Candid.Did`). A third one, the `Schema` of values that stay in stable memory, also has what
neither of them needs, since Candid does not know it: conditions and default values.
-/

namespace IC.Candid

open _root_.Candid (Primitive Annotation Slot Composite RawTypeTable TypeTable)

/-- The name of a type in Candid. (`Repr` would bring Lean's pretty printer into every canister.) -/
def primitiveName : Primitive → String
  | .null => "null" | .bool => "bool" | .nat => "nat" | .int => "int"
  | .nat8 => "nat8" | .nat16 => "nat16" | .nat32 => "nat32" | .nat64 => "nat64"
  | .int8 => "int8" | .int16 => "int16" | .int32 => "int32" | .int64 => "int64"
  | .float32 => "float32" | .float64 => "float64"
  | .text => "text" | .reserved => "reserved" | .empty => "empty" | .principal => "principal"

/-- A condition that a Lean type puts on its values. Two are the same if they have the same `key`. -/
structure Condition where
  /-- The condition without notations and with full names, so that it does not depend on where it is written. -/
  key : String
  /-- What people see of it. -/
  shown : String := key

instance : BEq Condition := ⟨fun a b => a.key == b.key⟩
instance : Coe String Condition := ⟨fun text => { key := text }⟩

/-- The condition of maps, and that of sets. Both are written as arrays. -/
def noKeyTwice : Condition := "no key twice"
def noElementTwice : Condition := "no element twice"
/-- Is it one of these two? Nobody has written them as proofs. -/
def Condition.isOfContainer (condition : Condition) : Bool := condition == noKeyTwice || condition == noElementTwice

/-- A condition that the values which are there were not checked for, and those that they were checked for. If there are some, all of them come
with their exact texts, as strings of Lean: maybe only a name in one has changed, and `CandidType.via` can state the text that it had. -/
def Condition.shownBeside (new : Condition) (old : List Condition) : String :=
  new.shown ++ if old.isEmpty then "" else s!" (exactly: {new.key.quote}; they were checked for: {", ".intercalate (old.map (·.key.quote))})"

set_option genSizeOfSpec false in -- Lean cannot make these theorems for `values`, and nothing needs them.
/-- A Candid type. -/
inductive Ty where
  | prim (p : Primitive)
  | opt (t : Ty)
  | vec (t : Ty)
  | record (fields : List (Label × Ty))
  | variant (alternatives : List (Label × Ty))
  | func (arguments results : List Ty) (annotations : List Annotation)
  | service (methods : List (String × Ty))
  /-- A Lean type with a name, which lets a type contain itself. A `.did` file uses the last part of the name. `arguments` are those of its
  parameters that are types. If it has others, or its instance does (a `variable` that it uses, such as `[CandidType Amount]`), `values` has their text, such
  as the 20 of `Text 20`. That does not say which type it is, since a function or an instance has no text that would tell it from another one. So there are also
  the bodies of all the types that are declared together, in which each of them is only a name. A message needs only the bodies. `source` is the name of
  the instance that says all this. A type can have two of them, with other ones for its parts. -/
  | named (name : String) (arguments : List Ty) (values : Option ((Unit → String) × (Unit → List Ty))) (body : Unit → Ty) (source : String := name)
  /-- The values that satisfy a condition of the Lean type. `null` says whether a value that is missing does, if the type
  accepts `null`. Both are functions, since messages and a `state` do not need them: the texts have the values of constants, which can be long, and
  `null` is what a function of the program says (`CandidType.via`). -/
  | where (condition : Unit → Condition) (null : Unit → Bool) (t : Ty)
  /-- The type of a field that has a default value, which is given in its Candid form. If this is `none`, nobody can say what it is, such as one that
  depends on other fields. Then an old value without this field cannot get it, also if it could have `none` there, unless the type has only one value,
  which takes no bytes. -/
  | withDefault (value : Unit → Option ByteArray) (t : Ty)
  /-- A structure as the parent of another one, in which some fields have other default values: the types of these fields with them. The path to a field
  leads through the parents of this structure, and says of each field which structure it is in. -/
  | parent (fields : List (List (String × Label) × Ty)) (t : Ty)
  deriving Inhabited

namespace Ty

/-- The type without what is said about its values, as Candid knows it. (The parts of the type are left as they are.) -/
def bare : Ty → Ty
  | .where _ _ t | .withDefault _ t | .parent _ t => t.bare
  | t => t

/-- A text that identifies the type, or if `all` is set, the type with all that Candid does not know of it. If the instance of a type has no parameters but
types and their instances, its name and the texts of these are enough. If it has others, the text has the bodies of the type. So this gets twice as
long with each level of a type like `Two (Two (Two Nat 1) 2) 3` if `Two α n` has two fields with an `α`, and with each level of types that all have such
parameters and two fields of the type before. That takes time when a version starts (`Persistent.header`), but types have few levels like these. Without
`bodies` it is only what the type is called. -/
partial def key (t : Ty) (all : Bool := false) (bodies : Bool := true) : String := match t with
  | .prim p => primitiveName p
  | .opt t => s!"opt {t.key all bodies}"
  | .vec t => s!"vec {t.key all bodies}"
  | .record fs => s!"record\{{fields fs}}"
  | .variant fs => s!"variant\{{fields fs}}"
  | .func args rets ann => s!"func({types args bodies})({types rets bodies}){ann.map (toString ∘ _root_.Candid.Annotation.code)}"
  | .service ms => s!"service\{{"; ".intercalate (ms.map fun (n, t) => s!"{n.quote}:{t.key all bodies}")}}"
  | .named _ args values _ source =>
    let called (bodies : Bool) := s!"«{source}»{if args.isEmpty then "" else s!"({types args bodies})"}"
    match values with
    | none => called bodies
    | some (text, together) =>
      let name := called false ++ if all then s!" of {(text ()).quote}" else ""
      if bodies then s!"{name} = [{types (together ()) true}]" else name
  | .where condition null t => if all then s!"({t.key all bodies} where {(condition ()).key.quote} {null ()})" else t.key all bodies
  | .withDefault value t => if all then s!"({t.key all bodies} := {(value ()).map (·.toList)})" else t.key all bodies
  | .parent changed t =>
    let shown := changed.map fun (path, t) => s!"{path.map fun (type, l) => (type.quote, l.fieldId)} : {t.key all bodies}"
    if all then s!"({t.key all bodies} with {", ".intercalate shown})" else t.key all bodies
where
  types (ts : List Ty) (bodies : Bool) : String := ", ".intercalate (ts.map (·.key all bodies))
  fields (fs : List (Label × Ty)) : String := "; ".intercalate (fs.map fun (l, t) => s!"{l.fieldId}:{t.key all bodies}")

/-- Is it the same type to Candid, written in the same way, and with the same instances? This takes less than to make the keys. -/
partial def same (t u : Ty) : Bool := match t.bare, u.bare with
  | .prim p, .prim q => p == q
  | .opt t, .opt u | .vec t, .vec u => same t u
  | .record fs, .record gs | .variant fs, .variant gs => fs.isEqv gs fun (l, t) (m, u) => l == m && same t u
  | .func args rets ann, .func args' rets' ann' => args.isEqv args' same && rets.isEqv rets' same && ann == ann'
  | .service ms, .service ms' => ms.isEqv ms' fun (n, t) (m, u) => n == m && same t u
  | .named _ [] none _ i, .named _ [] none _ j => i == j
  | .named _ _ _ _ i, .named _ _ _ _ j => i == j && t.key == u.key
  | _, _ => false

/-- The type under its names. -/
partial def body (t : Ty) : Ty := match t with
  | .where _ _ t | .withDefault _ t | .parent _ t => t.body
  | .named _ _ _ body _ => (body ()).body
  | t => t

end Ty

/-! ## Type tables -/

/-- A type table under construction: its entries, and which type each is. -/
structure Interning where
  entries : Array Composite := #[]
  keys : Array String := #[]
  types : Array Ty := #[]

abbrev InternM := StateM Interning

/-- What a type table is made from: how much counts of what is said about the values of a type. For a message nothing does. -/
structure View where
  /-- The type without what is said only of the place that it is at. -/
  bare : Ty → Ty := Ty.bare
  /-- Two types with the same key have one entry. -/
  key : Ty → String := (·.key)
  /-- The type under its names. -/
  body : Ty → Ty := Ty.body

/-- The type's place in the table, which gets an entry for each composite type in it, one
for all the occurrences of a type. -/
partial def Ty.slot (view : View) (t : Ty) : InternM Slot := do
  match view.body t with
  | .prim p => return .primitive p
  | body =>
    let t := view.bare t
    let key := view.key t
    if let some i := (← get).keys.idxOf? key then return .ref i
    -- The entry is reserved before its members are added: they may refer to it.
    let i := (← get).entries.size
    modify fun s => { entries := s.entries.push default, keys := s.keys.push key, types := s.types.push t }
    let fields (fs : List (Label × Ty)) := fs.mapM fun (l, t) => return (l.fieldId, ← t.slot view)
    let entry : Composite ← match body with
      | .opt t => .opt <$> t.slot view
      | .vec t => .vec <$> t.slot view
      | .record fs => .record <$> fields fs
      | .variant fs => .variant <$> fields fs
      | .func args rets ann => pure (.func (← args.mapM (·.slot view)) (← rets.mapM (·.slot view)) ann)
      | .service ms => .service <$> ms.mapM fun (n, t) => return (n, ← t.slot view)
      | .prim _ | .named .. | .where .. | .withDefault .. | .parent .. => pure default
    modify fun s => { s with entries := s.entries.set! i entry }
    return .ref i

/-- The table of the types `ts`, and the place of each. -/
def internAll (ts : List Ty) : RawTypeTable × List Slot :=
  let (slots, s) := (ts.mapM (Ty.slot {})).run {}
  ({ entries := s.entries }, slots)

/-- What a message has before its values, for a type table and the places of their types in it. -/
def headerOf (entries : Array Composite) (slots : List Slot) : ByteArray :=
  ⟨(_root_.Candid.magic ++ _root_.Candid.lebList entries.toList Composite.encode ++ _root_.Candid.lebList slots Slot.encode).toArray⟩

/-- The first part of a message with values of the types `ts`: everything before the values. -/
def header (ts : List Ty) : ByteArray :=
  let (table, slots) := internAll ts
  headerOf table.entries slots

end IC.Candid

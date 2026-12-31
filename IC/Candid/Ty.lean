import Candid.Wire
import IC.Candid.Label

/-!
Candid types as programs describe them: with the names of fields, methods and types, which
the type tables of messages do not have (dfinity's `Candid.Composite` keeps only the hash of
a name).

A `Ty` is what the `CandidType` of a Lean type says about it. Two things are made from it:
the type table at the head of a message (`header`, `table`), and the text of a `.did` file
(`IC.Candid.Did`).
-/

namespace IC.Candid

open _root_.Candid (Primitive Annotation Slot Composite RawTypeTable TypeTable)

/-- A Candid type. -/
inductive Ty where
  | prim (p : Primitive)
  | opt (t : Ty)
  | vec (t : Ty)
  | record (fields : List (Label × Ty))
  | variant (alternatives : List (Label × Ty))
  | func (arguments results : List Ty) (annotations : List Annotation)
  | service (methods : List (String × Ty))
  /-- A Lean type with a name, and those of its arguments that are types. Two types with one
  name and the same arguments are the same type, which is what lets a type contain itself.
  A `.did` file uses the last part of the name.

  What is in a type may also depend on an argument that is not a type, such as the `kind` of
  `MethodRef kind σ`. If there is one, `contents` is a text that tells such types apart. -/
  | named (name : String) (arguments : List Ty) (body : Unit → Ty) (contents : Option (Unit → String) := none)
  deriving Inhabited

namespace Ty

/-- The text of `named`'s contents. It borrows them, or `same` would count the references to all parts of the types it compares. -/
@[noinline] def textOf (contents : @& Option (Unit → String)) : String := contents.elim "" (· ())

/-- A text that identifies the type. -/
partial def key : Ty → String
  | .prim p => toString (repr p)
  | .opt t => s!"opt {t.key}"
  | .vec t => s!"vec {t.key}"
  | .record fs => s!"record\{{fields fs}}"
  | .variant fs => s!"variant\{{fields fs}}"
  | .func args rets ann =>
    s!"func({", ".intercalate (args.map key)})({", ".intercalate (rets.map key)}){ann.map (toString ∘ _root_.Candid.Annotation.code)}"
  | .service ms => s!"service\{{"; ".intercalate (ms.map fun (n, t) => s!"{n.quote}:{t.key}")}}"
  | .named name [] _ contents => s!"«{name}»{textOf contents}"
  | .named name args _ contents => s!"«{name}»({", ".intercalate (args.map key)}){textOf contents}"
where fields (fs : List (Label × Ty)) : String :=
  "; ".intercalate (fs.map fun (l, t) => s!"{l.fieldId}:{t.key}")

/-- Is it the same type, written in the same way? This takes less than to make the keys. -/
partial def same : Ty → Ty → Bool
  | .prim p, .prim q => p == q
  | .opt t, .opt u | .vec t, .vec u => same t u
  | .record fs, .record gs | .variant fs, .variant gs => fs.isEqv gs fun (l, t) (m, u) => l == m && same t u
  | .func args rets ann, .func args' rets' ann' => args.isEqv args' same && rets.isEqv rets' same && ann == ann'
  | .service ms, .service ms' => ms.isEqv ms' fun (n, t) (m, u) => n == m && same t u
  | .named n args _ contents, .named m args' _ contents' => n == m && args.isEqv args' same && textOf contents == textOf contents'
  | _, _ => false

/-- The type under its names. -/
partial def body : Ty → Ty
  | .named _ _ b _ => (b ()).body
  | t => t

/-- Does the type accept `null`? A field of such a type may be missing from a record. -/
def acceptsNull (t : Ty) : Bool :=
  match t.body with
  | .prim .null | .prim .reserved | .opt _ => true
  | _ => false

end Ty

/-! ## Type tables -/

/-- A type table under construction: its entries, and which type each is. -/
structure Interning where
  entries : Array Composite := #[]
  keys : Array String := #[]

abbrev InternM := StateM Interning

/-- The type's place in the table, which gets an entry for each composite type in it, one
for all the occurrences of a type. -/
partial def Ty.slot (t : Ty) : InternM Slot := do
  match t.body with
  | .prim p => return .primitive p
  | body =>
    let key := t.key
    if let some i := (← get).keys.idxOf? key then return .ref i
    -- The entry is reserved before its members are added: they may refer to it.
    let i := (← get).entries.size
    modify fun s => { entries := s.entries.push default, keys := s.keys.push key }
    let fields (fs : List (Label × Ty)) := fs.mapM fun (l, t) => return (l.fieldId, ← t.slot)
    let entry : Composite ← match body with
      | .opt t => .opt <$> t.slot
      | .vec t => .vec <$> t.slot
      | .record fs => .record <$> fields fs
      | .variant fs => .variant <$> fields fs
      | .func args rets ann => pure (.func (← args.mapM slot) (← rets.mapM slot) ann)
      | .service ms => .service <$> ms.mapM fun (n, t) => return (n, ← t.slot)
      | .prim _ | .named .. => pure default
    modify fun s => { s with entries := s.entries.set! i entry }
    return .ref i

/-- The table of the types `ts`, and the place of each. -/
def internAll (ts : List Ty) : RawTypeTable × List Slot :=
  let (slots, s) := (ts.mapM Ty.slot).run {}
  ({ entries := s.entries }, slots)

/-- The first part of a message with values of the types `ts`: everything before the values. -/
def header (ts : List Ty) : ByteArray :=
  let (table, slots) := internAll ts
  ⟨(_root_.Candid.magic ++ _root_.Candid.lebList table.entries.toList Composite.encode ++ _root_.Candid.lebList slots Slot.encode).toArray⟩

end IC.Candid

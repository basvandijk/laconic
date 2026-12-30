import IC.Candid.Encode
import IC.Candid.Decode

/-!
`CandidType`: the Lean types that messages can carry.

| Lean                                   | Candid                               |
|----------------------------------------|--------------------------------------|
| `Nat`, `Int`                           | `nat`, `int`                         |
| `UInt8` … `UInt64`, `Int8` … `Int64`   | `nat8` … `nat64`, `int8` … `int64`   |
| `Float`, `Float32`                     | `float64`, `float32`                 |
| `Bool`, `String`, `Principal`          | `bool`, `text`, `principal`          |
| `Unit`, `Empty`, `Reserved`            | `null`, `empty`, `reserved`          |
| `Option α`                             | `opt`                                |
| `Array α`, `List α`                    | `vec`                                |
| `ByteArray`                            | `blob`, which is `vec nat8`          |
| `α × β × γ`                            | `record { α; β; γ }`                 |
| `Std.TreeMap κ α`, `Std.HashMap κ α`   | `vec record { κ; α }`                |
| `Std.TreeSet α`, `Std.HashSet α`       | `vec`                                |
| `Except ε α`                           | `variant { Ok : α; Err : ε }`        |
| a structure, `deriving CandidType`     | a `record`                           |
| an inductive type, `deriving CandidType` | a `variant`                        |
-/

namespace IC

open IC.Candid

/-- A Lean type whose values can be sent in a message. `deriving CandidType` defines this
for structures (records) and other inductive types (variants). -/
class CandidType (α : Type) where
  /-- The Candid type. -/
  type : Ty
  /-- Appends a value to a message. -/
  encode : α → ByteArray → ByteArray
  /-- Reads a value. The sender may have used another type, if it can be coerced to this. -/
  decode : Decoder α
  /-- What a value of this type is when the sender left it out, which a sender may do if the
  Candid type accepts `null`: an `opt`, `null` or `reserved`. -/
  default? : Option α := none

/-- Which values a conversion takes: all of them, if `total` holds, or only some, which a text describes. That is a function, since only a `stable state`
needs it, and messages and a `state` do not: they must not fail because of the text, or wait for it. -/
inductive Candid.Takes (total : Prop) where
  | all (h : total)
  | only (condition : Unit → String)

instance : Coe String (Candid.Takes total) := ⟨fun text => .only fun _ => text⟩

/-- Sees that a conversion takes every value. If this is not to be seen, the text says what the conversion seems to do instead. -/
macro "unconditional " doubt:str : tactic => do
  let message := s!"This conversion seems {doubt.getString}. If it does, say which ones it takes, as in `.via (condition := \"32 bytes\") …`: \
    a `stable state` remembers that, so that a later version cannot demand something else of the values that are there. \
    If it does not, prove that: `.via (condition := .all (by …)) …`."
  `(tactic| first
    | exact .all fun _ => ⟨_, rfl⟩
    | exact .all fun _ => rfl
    | (refine .all fun a => ?_; cases a <;> (try dsimp only) <;> (repeat' split) <;> first | exact ⟨_, rfl⟩ | rfl)
    | (refine .all ?_; first | (simp; done) | grind)
    | fail $(Lean.quote message))

/-- A value of any type, which the receiver ignores. -/
inductive Reserved where
  | mk
  deriving Repr, DecidableEq, Inhabited

namespace CandidType

instance : Inhabited (CandidType α) := ⟨⟨default, fun _ bs => bs, default, none⟩⟩

/-- Represents `β` by the type `α`. `ofRepr` may refuse a value of `α` that stands for none
of `β`, with the reason. A message with such a value cannot be read, also if it is in an `opt`. Then the `condition` has to
say which values it takes, as in `.via (condition := "32 bytes") …`.

An upgrade cannot see that these functions have become others, and what is in a `stable state` would mean something else then. So represent `β` by another
type, such as a structure with one field, and write a clause `from (old : …) => …` for the values that there are. -/
@[reducible] def via [CandidType α] (repr : β → α) (ofRepr : α → Except String β)
    (condition : Takes (∀ a, ∃ b, ofRepr a = .ok b) := by unconditional "to refuse some values") : CandidType β where
  type := typeOfRepr
  encode := write
  decode := read
  default? := missing
where
  /-- This and the functions to write and to read are made once for each such type. If they were inlined, they would become parts
  of the code for each type that has this one inside, and that code could double with each level of types. -/
  @[reducible, noinline] typeOfRepr : Ty := match condition with
    | .all _ => type α
    | .only condition => .where (fun _ => condition ()) (fun _ => missing.isSome) (type α)
  @[noinline, specialize] write (b : @& β) (bs : ByteArray) : ByteArray := encode (repr b) bs
  @[noinline, specialize] read (input : @& Input) (wire : @& _root_.Candid.Slot) (stall pos fuel : Nat) : Result β :=
    (decode (α := α)).filterMap ofRepr input wire stall pos fuel
  /-- The compiler does not see into an instance that has a case distinction in it. So if this were inlined, it would make no code
  for the type, and the code for all types takes up to four times as many instructions. -/
  @[noinline] missing : Option β := (default? (α := α)).bind fun a => (ofRepr a).toOption

instance : CandidType Nat := ⟨.prim .nat, pushNat, scalar .nat "nat" readNat, none⟩
instance : CandidType Int := ⟨.prim .int, pushInt, Candid.int, none⟩
instance : CandidType UInt8 := ⟨.prim .nat8, fun n bs => bs.push n, scalar .nat8 "nat8" readUInt8, none⟩
instance : CandidType UInt16 := ⟨.prim .nat16, pushUInt16, scalar .nat16 "nat16" readUInt16, none⟩
instance : CandidType UInt32 := ⟨.prim .nat32, pushUInt32, scalar .nat32 "nat32" readUInt32, none⟩
instance : CandidType UInt64 := ⟨.prim .nat64, pushUInt64, scalar .nat64 "nat64" readUInt64, none⟩
instance : CandidType Int8 :=
  ⟨.prim .int8, fun i bs => bs.push i.toUInt8, scalar .int8 "int8" fun bs pos => (readUInt8 bs pos).map (·.toInt8), none⟩
instance : CandidType Int16 :=
  ⟨.prim .int16, fun i => pushUInt16 i.toUInt16, scalar .int16 "int16" fun bs pos => (readUInt16 bs pos).map (·.toInt16), none⟩
instance : CandidType Int32 :=
  ⟨.prim .int32, fun i => pushUInt32 i.toUInt32, scalar .int32 "int32" fun bs pos => (readUInt32 bs pos).map (·.toInt32), none⟩
instance : CandidType Int64 :=
  ⟨.prim .int64, fun i => pushUInt64 i.toUInt64, scalar .int64 "int64" fun bs pos => (readUInt64 bs pos).map (·.toInt64), none⟩
instance : CandidType Float32 :=
  ⟨.prim .float32, fun x => pushUInt32 x.toBits, scalar .float32 "float32" fun bs pos => (readUInt32 bs pos).map .ofBits, none⟩
instance : CandidType Float :=
  ⟨.prim .float64, fun x => pushUInt64 x.toBits, scalar .float64 "float64" fun bs pos => (readUInt64 bs pos).map .ofBits, none⟩
instance : CandidType Bool := ⟨.prim .bool, fun b bs => bs.push (if b then 1 else 0), scalar .bool "bool" readBool, none⟩
instance : CandidType String := ⟨.prim .text, pushText, scalar .text "text" readText, none⟩
instance : CandidType Principal := ⟨.prim .principal, pushPrincipal, Candid.principal, none⟩
instance : CandidType Unit := ⟨.prim .null, fun _ bs => bs, scalar .null "null" fun _ pos => .ok () pos, some ()⟩
instance : CandidType Reserved := ⟨.prim .reserved, fun _ bs => bs, Candid.reserved.map fun _ => .mk, some .mk⟩
instance : CandidType Empty := ⟨.prim .empty, nofun, scalar .empty "empty" fun _ pos => .error (emptyValue pos), none⟩
instance : CandidType ByteArray := ⟨.vec (.prim .nat8), pushBlob, blob, none⟩

instance [CandidType α] : CandidType (Option α) where
  type := .opt (type α)
  encode
    | none, bs => bs.push 0
    | some a, bs => encode a (bs.push 1)
  decode := option decode
  default? := some none

instance [CandidType α] : CandidType (Array α) where
  type := .vec (type α)
  encode := pushArray encode
  decode := vector decode Array.push #[] .emptyWithCapacity

instance [CandidType α] : CandidType (List α) where
  type := .vec (type α)
  encode := pushList encode
  decode := (vector decode (fun as a => a :: as) []).map List.reverse

/-- The two alternatives in the order of their ids, which is that of a value's index. -/
instance [CandidType α] [CandidType ε] : CandidType (Except ε α) where
  type := .variant [(.name "Ok", type α), (.name "Err", type ε)]
  encode
    | .ok a, bs => encode a (bs.push 0)
    | .error e, bs => encode e (bs.push 1)
  decode := variant fun id input wire stall pos fuel =>
    if id == 17724 then (decode.map Except.ok).within (.name "Ok") input wire stall pos fuel
    else if id == 3456837 then (decode.map Except.error).within (.name "Err") input wire stall pos fuel
    else noAlternative id input wire stall pos fuel

/-- Lean has none, and `deriving BEq` for a type with a result in it needs one. -/
instance [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error e, .error e' => e == e'
    | _, _ => false

example : _root_.Candid.hashFieldName "Ok" = 17724 ∧ _root_.Candid.hashFieldName "Err" = 3456837 := by decide

end CandidType

/-! ## Tuples -/

/-- The components of a tuple. `α × β × γ` stands for `α × (β × γ)`, so a pair in the last place
is not a component but more of them. To have a tuple there, put it in a structure. A type
variable is one component, whatever it stands for. -/
class Components (α : Type) where
  types : List Ty
  /-- How many fields the pairs have that Lean makes of the components. Each pair has two. -/
  fields : Nat
  encode : α → ByteArray → ByteArray
  /-- Reads the components, of which the first is the field `i`. -/
  decode : (i : _root_.Candid.FieldId) → FieldDecoder α

/-- The last one. -/
instance (priority := low) [CandidType α] : Components α where
  types := [CandidType.type α]
  fields := 0
  encode := CandidType.encode
  decode i := field (.id i) i CandidType.default? CandidType.decode

instance [CandidType α] [Components β] : Components (α × β) where
  types := CandidType.type α :: Components.types β
  fields := Components.fields β + 2
  encode p bs := Components.encode p.2 (CandidType.encode p.1 bs)
  decode i := do
    let a ← field (.id i) i CandidType.default? CandidType.decode
    let b ← Components.decode (i + 1)
    return (a, b)

/-- A tuple is one value: a record with the fields 0, 1, … -/
instance [Components (α × β)] : CandidType (α × β) where
  type := .record ((Components.types (α × β)).mapIdx fun i t => (.id i.toUInt32, t))
  encode := Components.encode
  decode := record (Components.fields (α × β)) (Components.decode 0)

/-! ## The values of a message -/

/-- The values of a message that has more than one: `Args (Nat × String)` is a `nat` and a `text`.
The tuple itself would be one value, a record. -/
structure Args (α : Type) where
  values : α
  deriving Repr, DecidableEq, Inhabited

/-- `args(a, b, …)`: the values of a message. -/
syntax "args(" term,+ ")" : term
macro_rules
  | `(args($a)) => `($a)
  | `(args($a, $b,*)) => `(Args.mk ($a, $b,*))

/-- What a message can consist of: no value (`Unit`), one of a `CandidType`, or several (`Args`). -/
class CandidArgs (α : Type) where
  types : List Ty
  encode : α → ByteArray → ByteArray
  /-- Reads the values, of which the first is the message's value `i`. -/
  decode : (i : _root_.Candid.FieldId) → FieldDecoder α

instance : CandidArgs Unit := ⟨[], fun _ bs => bs, fun _ => pure ()⟩

instance (priority := low) [CandidType α] : CandidArgs α where
  types := [CandidType.type α]
  encode := CandidType.encode
  decode i := field (.id i) i CandidType.default? CandidType.decode

instance [Components α] : CandidArgs (Args α) where
  types := Components.types α
  encode a := Components.encode a.values
  decode i := do return ⟨← Components.decode i⟩

/-- A Candid message with the value or values `a`. -/
def encodeCandid [CandidArgs α] (a : α) : ByteArray :=
  CandidArgs.encode a (header (CandidArgs.types α))

/-- Reads a Candid message, which may have `fuel` values (`defaultFuel`). A value that does not fit in an `opt` is `none` there, unless
`strict`: then it is an error, and so are equal keys in a map or a set. -/
def decodeCandid (α : Type) [CandidArgs α] (bytes : ByteArray) (fuel : Nat := defaultFuel bytes.size) (strict := false) :
    Except Unreadable α :=
  readMessage (CandidArgs.decode 0) bytes fuel strict

end IC

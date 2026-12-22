/-
References to methods and to canisters as values: `func` and `service`.

A reference carries no type in its value, only in the message's type table, where a sender
may say anything. The receiver accepts it if that type is a subtype of the one it expects,
so that a call at the expected type is one the sender claims will work.

The rules for subtypes are those of dfinity's reference implementation, `Candid.Subtype`, and a
little of the code is from there, with changes.
-/
import Std.Data.HashSet.Basic
import IC.Codec.Class

namespace IC.Codec

open _root_.Candid (Primitive Annotation Slot Composite FieldId)

/-! ## Subtyping -/

/-- A type, and the table it refers to. -/
structure ClosedType where
  table : Table
  type : Slot
  deriving Inhabited

/-- The entry of a receiver's type, with its members in the order that a message has them. -/
def Entry.ofComposite : Composite → Entry
  | .opt t => .opt t
  | .vec t => .vec t
  | .record fs => .record (Candid.sortById fs).toArray
  | .variant fs => .variant (Candid.sortById fs).toArray
  | .func args rets ann => .func args.toArray rets.toArray ann.toArray
  | .service ms => .service (Candid.sortByName ms).toArray
  | .future op data => .future op ⟨data.toArray⟩

def Ty.closed (t : Ty) : ClosedType :=
  let (table, slots) := internAll [t]
  { table := table.entries.map .ofComposite, type := slots.headD default }

def acceptsNull (table : Table) : Slot → Bool
  | .primitive .null | .primitive .reserved => true
  | .primitive _ => false
  | .ref i => match table[i]! with
    | .opt _ => true
    | _ => false

/-- One question on the way to answering whether a type is a subtype of another: is `sub` one
of `sup`? `forward` says which table each is from. It changes at a function's arguments. -/
structure Goal where
  forward : Bool
  sub : Slot
  sup : Slot

/-- For each member of `sups` a goal, with the member of `subs` that has its key, or `none`
if there is no such member and `optional` does not allow that. Both are in ascending order. -/
@[specialize] partial def matchMembers [BEq κ] [Inhabited κ] (lt : κ → κ → Bool) (optional : Slot → Bool) (goal : Slot → Slot → Goal)
    (subs sups : Array (κ × Slot)) (goals : Array Goal) : Option (Array Goal) :=
  let rec go (i j : Nat) (goals : Array Goal) : Option (Array Goal) :=
    if h : j < sups.size then
      let (key, sup) := sups[j]
      if h' : i < subs.size then
        let (key', sub) := subs[i]
        if key' == key then go (i + 1) (j + 1) (goals.push (goal sub sup))
        else if lt key' key then go (i + 1) j goals
        else if optional sup then go i (j + 1) goals else none
      else if optional sup then go i (j + 1) goals else none
    else some goals
  go 0 0 goals

/-- The questions that one about two table entries comes down to, or `none` if the answer is
no. This is the relation of the Candid specification, as `Candid.Subtype` states it: where
the supertype is an option every type is a subtype. -/
def expand (subs sups : Table) (forward : Bool) (sub sup : Entry) (goals : Array Goal) : Option (Array Goal) :=
  let same (t u : Slot) : Goal := ⟨forward, t, u⟩
  let positional (ts : Array Slot) : Array (FieldId × Slot) := ts.mapIdx fun i t => (i.toUInt32, t)
  match sub, sup with
  | _, .opt _ => some goals
  | .vec t, .vec u => some (goals.push (same t u))
  | .record fs, .record gs => matchMembers (· < ·) (acceptsNull sups) same fs gs goals
  | .variant fs, .variant gs => matchMembers (· < ·) (fun _ => false) (fun g f => same f g) gs fs goals
  | .func args rets ann, .func args' rets' ann' =>
    if ann.all ann'.contains && ann'.all ann.contains then do
      let goals ← matchMembers (· < ·) (acceptsNull subs) (fun t u => ⟨!forward, t, u⟩) (positional args') (positional args) goals
      matchMembers (· < ·) (acceptsNull sups) same (positional rets) (positional rets') goals
    else none
  | .service ms, .service ms' => matchMembers (· < ·) (fun _ => false) same ms ms' goals
  | .future op data, .future op' data' => if op == op' && data == data' then some goals else none
  | _, _ => none

/-- Is `sub` a subtype of `sup`? Types may be infinite, so a question that comes up again
while it is being answered is taken to have the answer yes. -/
partial def isSubtype (sub sup : ClosedType) : Bool :=
  go #[⟨true, sub.type, sup.type⟩] {}
where
  go (goals : Array Goal) (assumed : Std.HashSet Nat) : Bool :=
    match goals.back? with
    | none => true
    | some ⟨forward, t, u⟩ =>
      let goals := goals.pop
      let (subs, sups) := if forward then (sub.table, sup.table) else (sup.table, sub.table)
      match t, u with
      | _, .primitive .reserved | .primitive .empty, _ => go goals assumed
      | .primitive p, .primitive q => (p == q || (p == .nat && q == .int)) && go goals assumed
      | .primitive _, .ref j => match sups[j]! with
        | .opt _ => go goals assumed
        | _ => false
      | .ref i, .primitive q => match q, subs[i]! with
        | .principal, .service _ => go goals assumed
        | _, _ => false
      | .ref i, .ref j =>
        let key := 2 * (i * sups.size + j) + (if forward then 1 else 0)
        if assumed.contains key then go goals assumed
        else match expand subs sups forward subs[i]! sups[j]! goals with
          | some goals => go goals (assumed.insert key)
          | none => false

/-! ## Reading references -/

/-- A reference of the kind that `kind` recognizes, whose type has to be a subtype of `type`. -/
@[inline] def reference (type : ClosedType) (name : String) (kind : Entry → Bool) (read : ByteArray → Nat → Read α) : Decoder α :=
  fun input wire stall pos fuel =>
    let isReference := match wire with
      | .ref i => kind input.table[i]!
      | _ => false
    if !isReference then refuse (.expected name wire) input wire stall pos fuel
    else if fuel = 0 then .error (tooManyValues pos)
    else match read input.bytes pos with
      | .ok a pos =>
        if isSubtype ⟨input.table, wire⟩ type then .ok a pos (fuel - 1)
        else .mismatch (.reference name) pos (fuel - 1)
      | .error e => .error e

end IC.Codec

namespace IC

open Codec

/-- How a method is called. -/
inductive MethodKind where
  | update
  | query
  | compositeQuery
  /-- An update method that never answers. -/
  | oneway
  deriving DecidableEq, Repr, Inhabited

def MethodKind.annotations : MethodKind → List Candid.Annotation
  | .update => []
  | .query => [.query]
  | .compositeQuery => [.compositeQuery]
  | .oneway => [.oneway]

/-- The type of a method, written as that of a Lean function: `Account → Nat → Bool` takes
two arguments and answers with one value. `Unit` as the result is no value, and `Args` is more
than one. -/
class Signature (σ : Type) where
  arguments : List Ty
  results : List Ty

instance [CandidType α] [Signature β] : Signature (α → β) :=
  ⟨CandidType.type α :: Signature.arguments β, Signature.results β⟩
instance (priority := low) [CandidArgs α] : Signature α := ⟨[], CandidArgs.types α⟩

def Signature.type (kind : MethodKind) (σ : Type) [Signature σ] : Ty :=
  .func (arguments σ) (results σ) kind.annotations

/-- A reference to a method of a canister: a Candid `func`. `MethodRef .query (Nat → String)`
is `func (nat) -> (text) query`. -/
structure MethodRef (kind : MethodKind) (σ : Type) where
  canister : Principal
  method : String

-- `deriving` would ask for instances for `σ`.
instance : Inhabited (MethodRef kind σ) := ⟨⟨default, ""⟩⟩
instance : DecidableEq (MethodRef kind σ) := fun a b =>
  decidable_of_iff (a.canister = b.canister ∧ a.method = b.method) (by cases a; cases b; simp)
instance : Repr (MethodRef kind σ) := ⟨fun r _ => f!"⟨{repr r.canister}, {repr r.method}⟩"⟩

instance [Signature σ] : CandidType (MethodRef kind σ) where
  type := Signature.type kind σ
  encode r bs := pushText r.method (pushPrincipal r.canister (bs.push 1))
  decode := (reference (Signature.type kind σ).closed "func" (· matches .func ..) readMethod).map fun (c, m) => ⟨c, m⟩

/-- A reference to a canister with an interface, which is `type`: a Candid `service`. -/
structure ServiceRef (type : Ty) where
  canister : Principal
  deriving Repr, DecidableEq, Inhabited

instance : CandidType (ServiceRef type) where
  type := type
  encode r := pushPrincipal r.canister
  decode := (reference type.closed "service" (· matches .service _) readPrincipal).map .mk

end IC

import IC.Candid.Class

/-!
References to methods and to canisters as values: `func` and `service`.

A reference carries no type in its value, only in the message's type table, where a sender
may say anything. The receiver accepts it if that type is a subtype of the one it expects,
so that a call at the expected type is one the sender claims will work.

A message can have many references, whose types can have large parts in common. So what has been
found out about two types is remembered until the message is read (`Memory`).

The rules for subtypes are those of dfinity's reference implementation, `Candid.Subtype`, and a
little of the code is from there, with changes.
-/

namespace IC.Candid

open _root_.Candid (Primitive Slot Composite)

/-! ## Subtyping -/

/-- The entry of a receiver's type, with its members in the order that a message has them. -/
def Entry.ofComposite : Composite → Entry
  | .opt t => .opt t
  | .vec t => .vec t
  | .record fs => .record (_root_.Candid.sortById fs).toArray
  | .variant fs => .variant (_root_.Candid.sortById fs).toArray
  | .func args rets ann => .func args.toArray rets.toArray ann.toArray
  | .service ms => .service (_root_.Candid.sortByName ms).toArray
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

/-- What is left to do. -/
inductive Steps where
  | done
  /-- Is entry `sub` a subtype of entry `sup`? `forward` says which table each is from. It changes at a function's
  arguments. -/
  | ask (forward : Bool) (sub sup : Nat) (next : Steps)
  /-- All that the question at `place` came down to has been dealt with. `oldest` is what it was before that. -/
  | close (place oldest : Nat) (next : Steps)

/-- Is `sub` a subtype of `sup`? A question about two entries is left to `steps`. Otherwise it is `none` if the answer is no. -/
@[inline] def ask (subs sups : Table) (forward : Bool) (sub sup : Slot) (steps : Steps) : Option Steps :=
  match sub, sup with
  | _, .primitive .reserved | .primitive .empty, _ => some steps
  | .primitive p, .primitive q => if p == q || (p == .nat && q == .int) then some steps else none
  | .primitive _, .ref j => match sups[j]! with
    | .opt _ => some steps
    | _ => none
  | .ref i, .primitive q => match q, subs[i]! with
    | .principal, .service _ => some steps
    | _, _ => none
  | .ref i, .ref j => some (.ask forward i j steps)

/-- Asks for each member of `sups` about the member of `subs` that has its key. It is `none`
if there is no such member and `optional` does not allow that. Both are in ascending order. -/
@[specialize] partial def matchMembers [BEq κ] [Inhabited κ] (lt : κ → κ → Bool) (optional : Slot → Bool)
    (ask : Slot → Slot → Steps → Option Steps) (subs sups : Array (κ × Slot)) (steps : Steps) : Option Steps :=
  let rec @[specialize] go (i j : Nat) (steps : Steps) : Option Steps := do
    if h : j < sups.size then
      let (key, sup) := sups[j]
      if h' : i < subs.size then
        let (key', sub) := subs[i]
        if key' == key then go (i + 1) (j + 1) (← ask sub sup steps)
        else if lt key' key then go (i + 1) j steps
        else if optional sup then go i (j + 1) steps else none
      else if optional sup then go i (j + 1) steps else none
    else some steps
  go 0 0 steps

/-- The same for members without keys, which are matched by their places. -/
@[specialize] def matchPlaces (optional : Slot → Bool) (ask : Slot → Slot → Steps → Option Steps) (subs sups : Array Slot)
    (steps : Steps) : Option Steps :=
  if sups.all optional subs.size then (min subs.size sups.size).foldM (fun i _ => ask subs[i] sups[i]) steps else none

/-- Asks what a question about two table entries comes down to. It is `none` if the answer is
no. This is the relation of the Candid specification, as dfinity's `Candid.Subtype` states
it: where the supertype is an option every type is a subtype. -/
def expand (subs sups : Table) (forward : Bool) (sub sup : Entry) (steps : Steps) : Option Steps :=
  match sub, sup with
  | _, .opt _ => some steps
  | .vec t, .vec u => ask subs sups forward t u steps
  | .record fs, .record gs => matchMembers (· < ·) (acceptsNull sups) (ask subs sups forward) fs gs steps
  | .variant fs, .variant gs => matchMembers (· < ·) (fun _ => false) (fun g f => ask subs sups forward f g) gs fs steps
  | .func args rets ann, .func args' rets' ann' =>
    if ann.all ann'.contains && ann'.all ann.contains then do
      matchPlaces (acceptsNull sups) (ask subs sups forward) rets rets'
        (← matchPlaces (acceptsNull subs) (ask sups subs !forward) args' args steps)
    else none
  | .service ms, .service ms' => matchMembers (· < ·) (fun _ => false) (ask subs sups forward) ms ms' steps
  | .future op data, .future op' data' => if op == op' && data == data' then some steps else none
  | _, _ => none

/-- Is `sub` a subtype of `sup`? `answers` has what is known already of the entries of their tables, and gets the
answers to all questions that come up on the way.

The answer is yes if there is no way to a no. Types may be infinite, so a question can come up again while it is open.
That is no way to a no, but the questions since then have an answer only when that one has. So this is Tarjan's algorithm
for the strongly connected components of a graph. `opened` has the open questions, and `oldest` is the place of the first
of them that the last question with a `close` has led to. -/
partial def answer (sub sup : ClosedType) (answers : Answers) : Bool × Answers :=
  match ask sub.table sup.table true sub.type sup.type .done with
  | some steps => go steps #[] 0 answers
  | none => (false, answers)
where
  go (steps : Steps) (opened : Array Nat) (oldest : Nat) (answers : Answers) : Bool × Answers :=
    match steps with
    | .done => (true, answers)
    | .close place before steps =>
      -- If this has not led to an older question, neither it nor those since then have led to a no.
      if oldest = place then go steps (opened.shrink place) before answers
      else go steps opened (min oldest before) answers
    | .ask forward i j steps =>
      let (subs, sups) := if forward then (sub.table, sup.table) else (sup.table, sub.table)
      let key := 2 * (i * sups.size + j) + (if forward then 1 else 0)
      let place := opened.size
      match answers.getThenInsertIfNew? key (place + 1) with
      | (some 0, answers) => no opened answers
      | (some (place + 1), answers) => go steps opened (if opened[place]?.any (· == key) then min oldest place else oldest) answers
      | (none, answers) =>
        let opened := opened.push key
        match expand subs sups forward subs[i]! sups[j]! (.close place oldest steps) with
        | some steps => go steps opened place answers
        | none => no opened answers
  /-- Every open question has led to the last one, whose answer is no. -/
  no (opened : Array Nat) (answers : Answers) : Bool × Answers := (false, opened.foldl (·.insert · 0) answers)

def isSubtype (sub sup : ClosedType) : Bool := (answer sub sup {}).1

/-- `Input.fits` with the message's memory. Inlined, it would lose its writes, since `Input.fitsOnce` only uses the answer. -/
@[noinline] unsafe def Input.remember (input : Input) (sent : Slot) (type : Ty) (closed : Thunk ClosedType) : BaseIO Bool := do
  let memory := input.common.memory
  let expected ← match (← memory.get).find? fun e => ptrEq e.type type || e.type.same type with
    | some expected => pure expected
    | none =>
      let expected := { type, closed := closed.get, answers := ← IO.mkRef {} }
      memory.modify (expected :: ·)
      pure expected
  expected.answers.modifyGet (answer ⟨input.table, sent⟩ expected.closed)

unsafe def Input.fitsOnce (input : Input) (sent : Slot) (type : Ty) (closed : Thunk ClosedType) : Bool :=
  (input.remember sent type closed (unsafeCast ())).val

/-- Is a type of the message a subtype of one that the receiver expects? `closed` is the latter with its table, which takes
long to make. -/
@[implemented_by Input.fitsOnce]
def Input.fits (input : Input) (sent : Slot) (type : Ty) (closed : Thunk ClosedType) : Bool := isSubtype ⟨input.table, sent⟩ closed.get

/-! ## Reading references -/

/-- A reference of the kind that `kind` recognizes, whose type has to be a subtype of `type`. -/
@[inline] def reference (type : Ty) (name : String) (kind : Entry → Bool) (read : ByteArray → Nat → Read α) : Decoder α :=
  let closed := Thunk.mk fun _ => type.closed
  fun input wire stall pos fuel =>
    let isReference := match wire with
      | .ref i => kind input.table[i]!
      | _ => false
    if !isReference then refuse (.expected name wire) input wire stall pos fuel
    else if fuel = 0 then .error (tooManyValues pos)
    else match read input.bytes pos with
      | .ok a pos =>
        if input.fits wire type closed then .ok a pos (fuel - 1)
        else .mismatch (.reference name) pos (fuel - 1)
      | .error e => .error e

end IC.Candid

namespace IC

open IC.Candid

/-- How a method is called. -/
inductive MethodKind where
  | update
  | query
  | compositeQuery
  /-- An update method that never answers. -/
  | oneway
  deriving DecidableEq, Repr, Inhabited

def MethodKind.annotations : MethodKind → List _root_.Candid.Annotation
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
  decode := (reference (Signature.type kind σ) "func" (· matches .func ..) readMethod).map fun (c, m) => ⟨c, m⟩

/-- A reference to a canister with an interface, which is `type`: a Candid `service`. -/
structure ServiceRef (type : Ty) where
  canister : Principal
  deriving Repr, DecidableEq, Inhabited

instance : CandidType (ServiceRef type) where
  type := type
  encode r := pushPrincipal r.canister
  decode := (reference type "service" (· matches .service _) readPrincipal).map .mk

end IC

import IC
open IC

/-! Values of all types, to and fro. The tests write and read them with DFINITY's specification of Candid. -/

/-- An account of a ledger. -/
structure Account where
  /-- Whose it is. -/
  owner : Principal
  subaccount : Option ByteArray := none
  deriving CandidType, Repr

inductive TransferError where
  /-- The fee has changed. -/
  | BadFee (expected_fee : Nat)
  | TemporarilyUnavailable
  | GenericError (error_code : Nat) (message : String)
  | Code (_ : UInt8)
  | Pair : Nat → Option String → TransferError
  deriving CandidType, Repr

structure Numbers where
  n8 : UInt8
  n16 : UInt16
  n32 : UInt32
  n64 : UInt64
  i8 : Int8
  i16 : Int16
  i32 : Int32
  i64 : Int64
  f32 : Float32
  f64 : Float
  nat : Nat
  int : Int
  bool : Bool
  deriving CandidType, Repr

inductive Tree (α : Type) where
  | leaf
  | node (left : Tree α) (value : α) (right : Tree α)
  deriving CandidType, Repr

structure Rose where
  children : List Rose
  label : Option String
  deriving CandidType, Repr

structure Labels where
  type : Nat
  «with space» : Nat
  «déjà vu» : Nat
  _7_ : Nat
  «0» : Nat
  deriving CandidType, Repr

/-! What only a `stable state` needs of a type: default values, and the texts of conditions and of values that are parameters. If the canister computed
these when it starts, it could not be built, and if it did so with the type of a `state`, it could not be upgraded. -/

structure Limited where
  limit : Nat := panic! "there is no limit"
  deriving CandidType
structure Strict extends Limited where
  limit := panic! "there is no strict limit"
  deriving CandidType
state strict : Strict := { limit := 3 }

structure Bound where
  n : Nat
instance : CandidType Bound := .via (fun _ => (panic! "a bound has no text" : Nat)) fun n => .ok ⟨n⟩
def bound : Bound := ⟨10⟩
def Bound.isAbove (bound : Bound) (n : Nat) : Bool := n < bound.n
structure Below where
  n : Nat
  isBelow : bound.isAbove n
  deriving CandidType
state below : Below := ⟨3, rfl⟩
structure Beside (bound : Bound) where
  n : Nat
  deriving CandidType
state beside : Beside bound := ⟨3⟩
inductive Chain (bound : Bound) where
  | last
  | next (n : Nat) (isBelow : bound.isAbove n) (rest : Chain bound)
  deriving CandidType
state chain : Chain bound := .next 3 rfl .last
/-- Here a function says which values there are, and another one what a missing value is. -/
structure Token (most : Nat) where
  value : Nat
instance {most : Nat} : CandidType (Token most) := .via (condition := (panic! s!"at most {most} has no text" : String)) (some ·.value) fun
  | some n => .ok ⟨n⟩
  | none => panic! "no token is missing"
state tokens : Array (Token 10) := #[⟨3⟩]

@[query] def nat (x : Nat) : Nat := x
@[query] def int (x : Int) : Int := x
@[query] def text (x : String) : String := x
@[query] def blob (x : ByteArray) : ByteArray := x
@[query] def principal (x : Principal) : Principal := x
@[query] def numbers (x : Numbers) : Numbers := x
@[query] def account (x : Account) : Account := x
@[query] def error (x : TransferError) : TransferError := x
@[query] def result (x : Except TransferError Nat) : Except TransferError Nat := x
@[query] def tree (x : Tree Int) : Tree Int := x
@[query] def rose (x : Rose) : Rose := x
@[query] def labels (x : Labels) : Labels := x
@[query] def options (x : Option (Option Nat)) (y : Option (Array (Option Bool))) : Args (Option (Option Nat) × Option (Array (Option Bool))) := args(x, y)
@[query] def tuple (x : Nat × String × Bool) : Nat × String × Bool := x
@[query] def lists (x : List Int) (y : Array (Array UInt16)) : Args (List Int × Array (Array UInt16)) := args(x, y)
@[query] def map (x : Std.TreeMap String Account) : Std.TreeMap String Account := x
@[query] def set (x : Std.HashSet Nat) : Array Nat := x.toArray.qsort (· < ·)
@[query] def method (x : MethodRef .query (Account → Nat)) : MethodRef .query (Account → Nat) := x
@[query] def service (x : ServiceRef (.service [("f", Signature.type .update (Nat → Nat))])) := x
@[query] def units (_ : Unit) (_ : Reserved) (x : Nat) : Nat := x
set_option linter.unusedVariables false in
@[query] def shadowed (x : Nat) (x : Bool) (y : Nat) : Nat := if x then y else 0
@[query] def spaced («a b» : Nat) : Nat := «a b»
@[query] def nothing : Unit := ()

structure Known where
  known : Nat
  deriving CandidType
@[query] def known (x : Known) : Nat := x.known

/-- What is in it depends on a parameter that is not a type. -/
structure Callback (kind : MethodKind) where
  method : MethodRef kind (Nat → Nat)
  deriving CandidType
@[query] def callbacks (x : Callback .query) (y : Callback .update) : Args (Callback .query × Callback .update) := args(x, y)

/-- Values that can be in one another as often as the sender likes. -/
structure Nest where
  inside : Array Nest
  deriving CandidType

/-- Reads a message by hand. That it cannot be read is no error of the method, so the heap stays as large as that made it. -/
@[update] def readNest (message : ByteArray) : Update String := return match decodeCandid Nest message with
  | .ok _ => "a nest"
  | .error e => toString e

/-- What it takes needs no bytes in a message, apart from the lengths of the inner arrays. -/
@[update] def nulls (x : Array (Array (Option Nat))) : Update Nat := return x.size

/-- The sender can leave out all of these. -/
structure Wide where
  (a b c d e f g h i j : Option Nat)
  deriving CandidType
@[update] def wide (x : Array (Array Wide)) : Update Nat := return x.size

/-- An answer that comes in pages, with the method that gives the next one. -/
structure Page where
  items : Array Nat
  next : Option (MethodRef .query (Nat → Page))
  deriving CandidType

/-- Methods that can each have a type of its own in a message. -/
structure Methods where
  method : MethodRef .query (Account → Nat)
  more : Option Methods
  deriving CandidType

/-- The instructions that it takes to read a message. -/
@[inline] def costOf (α : Type) [CandidArgs α] (message : ByteArray) : Query Nat := do
  let before ← instructionCounter
  match decodeCandid α message with
  | .ok _ => return (← instructionCounter) - before
  | .error e => fail (toString e)

@[query] def costOfSet (message : ByteArray) : Query Nat := costOf (Std.TreeSet Nat) message
@[query] def costOfMethod (message : ByteArray) : Query Nat := costOf (Array (MethodRef .query (Nat → Nat))) message
@[query] def costOfMethods (message : ByteArray) : Query Nat := costOf Methods message
@[query] def costOfPages (message : ByteArray) : Query Nat := costOf (Array Page) message

/-- The instructions that it takes to read a message, and to write the same one. -/
@[inline] def costsOf (α : Type) [CandidType α] (message : ByteArray) : Query (Nat × Nat) := do
  let start ← instructionCounter
  match decodeCandid α message with
  | .error e => fail (toString e)
  | .ok a =>
    let middle ← instructionCounter
    if encodeCandid a != message then fail "it is another message"
    return (middle - start, (← instructionCounter) - middle)

/-- Types that others represent. -/
structure UserId where
  number : Nat
instance : CandidType UserId := .via (·.number) (.ok ⟨·⟩)
structure Users where
  ids : Array Nat
instance : CandidType Users := .via (·.ids) (.ok ⟨·⟩)

@[query] def costOfNumbers (message : ByteArray) : Query (Nat × Nat) := costsOf (Array Nat) message
@[query] def costOfUsers (message : ByteArray) : Query (Nat × Nat) := costsOf Users message
@[query] def costOfUserIds (message : ByteArray) : Query (Nat × Nat) := costsOf (Array UserId) message

/-- As the values look in Lean, which shows that they are not just the same bytes. -/
@[query] def shown (a : Numbers) (b : TransferError) (c : Account) : String := s!"{repr a} {repr b} {repr c}"

export_canister

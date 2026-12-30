/-
Declarations and uses of `stable state` that Lean must accept.
-/
import Tests.StableImported
open IC

namespace Tests.StableAccepted

/-! ## Keys and values of all kinds -/

inductive Color where | red | green | blue
  deriving CandidType, StableKey
structure Point where
  x : Int
  y : Int
  deriving CandidType, StableKey
/-- A key of several alternatives, with fields. -/
inductive Place where
  | home
  | at (p : Point) (floor : Option Nat)
  | named (name : String)
  deriving CandidType, StableKey
structure Pair (α β : Type) where
  first : α
  second : β
  deriving CandidType, StableKey
/-- A value with a default that depends on a parameter. -/
structure Limited (n : Nat) where
  value : Nat := n
  isSmall : value ≤ n := by decide
  deriving CandidType
/-- A condition that mentions a type and instances, which are no values that need a text. -/
structure Interval (α : Type) [LE α] [DecidableLE α] where
  first : α
  last : α
  ordered : first ≤ last
  deriving CandidType
/-- One about a parameter whose type is a parameter. -/
structure AtMost (α : Type) [LE α] [DecidableLE α] (most : α) where
  value : α
  small : value ≤ most
  deriving CandidType
/-- One that mentions a type parameter, for which there can be a type that has instances as parameters. -/
structure Short (α : Type) where
  items : Array α
  short : items.size < 5
  deriving CandidType
/-- Its condition mentions a constant, whose type gets its instance later in the same command. -/
structure Setting where
  most : Nat
def setting : Setting := ⟨10⟩
def Setting.allows (setting : Setting) (n : Nat) : Bool := n ≤ setting.most
structure Order where
  count : Nat
  few : setting.allows count
deriving instance CandidType for Order, Setting
/-- A day, with fields of small types. -/
structure Day where
  year : UInt16
  month : UInt8
  day : UInt8
  deriving CandidType, StableKey
/-- A key with an order of its own, which also goes through messages. -/
structure Rank where
  score : Down Nat
  name : String
  deriving CandidType, StableKey
/-- A tree. -/
inductive Tree where
  | leaf
  | node (left : Tree) (value : Nat) (right : Tree)
  deriving CandidType

stable state byColor : StableMap Color Point
stable state atMost : StableMap Nat (AtMost Nat 20 × AtMost String "z")
stable state byPlace : StableMap Place (Limited 20)
stable state byPair : StableMap (Pair Principal (Nat × String)) Tree
stable state inTurn : StableMap (Down Nat) (Std.TreeMap Nat (Array String))
stable state instants : StableSet (UInt64 × Nat)
stable state flags : StableSet (Bool × Char × Int × Fin 7)
stable state names : StableSet (Option String × ByteArray)
stable state trees : StableArray Tree
stable state intervals : StableArray (Interval Nat)
stable state someIntervals : StableArray (Short (Interval Nat))
stable state orders : StableArray Order
stable state perDay : StableMap Day Nat
stable state perUser : StableMap (Principal × Down UInt16 × UInt8 × String) Nat
stable state ranks : StableSet Rank

section
variable (n : Nat)
abbrev Balances := StableMap Principal Nat
/-- An abbreviation is a structure as well. -/
stable state balances : Balances
end
private stable state hidden : StableArray Nat
/-- With a comment. -/
stable state counters : StableMap String Nat

/-! ## Clauses -/

stable state changed : StableMap Nat Nat
  from (old : String) => old.length
  -- With several lines, and a pattern.
  from (old : Option (Nat × Nat)) =>
    match old with
    | some (a, b) => a + b
    | none => 0
  from (_ : Bool) => 0
stable state moved : StableMap String Nat
  from (old : Int) => old.toNat
  from state (old : Std.TreeMap String Nat)
stable state fromPairs : StableMap String Nat
  from state (old : Array (Nat × String)) => old.map fun (n, s) => (s, n)
-- Lean knows from the structure what the elements are.
stable state colorOf : StableMap Nat Color
  from state (old : Std.TreeMap Nat Nat) => old.map fun _ n => if n == 0 then .red else .green
stable state pointOf : StableMap Nat Point
  from state (old : Std.HashMap Nat Nat) => old.map fun _ n => { x := n, y := 0 }
stable state pointsOf : StableMap (Nat × String) Point
  from state (old : List (Nat × String)) => old.map fun (n, s) => ((n, s), { x := n, y := 0 })
stable state places : StableSet Place
  from state (old : Array String) => old.map (.named ·)
stable state colors : StableArray Color
  from state (old : Nat) => .replicate old .blue
stable state begunAnew : StableMap Nat Color
  from state (_ : Std.TreeMap Nat Nat) => {}
stable state withoutName : StableMap Nat Nat
  from state (_ : Std.TreeMap Nat Nat)
stable state fromList : StableSet Nat
  from state (old : Std.TreeSet Nat)
stable state fromHashSet : StableSet Nat
  from state (old : Std.HashSet Nat)
stable state fromCertified : StableMap String Nat
  from state (old : CertifiedMap String Nat) => old.toList
stable state elements : StableArray String
  from state (old : List String)
former stable state gone : StableMap Nat Nat
  from (old : String) => old.length
former stable state unneeded
stable "an earlier name" state renamed : StableSet Nat
former stable "another earlier name" state alsoRenamed : StableSet Nat
former stable "a third one" state renamedAndUnneeded
stable "a fourth one" state renamedAndMoved : StableSet Nat
  from state (old : Std.TreeSet Nat)

/-! ## Names -/

-- What the command declares beside a structure must not come before what the program means.
def inHeap (old : Std.TreeSet Nat) : Std.TreeSet Nat := old
stable state movedByFunction : StableSet Nat
  from state (old : Std.TreeSet Nat) => inHeap old

namespace Names

stable state inHeap : StableSet Nat
  from state (old : Std.TreeSet Nat)
stable state «structure» : StableSet Nat
former stable state «in the heap» : StableSet Nat
private stable state «private» : StableSet Nat
  from state (old : Std.TreeSet Nat)
stable state A.b : StableSet Nat
  from state (old : Std.TreeSet Nat)
stable state _root_.Tests.StableAccepted.c : StableSet Nat
  from state (old : Std.TreeSet Nat)

#guard IC.Candid.Derive.textOfName (Lean.mkPrivateNameCore `Some.Module `Names.x) == "Names.x"
stable state «гривня» : StableSet Nat
stable state «dark red».x : StableSet Nat
state «1st» : Nat := 0
state «dark red».y : Nat := 0

end Names

-- A macro can declare some, too. An upgrade looks for what they are called there.
macro "declares_structure" : command => `(stable state cache : StableSet Nat
  example : (cache.structure ()).name = "Tests.StableAccepted.cache" := rfl)
macro "declares_variable" : command => `(state sum : Nat := 0
  example : sum.persistent.name = "Tests.StableAccepted.sum" := rfl)
declares_structure
declares_variable

-- The module that this one imports has private ones with these names. What an upgrade keeps needs another one in stable memory.
private transient state _root_.Tests.StableImported.often : Nat := 0
private former "a total" state _root_.Tests.StableImported.total : Nat
private stable "a cache" state _root_.Tests.StableImported.cache : StableSet Nat
  from state (old : Std.TreeSet Nat)
example : (StableImported.cache.structure ()).name = "a cache" := rfl

/-! ## What an upgrade looks for -/

example : (c.structure ()).name = "Tests.StableAccepted.c" := rfl
example : (Names.A.b.structure ()).name = "Tests.StableAccepted.Names.A.b" := rfl
-- As they are in the program, whatever Lean puts around them.
example : ((Names.«гривня».structure ()).name, (Names.«dark red».x.structure ()).name) =
  ("Tests.StableAccepted.Names.гривня", "Tests.StableAccepted.Names.«dark red».x") := rfl
example : (Names.«1st».persistent.name, Names.«dark red».y.persistent.name) =
  ("Tests.StableAccepted.Names.1st", "Tests.StableAccepted.Names.«dark red».y") := rfl
example : [renamed.structure, alsoRenamed.structure, renamedAndUnneeded.structure].map (· () |>.name) =
    ["an earlier name", "another earlier name", "a third one"] := rfl
example : ((renamedAndMoved.structure ()).name, renamedAndMoved.«in the heap».persistent.name) = ("a fourth one", "a fourth one") := rfl
-- A new canister does not look for the former ones, and so it takes no memory if it has no others.
example : ((gone.structure ()).isFormer, (unneeded.structure ()).isFormer, (renamed.structure ()).isFormer) = (true, true, false) := rfl

/-! ## Loops, in all monads that write or read, and as arguments -/

def sum : Read Nat := do
  let mut sum := 0
  for (_, n) in balances do sum := sum + n
  return sum
def sumOf (m : StableMap Principal Nat) : Read Nat := do
  let mut sum := 0
  for (_, n) in m.reverse do sum := sum + n
  return sum
def tidy : Write Unit := do for (k, n) in balances do if n == 0 then balances.erase k
def ask (p : Principal) : Principal → Nat → Call Nat := remote p "f"
def send (p : Principal) : Async Unit := do
  for (user, n) in balances do
    balances.insert user (← await (ask p user n))
def sendInParts : StateT Nat (ExceptT String Update) Unit := do
  for i in instants do
    set (← instants.size)
    if (← get) > 5 then throw s!"{repr i.1}"
def withKeys [StableKey κ] (s : StableSet κ) : Read Nat := s.size
def any [StableKey κ] [CandidType α] (m : StableMap κ α) (p : κ → α → Bool) : Read Bool := do
  for (k, a) in m do if p k a then return true
  return false
/-- The numbers have the types that the keys say. -/
def inMay (user : Principal) (year : UInt16) : Read (Array Nat) := return #[
  ← (perDay.under 2026).count, ← (perDay.under (2026, 5)).count, ← (perDay.under (year, 5)).keys.count,
  ← (perUser.under user).count, ← (perUser.under (user, ⟨2026⟩)).count, ← (perUser.under (user, ⟨2026⟩, 5)).count, ← (instants.under 5).count,
  ← (flags.under true).count, ← (flags.under (true, 'a', -5)).count, ← (byPair.under user).count]
@[query] def best (limit : Nat) : Query (Array Rank) := do (← ranks.toArray).take limit |> pure

@[query] def use : Query (Args (Nat × Nat × Bool)) := do
  return args(← sum, ← withKeys instants, ← any byColor fun _ p => p.x == 0)
@[update] def reduce (user : Principal) : Update Nat := do
  tidy
  StableImported.often.set (← StableImported.remember 1 2).size
  StableImported.cache.insert (← StableImported.often.get)
  counters.alter "reduced" fun n => some (n.getD 0 + 1)
  balances.modify user (· - 1)
  hidden.push 1
  return ← balances.getD user 0

#guard_msgs in
export_canister

deriving instance CandidType for StableImported.Options, StableImported.Folder

end Tests.StableAccepted

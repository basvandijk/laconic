import IC
open IC

/-! The version after `Stable1`: with other types, names and keys, and with structures instead of variables. -/

namespace V1
structure Event where
  who : Principal
  what : String
  deriving CandidType
end V1

inductive Status where
  | banned (since : UInt64)
  | active
  | suspended (reason : String)
  deriving CandidType

structure User where
  age : Option Nat
  name : String
  level : Nat := 1
  email : Option String
  status : Status
  deriving CandidType

inductive Kind where
  | registration
  | other
  deriving CandidType

/-- What can happen. -/
structure Event where
  who : Option Principal
  kind : Kind
  text : String
  deriving CandidType

/-- New fields and alternatives need no help. -/
stable state users : StableMap Principal User
/-- It has another name in the program now. -/
stable "notes" state entries : StableMap (Principal × Nat) String
stable state admins : StableSet Principal
stable state log : StableArray Event
  from (old : V1.Event) => {
    who := some old.who
    kind := if old.what.startsWith "registered" then .registration else .other
    text := old.what }

stable state balances : StableMap Principal Nat
  from state (old : Std.TreeMap Principal Nat)
stable state history : StableArray (Nat × String)
  from (old : String) => (old.length, old)
  from state (old : Array String) => old.mapIdx fun i name => (i, name)
stable state fees : StableMap String Nat
  from state (old : Std.HashMap String Nat)

/-- The youngest first. -/
stable state byAge : StableSet (Nat × String)
former stable "ages" state agesOfNames : StableMap String (Array Nat)
  from (old : Nat) => #[old]
former stable state visits

/-- How often something was copied, how many instructions the upgrade had taken before that, and how many `balances` had moved. -/
state copies : Nat := 0
transient state instructions : Nat := 0
transient state moved : Nat := 0

@[post_upgrade] def copy : Init Unit := do
  instructions.set (← instructionCounter)
  moved.set (← balances.size)
  unless ← agesOfNames.isEmpty do copies.modify (· + 1)
  for (name, ages) in agesOfNames do for age in ages do byAge.insert (age, name)
  unless ← agesOfNames.contains "left behind" do agesOfNames.clear

@[update] def register (user : User) : Update Unit := do
  users.insert (← caller) user
  log.push { who := ← caller, kind := .registration, text := user.name }
@[update] def rename (name : String) : Update Unit := do users.modify (← caller) ({ · with name })

@[query] def allUsers : Query (Array (Principal × User)) := users.toArray
@[query] def notesOf (user : Principal) : Query (Array String) := return (← (entries.under user).toArray).map (·.2)
@[query] def page (start count : Nat) : Query (Array Event) := log[start...start + count].toArray
@[query] def sizes : Query (Array Nat) :=
  return #[← users.size, ← entries.size, ← admins.size, ← log.size, ← balances.size, ← history.size, ← fees.size, ← byAge.size, ← agesOfNames.size]
@[query] def balance (user : Principal) : Query (Option Nat) := balances.get? user
@[query] def rest : Query (Args (Array (Nat × String) × Array (String × Nat) × Array (Nat × String))) := do
  return args(← history.toArray, ← fees.toArray, ← byAge.toArray)
@[query] def counts : Query (Args (Nat × Nat × Nat)) := do return args(← copies.get, ← instructions.get, ← moved.get)

/-- Is nothing left in the heap of what has moved? -/
@[query] def heapIsFree : Query Bool :=
  return (← balances.«in the heap».get?).isNone && (← history.«in the heap».get?).isNone && (← fees.«in the heap».get?).isNone
@[update] def addAge : Update Unit := agesOfNames.insert "ann" #[1]

def key (i : Nat) : Principal := (Principal.ofBytes? ⟨(Array.range 29).map fun j => (mixHash (hash i) (hash j) >>> 24).toUInt8⟩).getD default
@[query] def isKept (count : Nat) : Query Bool := do
  for i in [0:count] do if (← balances.get? (key (i * 997 % count))) != some (i * 997 % count) then return false
  return true

export_canister

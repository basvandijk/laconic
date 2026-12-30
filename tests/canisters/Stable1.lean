import IC
open IC

/-! Structures in stable memory, and variables in the heap that the next version (`Stable2`) keeps there. -/

inductive Status where
  | active
  | suspended (reason : String)
  deriving CandidType

structure User where
  name : String
  status : Status
  email : Option String
  deriving CandidType

structure Event where
  who : Principal
  what : String
  deriving CandidType

stable state users : StableMap Principal User
stable state notes : StableMap (Principal × Nat) String
stable state admins : StableSet Principal
stable state log : StableArray Event
/-- Its keys are others in the next version. -/
stable state ages : StableMap String Nat
/-- Not needed any more in the next version. -/
stable state visits : StableMap Nat ByteArray

state balances : Std.TreeMap Principal Nat := {}
state history : Array String := #[]
state fees : Std.HashMap String Nat := {}
/-- In stable memory its name is that of a variable. The next version puts the entries of both together. -/
stable "history" state earlier : StableArray String

/-- The structures are there before the hook runs. -/
@[canister_init] def begin : Init Unit := do
  admins.insert (← caller)
  log.push { who := ← caller, what := "installed" }
  earlier.push "nobody"

@[update] def register (user : User) : Update Unit := do
  users.insert (← caller) user
  log.push { who := ← caller, what := s!"registered {user.name}" }
  balances.modify (·.insertIfNew (← caller) 0)
  history.modify (·.push user.name)
  fees.modify (·.insert user.name user.name.length)
  ages.insert user.name (user.name.length * 10)
  visits.insert (← visits.size) ⟨.replicate 100000 1⟩
@[update] def note (text : String) : Update Unit := do
  let mine := notes.under (← caller)
  let next := match ← mine.keys.reverse.first? with | some (_, n) => n + 1 | none => 0
  notes.insert (← caller, next) text
@[update] def deposit (user : Principal) (amount : Nat) : Update Unit := do balances.modify (·.alter user fun old => some (old.getD 0 + amount))

def key (i : Nat) : Principal := (Principal.ofBytes? ⟨(Array.range 29).map fun j => (mixHash (hash i) (hash j) >>> 24).toUInt8⟩).getD default
/-- So many accounts that an upgrade has much to move. -/
@[update] def many (first count : Nat) : Update Unit := do balances.modify fun all => count.fold (fun i _ all => all.insert (key (first + i)) (first + i)) all

@[query] def allUsers : Query (Array (Principal × User)) := users.toArray
@[query] def notesOf (user : Principal) : Query (Array String) := return (← (notes.under user).toArray).map (·.2)
@[query] def page (start count : Nat) : Query (Array Event) := log[start...start + count].toArray
@[query] def sizes : Query (Array Nat) := return #[← users.size, ← notes.size, ← admins.size, ← log.size, ← ages.size, ← visits.size]

export_canister

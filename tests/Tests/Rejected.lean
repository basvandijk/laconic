/-
Mistakes that Lean must find when it compiles a canister, and what it says to them.
-/
import IC

namespace Tests.Rejected

/-! ## Types that are missing in `open IC (…)` -/

section
open IC (Init Query)

/-- error: `@[query]`: the type `Principal` is not known here. `open IC (Principal)` makes it known -/
#guard_msgs in
@[query] def howMany (users : Array Principal) : Nat := users.size

/-- error: `@[query]`: the type `Principal` is not known here. `open IC (Principal)` makes it known -/
#guard_msgs in
@[query] def nobody : Query (Option Principal) := return none

/-- error: `@[canister_init]`: the type `Principal` is not known here. `open IC (Principal)` makes it known -/
#guard_msgs in
@[canister_init] def setup (_owner : Principal) : Init Unit := return ()

-- Lean reports a type with parameters itself, but does not know where it is.
/-- error: `@[query]`: the type `Certified` is not known here. `open IC (Certified)` makes it known -/
#guard_msgs (substring := true) in
@[query] def withParameters (_ : Certified Nat) : Nat := 1

-- `IC.State` has a parameter, so it is not the type that is meant here.
/-- error: `@[query]`: the type `State` is not known here, so Lean takes it for an implicit parameter, which a message cannot have. Perhaps it is misspelled, or an `import` or `open` is missing -/
#guard_msgs in
@[query] def anotherType (_ : State) : Nat := 1

end

open IC

state counter : Nat := 0
def other (p : Principal) : Nat → Call Nat := remote p "other"

/-! ## Code that does what it may not do where it runs -/

/-- error: Type mismatch
  counter.set 1
has type
  Write Unit
but is expected to have type
  Query Unit -/
#guard_msgs in
@[query] def writes : Query Unit := counter.set 1

/-- error: `await` is for code that waits for other canisters, and this is `Query`, which cannot. `Async`, `Update` and `CompositeQuery` can -/
#guard_msgs in
@[query] def calls (p : Principal) : Query Nat := do await (other p 1)

/-- error: Type mismatch
  counter.set n
has type
  Write Unit
but is expected to have type
  CompositeQuery Unit -/
#guard_msgs in
@[composite_query] def writesToo (p : Principal) : CompositeQuery Nat := do
  let n ← await (other p 1)
  counter.set n
  return n

/-- error: `await` is for code that waits for other canisters, and this is `Write`, which cannot. `Async`, `Update` and `CompositeQuery` can -/
#guard_msgs in
def waits (p : Principal) : Write Unit := do counter.set (← await (other p 1))

/-- error: `await` is for code that waits for other canisters, and this is `Init`, which cannot. `Async`, `Update` and `CompositeQuery` can -/
#guard_msgs in
@[canister_init] def callsInInit (p : Principal) : Init Unit := do counter.set (← await (other p 1))

/-- error: Type mismatch
  counter.set 1
has type
  Write Unit
but is expected to have type
  Inspect Unit -/
#guard_msgs in
@[inspect_message] def writesInInspect : Inspect Bool := do counter.set 1; return true

-- A timer has no caller whose cycles it could take.
/-- error: Application type mismatch: The argument
  acceptCycles 5
has type
  AtomicM Context.update Nat
but is expected to have type
  Async ?m.2
in the application
  discard (acceptCycles 5) -/
#guard_msgs in
@[every seconds 5] def takesCycles : Async Unit := do discard <| acceptCycles 5

/-- error: Type mismatch
  counter.modify fun x => x + 1
has type
  Write Unit
but is expected to have type
  Query Unit -/
#guard_msgs in
@[query] def rejectsAndWrites : Query Unit := do counter.modify (· + 1); reject "no"

/-! ## Code that may depend on variables only -/

/-- error: Type mismatch
  time
has type
  Read Time
but is expected to have type
  View Time -/
#guard_msgs in
def theTime : View Time := time
/-- error: Type mismatch
  time
has type
  Read Time
but is expected to have type
  View ?m.11 -/
#guard_msgs in
def theTimeInside : View Nat := do if (← counter.get) > 5 then return (← time) else return 0
/-- error: Type mismatch
  liftM (IO.rand 0 5)
has type
  EIO IO.Error Nat
but is expected to have type
  View Nat -/
#guard_msgs in
def chance : View Nat := (IO.rand 0 5 : IO Nat)
/-- error: failed to synthesize instance of type class
  MonadLiftT (ST IO.RealWorld) View

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
def ownReference (x : IO.Ref Nat) : View Nat := x.get
/-- error: Type mismatch
  x
has type
  Query Nat
but is expected to have type
  View Nat -/
#guard_msgs in
def asQuery (x : Query Nat) : View Nat := x
/-- error: Type mismatch
  counter.set 5
has type
  Write Unit
but is expected to have type
  View Unit -/
#guard_msgs in
def change : View Unit := counter.set 5
/-- error: Type mismatch
  counter.modifyGet fun x => (x, x + 1)
has type
  Write Nat
but is expected to have type
  View Nat -/
#guard_msgs in
def changeAndRead : View Nat := counter.modifyGet fun x => (x, x + 1)
/-- error: Type mismatch
  time
has type
  Read Time
but is expected to have type
  View Time -/
#guard_msgs in
def ofItsDefinition : View Time := (time : Read Time)
/-- error: Type mismatch
  y
has type
  Read Nat
but is expected to have type
  View Nat -/
#guard_msgs in
def inTwoSteps (x : View Nat) : View Nat := do let y : Read Nat := x; y

/-! ## Types that no message can have -/

/-- error: `Tests.Rejected.Unsaid.mk`: the argument `small` is implicit, so a message cannot have it -/
#guard_msgs in
structure Unsaid where
  n : Nat
  {small : n < 5}
  deriving CandidType

/-! ## Functions that cannot be methods -/

structure Opaque where
  f : Nat → Nat

/-- error: `@[query]`: the parameter `x` has the type
  Opaque
which has no Candid type. `deriving CandidType` gives it one -/
#guard_msgs in
@[query] def withoutCandidType (x : Opaque) : Query Nat := return x.f 1

/-- error: `@[query]`: the result has the type
  Opaque
which has no Candid type. `deriving CandidType` gives it one -/
#guard_msgs in
@[query] def resultWithoutCandidType : Query Opaque := return ⟨id⟩

/-- error: `@[query]`: the parameter `n` is implicit, so a message cannot have it -/
#guard_msgs in
@[query] def implicit {n : Nat} (m : Nat) : Query Nat := return n + m

/-- error: `@[query]`: the type `Strin` is not known here, so Lean takes it for an implicit parameter, which a message cannot have. Perhaps it is misspelled, or an `import` or `open` is missing -/
#guard_msgs in
@[query] def misspelled (text : Strin) : Query Nat := return 1

/-- error: `@[query]`: the type `HttpHeader` is not known here. `open IC.Management (HttpHeader)` makes it known -/
#guard_msgs in
@[query] def ofManagement (headers : Array HttpHeader) : Query Nat := return headers.size

-- Only Lean reports this.
/-- error: Unknown identifier `Token.Acount` -/
#guard_msgs in
@[query] def misspelledInNamespace (_ : Token.Acount) : Query Nat := return 1

/-- error: `@[query]`: the parameter `α` is a type, so a message cannot have it -/
#guard_msgs in
@[query] def generic {α : Type} (n : Nat) : Query Nat := return n

/-- error: `@[query]`: the parameter `α` is a type, so a message cannot have it -/
#guard_msgs in
@[query] def genericInEveryUniverse (xs : Array α) : Query Nat := return xs.size

-- This type is known, so it is a parameter on purpose.
/-- error: `@[query]`: the parameter `Principal` is implicit, so a message cannot have it -/
#guard_msgs in
@[query] def genericInAKnownName {Principal : Type} (n : Nat) : Query Nat := return n

/-- error: `@[query]`: the function has the type
  PUnit → Query Nat
which has universe parameters, so it is not one function -/
#guard_msgs in
@[query] def withUniverse (_ : PUnit) : Query Nat := return 1

/-- error: `@[query]`: the parameter `x` is a proof, which a message cannot have. Check what it proves in the function, or use a type with a proof in it that derives `CandidType` -/
#guard_msgs in
@[query] def withProof (n : Nat) (_ : n > 0) : Query Nat := return n

/-- error: `@[query]`: the parameter `α` is a type, so a message cannot have it -/
#guard_msgs in
@[query] def polymorphic (α : Type) : Query Nat := return 1

/-- error: `@[query]`: the type of the parameter `x` depends on another one -/
#guard_msgs in
@[query] def dependent (n : Nat) (_ : Fin n) : Query Nat := return n

/-- error: `@[update]`: the function must give a value of a Candid type, or code of the type `Update`, `Async`, `Write`, `Query` or `Read`, and not
  IO Unit -/
#guard_msgs in
@[update] def inWrongMonad : IO Unit := return ()

/-- error: `@[pre_upgrade]`: the system calls this function without arguments, but it has a parameter `n` -/
#guard_msgs in
@[pre_upgrade] def withArgument (n : Nat) : PreUpgrade Unit := return ()

/-- error: `@[inspect_message]`: the code must give `Bool`, and not
  Unit -/
#guard_msgs in
@[inspect_message] def withoutBool : Inspect Unit := return ()

/-- error: the interval is 0 -/
#guard_msgs in
@[every 0] def allTheTime : Async Unit := return ()

def guardWithArgument (_n : Nat) : Read Unit := return ()
/-- error: the guard `Tests.Rejected.guardWithArgument` cannot be one: `@[update]`: the system calls this function without arguments, but it has a parameter `_n` -/
#guard_msgs in
@[update (guard := guardWithArgument)] def guarded : Update Unit := return ()

/-- error: `Tests.Rejected.guardWithArgument` is not a method: it has none of the attributes `@[query]`, `@[update]` and `@[composite_query]` -/
#guard_msgs in
def reference : Read Unit := do discard <| methodRef% guardWithArgument

/-! ## State -/

/-- error: An upgrade saves this variable as a Candid value, but `Nat → Nat` has no `CandidType` instance.

Derive one, or declare it as `transient state` if it may start again at every upgrade. -/
#guard_msgs in
state function : Nat → Nat := id

/-- error: a variable needs a type: `state withoutType : T := …` -/
#guard_msgs in
state withoutType := 0

/-- error: a variable needs an initial value: `state withoutValue : T := …` -/
#guard_msgs in
state withoutValue : Nat

/-- error: a former variable has no initial value -/
#guard_msgs in
former state old : Nat := 5

/-! ## Certified data -/

-- A proof is about certified variables only.
/-- error: Type mismatch
  counter.get
has type
  View Nat
but is expected to have type
  Witnessed ?m.2 -/
#guard_msgs in
@[query] def unproved : Query (Certified Nat) := certified do return ← counter.get
/-- error: Application type mismatch: The argument
  fun x => counter.get
has type
  ?m.2 → View Nat
but is expected to have type
  Witnessed Nat
in the application
  certified fun x => counter.get -/
#guard_msgs in
@[query] def unproved' : Query (Certified Nat) := certified fun _ => counter.get

certified state total : Nat := 0
/-- error: `@[update]`: only a query has a certificate, so an update cannot give a `Certified`. Make `Tests.Rejected.asUpdate` a `@[query]` -/
#guard_msgs in
@[update] def asUpdate : Update (Certified Nat) := certified total.reveal
@[query] def proved : Query (Certified Nat) := certified total.reveal
#guard_msgs in
@[update] def whereToAsk : Update (MethodRef .query (Certified Nat)) := methodRef% proved

structure Account where
  balance : Nat
  limit : Nat
  deriving CandidType
instance : ToHashTree Account := .via (·.balance)
certified state account : Account := { balance := 0, limit := 0 }
-- Clients do not find the limit.
/-- error: could not synthesize default value for parameter '_same' using tactics
---
error: Tactic `rfl` failed: The left-hand side
  toHashTree a✝.limit
is not definitionally equal to the right-hand side
  toHashTree a✝

a✝ : Account
⊢ toHashTree a✝.limit = toHashTree a✝ -/
#guard_msgs in
def limit : Witnessed Nat := (account.view (·.limit)).reveal

/-- error: a former variable cannot be certified -/
#guard_msgs in
certified former state old : Nat

/-- error: Clients have to know what stands for this variable in the hash tree, but `Std.TreeMap String Nat
  compare` has no `ToHashTree` instance.

For a map use `CertifiedMap`, whose keys are texts, byte arrays, principals, hashes, `UInt32`, `UInt64`, or have an instance of `ToLabel`. For other values `instance : ToHashTree T := .candid` certifies the Candid message, and with `.fields` each field gets a label. -/
#guard_msgs in
certified state balances : Std.TreeMap String Nat := {}

structure Note where text : String deriving CandidType
/-- error: failed to synthesize instance of type class
  ToHashTree Note

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

For a map use `CertifiedMap`, whose keys are texts, byte arrays, principals, hashes, `UInt32`, `UInt64`, or have an instance of `ToLabel`. For other values `instance : ToHashTree T := .candid` certifies the Candid message, and with `.fields` each field gets a label. -/
#guard_msgs in
certified state notes : CertifiedMap String Note := {}
/-- error: Unknown identifier `Notes` -/
#guard_msgs in
certified state notes : CertifiedMap String Notes := {}

-- Whoever changes it certifies the same tree as the declaration.
section
local instance : ToHashTree Note := .candid
certified state note : Note := { text := "" }
end
instance : ToHashTree Note := .via (·.text)
/-- error: synthesized type class instance is not definitionally equal to expression inferred by typing rules, synthesized
  instToHashTreeNote_1
inferred
  instToHashTreeNote -/
#guard_msgs in
def write (text : String) : Write Unit := note.set { text }

structure Key where (a b : String)
-- "ab" and "c" would have the label of "a" and "bc".
/-- error: could not synthesize default value for parameter 'injective' using tactics
---
error: unsolved goals
case mk.mk
a✝¹ b✝¹ a✝ b✝ : String
h : a✝¹ ++ b✝¹ = a✝ ++ b✝
⊢ a✝¹ = a✝ ∧ b✝¹ = b✝ -/
#guard_msgs in
instance : ToLabel Key := .via fun k => k.a ++ k.b

/-! ## Canisters -/

@[query "twice"] def one : Query Nat := return 1
@[update "twice"] def two : Update Nat := return 2
/-- error: `Tests.Rejected.one` and `Tests.Rejected.two` are both exported as the method `twice`. `@[update "other"]` gives one another name -/
#guard_msgs in
export_canister

certified state names : CertifiedMap Principal String := {}
def wakeMe (time : UInt64) : Write Unit := discard <| System.globalTimerSet time
/-- error: `Tests.Rejected.wakeMe` cannot call `System.globalTimerSet`: the system has one timer for a canister, and here `setTimer`, `setInterval`, `@[every]`, certified data or a web page needs it (see `Tests.Rejected.total`). Use `setTimer` instead, which takes a delay, not a time -/
#guard_msgs in
export_canister

@[global_timer] def ring : Async Unit := return ()
/-- error: `Tests.Rejected.ring` cannot be the canister's `@[global_timer]`: the system has one timer for a canister, and here `setTimer`, `setInterval`, `@[every]`, certified data or a web page needs it (see `Tests.Rejected.total`). Use `setTimer` instead, which takes a delay, not a time -/
#guard_msgs in
export_canister

/-- Lean makes several definitions from this one. The error has the name that is here. -/
def setter (n m : Nat) : Write Unit := if n < m then setter (n + 1) m else setCertifiedData .empty
termination_by m - n
/-- error: `Tests.Rejected.setter` sets the certified data, which belongs to the certified variables, such as `Tests.Rejected.total`: one would undo what the other does -/
#guard_msgs in
export_canister

certified "Tests.Rejected.names" state others : Nat := 0
/-- error: the certified variables `Tests.Rejected.names` and `Tests.Rejected.others` have the same label, "Tests.Rejected.names". `certified "other" state` gives one of them another -/
#guard_msgs in
export_canister

/-! ## Literals -/

/-- error: this is not the text of a principal -/
#guard_msgs in
def notAPrincipal : Principal := principal! "ryjl3-tyaaa-aaaaa-aaabb-cai"

/-- error: an odd number of hexadecimal digits -/
#guard_msgs in
def notBytes : ByteArray := hex! "012"

end Tests.Rejected

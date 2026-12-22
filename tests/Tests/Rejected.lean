/-
Mistakes that Lean must find when it compiles a canister, and what it says to them.
-/
import IC
open IC

namespace Tests.Rejected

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

/-! ## Canisters -/

@[query "twice"] def one : Query Nat := return 1
@[update "twice"] def two : Update Nat := return 2
/-- error: `Tests.Rejected.one` and `Tests.Rejected.two` are both exported as the method `twice`. `@[update "other"]` gives one another name -/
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

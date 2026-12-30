import IC
open IC

/-! Errors, calls, and code that waits. The tests make two of this canister, which call each other. -/

state counter : Nat := 0
state events : Array String := #[]
transient state locks : Locks String := {}
transient state cleaned : Nat := 0

def note (event : String) : Write Unit := events.modify (·.push event)

@[query] def getCounter : Read Nat := counter.get
@[query] def getEvents : Read (Array String) := events.get
@[query] def getCleaned : Read Nat := cleaned.get
@[update] def clear : Write Unit := do counter.set 0; events.set #[]; cleaned.set 0

/-! ## Without calls: what an error does to the changes before it -/

inductive Refusal where
  | tooMany (limit : Nat)
  | none
  deriving CandidType

@[update] def failing : Update Unit := do counter.set 1000; fail "nothing of this happened"
@[update] def trapping : Update Unit := do counter.set 1000; trap "nor of this"
@[update] def panicking (i : Nat) : Update Nat := do counter.set 1000; return #[1, 2, 3][i]!
@[update] def refusing : Update Unit := do counter.set 7; reject "but this did"
@[update] def excepting (n : Nat) : ExceptT Refusal Update Nat := do
  if n = 0 then throw .none
  counter.set 8
  if n > 10 then throw (.tooMany 10)
  return n
@[update] def catching : Update String := do
  try counter.set 9; fail "caught" catch e => return s!"{e}, and the counter is {← counter.get}"

/-- The time and counters show that `finally` runs once whatever happens. -/
@[update] def inTheEnd (how : String) : Update String := do
  try
    try
      if how == "fail" then fail "failed"
      if how == "return" then return "returned"
      return "ended"
    finally cleaned.modify (· + 1)
  catch e => return toString e

/-! ## What the other canister does -/

@[update] def add (n : Nat) : Update Nat := do counter.modify (· + n); counter.get
@[update] def push (event : String) : Update Nat := do note event; return (← events.get).size
@[update] def addThenFail (n : Nat) : Update Unit := do counter.modify (· + n); fail "on purpose"
@[update] def addThenRefuse (n : Nat) : Update Unit := do counter.modify (· + n); reject "on purpose"
@[update] def echo (data : ByteArray) : Update ByteArray := return data
@[update] def take (amount : Nat) : Update Nat := acceptCycles amount
@[update] def demand (amount : Nat) : Update Unit := requireCycles amount
/-- Changes something, and answers when somebody answers the request. -/
@[update] def wait (n : Nat) : Update Unit := do
  counter.modify (· + n)
  discard <| await (Management.httpRequest { url := "https://example.com/" })
@[query] def double (n : Nat) : Query Nat := return 2 * n
@[query] def deadline : Query (Option Nat) := deadline?

namespace Other
variable (other : Principal)
def add : Nat → Call Nat := remote other "add"
def push : String → Call Nat := remote other "push"
def addThenFail : Nat → Call Unit := remote other "addThenFail"
def addThenRefuse : Nat → Call Unit := remote other "addThenRefuse"
def echo : ByteArray → Call ByteArray := remote other "echo"
def take : Nat → Call Nat := remote other "take"
def demand : Nat → Call Unit := remote other "demand"
def wait : Nat → Call Unit := remote other "wait"
def double : Nat → Call Nat := remote other "double"
end Other

/-! ## Waiting -/

/-- Notes before and after waiting. -/
@[update] def around (other : Principal) (name : String) : Update Nat := do
  note s!"{name} begins"
  let n ← await (Other.add other 1)
  note s!"{name} ends"
  return n

/-- Of the three numbers added here, the first stays although the method traps. -/
@[update] def failsLater (other : Principal) (how : String) : Update Unit := do
  counter.modify (· + 1)
  try
    discard <| await (Other.add other 0)
    counter.modify (· + 10)
    if how == "trap" then trap "later" else if how == "reject" then reject "later" else fail "later"
  finally
    cleaned.modify (· + 1)
    counter.modify (· + 100)

@[update] def results (other : Principal) : Update (Array String) := do
  let shown {α} [ToString α] (r : Except CallError α) : String := match r with
    | .ok a => s!"ok {a}"
    | .error e => s!"{if e.isClean then "clean" else if e.isUnknown then "unknown" else "not clean"}: {e}"
  return #[
    shown (← tryAwait (Other.add other 1)),
    shown (← tryAwait (Other.addThenFail other 1)),
    shown (← tryAwait (Other.addThenRefuse other 1)),
    shown (← tryAwait (call other "add" "a text" : Call Nat)),
    shown (← tryAwait (call other "add" 1 : Call String)),
    shown (← tryAwait (call other "nothing" () : Call Nat)),
    shown (← tryAwait (call other "getCounter" () : Call Nat)),
    shown (← tryAwait (Other.add (principal! "rrkah-fqaaa-aaaaa-aaaaq-cai") 1)),
    shown (← tryAwait ((Other.add other 1).withCycles (10 ^ 30))),
    shown (← tryAwait ((Other.add other 1).withCycles (2 ^ 128))),
    shown (← tryAwait (call other (String.ofList (.replicate 30000 'a')) () : Call Nat)),
    shown (← tryAwait { Other.add other 1 with cycles := throw "no price" })]

/-- An error thrown by `await` can be caught, or ends the method. -/
@[update] def awaitFailure (other : Principal) (caught : Bool) : Update String := do
  counter.modify (· + 1)
  if caught then
    try await (Other.addThenFail other 5); return "?" catch e => return s!"caught: {e}"
  else await (Other.addThenFail other 5); return "?"

/-! ## Several things at a time -/

@[update] def many (other : Principal) (n : Nat) : Update (Array Nat) :=
  awaitAll ((Array.range n).map fun i => Other.push other (toString i))

@[update] def someFail (other : Principal) : Update (Array Bool) :=
  return (← tryAwaitAll #[(Other.add other 1).map fun _ => (), Other.addThenFail other 1, Other.wait default 1]).map (·.isOk)

@[update] def futures (other : Principal) : Update (Args (Nat × String)) := do
  let a ← start (await (Other.add other 1))
  let b ← start do
    let x ← await (Other.add other 10)
    let y ← await (Other.add other 100)
    return x + y
  let failing ← start (await (Other.addThenFail other 0))
  note "everything has started"
  let failed ← try await failing; pure "?" catch _ => pure "failed"
  let b ← await b
  let (c, d) ← both (await (Other.add other 1000)) (return 5)
  -- A future can be awaited more than once.
  return args((← await a) + (← await a) + b + c + d, failed)

/-- Traps after the first of two responses. The other one comes later. -/
@[update] def trapsAmongMany (other : Principal) : Update Unit := do
  try
    let slow ← start (await (Other.wait other 0))
    discard <| await (Other.add other 1)
    if (← getCount) then trap "after the first response"
    await slow
  finally cleaned.modify (· + 1)
where getCount : Read Bool := return true

/-- What was finished before the trap is not cleaned up again. The other canister is called in the cleaning
up, which is not possible then, and does not stop the outer block's cleaning up. -/
@[update] def cleansOnce (other : Principal) : Update Unit := do
  try
    try discard <| await (Other.add other 1) finally cleaned.modify (· + 1)
    try
      discard <| await (Other.add other 1)
      trap "after the first block"
    finally
      cleaned.modify (· + 10)
      if let .error e ← tryAwait (Other.add other 100) then note s!"cleaning up: {e}"
  finally cleaned.modify (· + 100)

initialize kept : IO.Ref (Option (Future Nat)) ← IO.mkRef none
/-- Leaves a future to another call of a method. -/
@[update] def keeps (other : Principal) : Update Unit := do
  let future ← start (await (Other.add other 1))
  (kept.set (some future) : BaseIO Unit)
@[update] def awaitsKept : Update Nat := do
  let some future ← (kept.get : BaseIO (Option (Future Nat))) | fail "there is none"
  await future

/-- Answers before what it leaves behind is done. -/
@[update] def leaves (other : Principal) : Update String := do
  detach do
    discard <| await (Other.add other 1)
    note "done"
  note "answered"
  return "answer"

@[update] def sends (other : Principal) : Update Unit := (Other.add other 1).send

/-- A thousand and more turns with and without waiting take neither stack nor memory. -/
@[update] def loops (other : Principal) (waiting quick : Nat) : Update Nat := do
  let mut sum := 0
  for _ in [0:waiting] do sum := sum + (← await (Other.double other 1))
  for i in [0:quick] do
    counter.modify (· + 1)
    sum := sum + i % 2
  return sum

/-! ## Cycles -/

/-- What the other canister took, what it gave back, and what this one lost. -/
@[update] def pay (other : Principal) (offered taken : Nat) : Update (Nat × Nat × Nat) := do
  let before ← cycleBalance
  let took ← await ((Other.take other taken).withCycles offered)
  return (took, ← cyclesRefunded, before - (← cycleBalance))

@[update] def meet (other : Principal) (demanded offered : Nat) : Update (Except String Unit) :=
  return (← tryAwait ((Other.demand other demanded).withCycles offered)).mapError toString

/-! ## Locks, limits and references -/

@[update] def exclusive (other : Principal) (key : String) (traps : Bool) : Update Nat := do
  locks.withLock key do
    let n ← await (Other.add other 1)
    if traps then trap "with the lock"
    return n

/-- Does not wait for longer than a second or so. -/
@[update] def impatient (other : Principal) : Update (Bool × Option Nat) := do
  let deadline ← await ((call other "deadline" () : Call (Option Nat)).boundedWait 10)
  match ← tryAwait ((Other.wait other 1).boundedWait 1) with
  | .ok () => return (false, deadline)
  | .error e => return (e.isUnknown, deadline)

@[update] def callBack (method : MethodRef .query (Nat → Nat)) (n : Nat) : Update Nat := await (method.call n)
@[update] def withReference (other : Principal) (n : Nat) : Update Nat := do
  await (call other "callBack" args(← methodRef% double, n))

@[update] def echoed (other : Principal) (size : Nat) : Update Bool := do
  let data : ByteArray := ⟨(Array.range size).map (·.toUInt8)⟩
  return (← await (Other.echo other data)) == data
@[update] def doubled (other : Principal) (size : Nat) : Update Bool := do
  let n := 1 <<< (8 * size) - 1
  return (← await (Other.double other n)) == 2 * n

/-- An argument of any size, which is no message. -/
@[update] def sized (other : Principal) (size : Nat) : Update String := do
  match ← tryAwait (Call.raw other "add" ⟨.replicate size 0⟩) with
  | .ok _ => return "?"
  | .error e => return toString e

@[composite_query] def quadruple (other : Principal) (n : Nat) : CompositeQuery Nat := do
  await (Other.double other (← await (Other.double other n)))
@[composite_query] def cannotPay (other : Principal) : CompositeQuery String := do
  match ← tryAwait ((Other.double other 1).withCycles 1) with
  | .ok _ => return "?"
  | .error e => return toString e

export_canister

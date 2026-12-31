import IC.Api
import IC.Candid.Class
import IC.Candid.Reference
import IC.State

/-!
Calls to other canisters.

    /-- A method of another canister. -/
    def balanceOf (ledger : Principal) : Account → Call Nat :=
      remote ledger "icrc1_balance_of"

    @[update] def twice (ledger : Principal) (account : Account) : Update Nat := do
      return 2 * (← await (balanceOf ledger account))

A `Call` is a value, and making one does nothing. `await` makes the call and waits for the
response. The code after it runs in another message execution. In between, the canister works
on other messages, so what was read of its state before may be out of date.

The system promises that a call has exactly one response. It does not promise that the callee
gets the call, or when the response comes: a callee that never answers keeps its caller from
being stopped and upgraded, unless the call is made with `boundedWait`. Then the system
answers in its place after some time, and the caller does not learn whether the callee has
worked on the call (`CallError.isUnknown`).
-/

namespace IC

/-! ## Calls as values -/

/-- How long to wait for a response. -/
inductive Wait where
  /-- For as long as it takes. -/
  | unbounded
  /-- About this long. The system limits it to 5 minutes. -/
  | bounded (seconds : UInt32)
  deriving DecidableEq, Repr, Inhabited

/-- A call of a method of another canister, for `await`, `tryAwait` or `send` to make. -/
structure Call (α : Type) where
  callee : Principal
  method : String
  /-- The argument, encoded. -/
  argument : ByteArray
  /-- The cycles to send along. What the callee does not accept comes back with the response. This
  is found out when the call is made, and can be what the call costs then. If it throws, the call
  is not made. -/
  cycles : EIO String Nat := pure 0
  wait : Wait := .unbounded
  /-- Reads the reply, or says what is wrong with it. -/
  decode : ByteArray → Except String α
  /-- Whether the method is a query by its interface. If a canister makes the call this changes nothing, but a test sends a query then. -/
  isQuery : Bool := false

namespace Call

/-- Sends this many cycles along. After the `await`, `cyclesRefunded` says how many of them came back. -/
def withCycles (call : Call α) (cycles : Nat) : Call α := { call with cycles := pure cycles }

/-- Waits for about `seconds`, at most 5 minutes, and then for a response from the system that
the outcome is unknown. Use it for calls that can be made twice, or whose effect can be asked
for later, and for callees that may never answer. -/
def boundedWait (call : Call α) (seconds : UInt32 := 300) : Call α := { call with wait := .bounded seconds }

/-- Changes the reply. -/
def map (f : α → β) (call : Call α) : Call β := { call with decode := fun bytes => (call.decode bytes).map f }

instance : Functor Call := ⟨fun f call => call.map f, fun a call => call.map fun _ => a⟩

/-- A call with an argument and a reply that are not Candid, or are encoded already. -/
def raw (callee : Principal) (method : String) (argument : ByteArray) : Call ByteArray :=
  { callee, method, argument, decode := .ok }

end Call

/-- A call of `method`, with one argument, or `()` for none, or `args(a, b, …)` for
more:

    await (call ledger "icrc1_balance_of" account : Call Nat)
-/
def call [CandidArgs α] [CandidArgs β] (callee : Principal) (method : String) (arguments : α) : Call β :=
  { callee, method, argument := encodeCandid arguments, decode := fun bytes => (decodeCandid β bytes).mapError toString }

/-- The Lean types of methods: `α → β → Call γ` takes two arguments, and replies with `γ`. -/
class Remote (σ : Type) where
  /-- The types of the arguments. -/
  types : List Candid.Ty
  /-- The function, given how to make a call from what appends the arguments to a message. -/
  function : ((ByteArray → ByteArray) → Call Unit) → σ

instance [CandidArgs α] : Remote (Call α) where
  types := []
  function call := { call id with decode := fun bytes => (decodeCandid α bytes).mapError toString }

instance [CandidType α] [Remote σ] : Remote (α → σ) where
  types := CandidType.type α :: Remote.types σ
  function call := fun a => Remote.function fun rest => call fun message => rest (CandidType.encode a message)

/-- A method of another canister as a function that makes calls of it. Its type is the
method's: `remote ledger "icrc1_transfer" : TransferArg → Call (Except TransferError Nat)`.
`isQuery` is for tests, which send a query then (see `Call.isQuery`). -/
@[inline] def remote [Remote σ] (callee : Principal) (method : String) (isQuery : Bool := false) : σ :=
  let header := Candid.header (Remote.types σ)
  Remote.function fun values => { callee, method, argument := values header, decode := fun _ => .ok (), isQuery }

/-- The function that makes calls of a method with the signature `σ`. -/
class Callable (σ : Type) (φ : outParam Type) where
  remote : Remote φ

instance [CandidType α] [Callable β φ] : Callable (α → β) (α → φ) := ⟨@instRemoteForallOfCandidType _ _ _ (Callable.remote β)⟩
instance (priority := low) [CandidArgs α] : Callable α (Call α) := ⟨inferInstance⟩

/-- Calls of the method that a reference refers to. -/
def MethodRef.call [Callable σ φ] (method : MethodRef kind σ) : φ :=
  @remote φ (Callable.remote σ) method.canister method.method (kind matches .query | .compositeQuery)

/-! ## Making calls -/

namespace Call

/-- The cycles to send along, or why the call cannot be made. For some of the reasons here the
system would not refuse the call, but trap. The name of the method, for one, may come from
somebody else, in a `MethodRef`. -/
private def prepare (call : Call α) (canSendCycles : Bool) : BaseIO (Except CallError Nat) := do
  if call.method.utf8ByteSize > 20_000 then return .error (.notSent "the name of the method is too long")
  if call.method.utf8ByteSize + call.argument.size > 10 * 1024 * 1024 then return .error (.notSent "the argument is too large")
  match ← call.cycles.toBaseIO with
  | .error reason => return .error (.notSent reason)
  | .ok cycles =>
    if cycles > 0 && !canSendCycles then return .error (.notSent "a composite query cannot send cycles")
    if cycles ≥ 2 ^ 128 then return .error (.notSent "too many cycles")
    let cost ← System.costCall call.method.utf8ByteSize.toUInt64 call.argument.size.toUInt64
    if cost + cycles > (← System.canisterLiquidCycleBalance) then
      return .error (.notSent s!"it needs {cost + cycles} cycles, more than the canister can spend")
    return .ok cycles

/-- Makes the call that `System.callNew` or `System.callNewOneway` began. -/
private def finish (call : Call α) (cycles : Nat) : BaseIO (Except CallError Unit) := do
  System.callDataAppend call.argument
  if cycles > 0 then System.callCyclesAdd (cycles >>> 64).toUInt64 cycles.toUInt64
  if let .bounded seconds := call.wait then System.callWithBestEffortResponse seconds
  match ← System.callPerform with
  | 0 => return .ok ()
  | code => return .error (.notSent s!"the system did not take it (error {code}): too many calls are open, or the canister is short of cycles")

/-- Makes the call. `k` gets the response, in a later message execution. If the call was not
made the result says why, and `k` is not used. -/
private def perform (call : Call α) (canSendCycles : Bool) (task : Task) (k : Except CallError α → BaseIO Unit) :
    BaseIO (Except CallError Unit) := do
  if ← task.isCancelled then return .error (.notSent "the method has trapped, and only cleans up")
  match ← call.prepare canSendCycles with
  | .error e => return .error e
  | .ok cycles =>
    System.callNew call.callee.bytes call.method
      (onReply := task.resume do k ((call.decode (← System.msgArgData)).mapError .badReply))
      (onReject := task.resume do k (.error (.rejected (← System.msgRejectCode) (← System.msgRejectMsg))))
      (onCleanup := task.cancel)
    call.finish cycles

/-- Makes the call and does not wait for the response, or learn of it. Throws if the call was
not made. -/
def send (call : Call α) : AtomicM .task Unit := do
  let cycles ← orThrow (← call.prepare true)
  System.callNewOneway call.callee.bytes call.method
  orThrow (← call.finish cycles)
where
  orThrow {α : Type} : Except CallError α → AtomicM .task α
    | .ok a => return a
    | .error e => throw (.call e)

end Call

/-- Makes the call and waits for its response, which may be an error. -/
def tryAwait [MonadAsync m c] [Calls c] (call : Call α) : m (Except CallError α) := liftAsync fun task => do
  -- The response comes in a later message execution. By then the cell is filled.
  let waiter ← IO.mkRef (none : Option (Except Error (Except CallError α) → BaseIO Unit))
  let made ← call.perform (Calls.withCycles c) task fun response => do
    if let some k ← waiter.swap none then k (.ok response)
  return match made with
    | .error e => .done (.error e)
    | .ok () => .waiting fun k => waiter.set (some k)

/-- What `await` waits for: a `Call`, or a `Future`. -/
class Awaitable (τ : Type) (c : Context) (α : outParam Type) where
  /-- Waits for the result. -/
  wait : τ → AsyncM c α

instance [Calls c] : Awaitable (Call α) c α where
  wait call := do
    match ← tryAwait call with
    | .ok a => return a
    | .error e => throw (.call e)

/-- Makes a call and waits for the response, or waits for the result of what has been started. If
the call fails, or what has been started did, this throws an error. -/
def await [MonadAsync m c] [Awaitable τ c α] (x : τ) : m α := liftAsync (c := c) (Awaitable.wait x)

/-! ## Doing several things at a time -/

/-- The result of something that `start` started, for `await` to wait for. -/
structure Future (α : Type) where
  private mk ::
  /-- The result, or those who wait for it. -/
  private state : IO.Ref (Except (List (Except Error α → BaseIO Unit)) (Except Error α))
  /-- The call of the method that it belongs to. Nobody else can wait for it: the system runs
  what follows a response as a part of the call that asked for it. -/
  private task : Task

/-- Gives the result to all who wait for it, of whom the last one comes first in the list. This is not a part of `start`, since
`forM` is not always a loop in a function that has instances as arguments (see `IC.Candid.pushEach`). -/
private def wake (waiters : List (Except Error α → BaseIO Unit)) (result : Except Error α) : BaseIO Unit :=
  waiters.reverse.forM fun k => drive (k result)

/-- Runs `x` until it waits for something, and then goes on with the code after
`start`:

    let price ← start (await (priceOf token))
    let balance ← await (balanceOf account)
    return balance * (← await price)

An error in `x` is thrown when the future is awaited. -/
def start [MonadAsync m c] (x : AsyncM c α) : m (Future α) := liftAsync fun task => do
  let state ← IO.mkRef (.error [])
  x.run task fun result => do
    match ← state.swap (.ok result) with
    | .error waiters => wake waiters result
    | .ok _ => pure ()
  return .done { state, task }

instance : Awaitable (Future α) c α where
  wait future := fun task => do
    unless ← future.task.same task do
      return .failed (.failure "a future can only be awaited by the call of the method that started it")
    match ← future.state.get with
    | .ok (.ok a) => return .done a
    | .ok (.error e) => return .failed e
    | .error _ => return .waiting fun k => do
      match ← future.state.get with
      | .ok result => k result
      | .error waiters => future.state.set (.error (k :: waiters))

/-- Makes all the calls at once, and waits for all the responses, some of which may be errors. -/
def tryAwaitAll [MonadAsync m c] [Calls c] (calls : Array (Call α)) : m (Array (Except CallError α)) :=
  liftAsync (c := c) do
    let futures ← calls.mapM fun call => start (tryAwait (m := AsyncM c) call)
    futures.mapM await

/-- Makes all the calls at once, and waits for all the responses. If there is an error among
them, this throws the first one. -/
def awaitAll [MonadAsync m c] [Calls c] (calls : Array (Call α)) : m (Array α) := liftAsync (c := c) do
  (← tryAwaitAll calls).mapM fun
    | .ok a => return a
    | .error e => throw (.call e)

/-- Does both at a time: runs `x` until it waits, then `y`, and waits for both results. -/
def both [MonadAsync m c] (x : AsyncM c α) (y : AsyncM c β) : m (α × β) := liftAsync do
  let x ← start x
  let y ← start y
  return (← await x, ← await y)

/-- Runs `x` until it waits, and leaves it to go on by itself. Nobody waits for it, not even the
caller of the method. An error that it does not catch is a trap. -/
def detach [MonadAsync m c] (x : AsyncM c Unit) : m Unit := liftAsync fun task => do
  x.run task fun
    | .ok () => pure ()
    | .error e => System.trap (toString e)
  return .done ()

/-! ## Locks

Between an `await` and the code after it, the canister works on other messages, and the same
method may run for the same caller again. A lock keeps that out. -/

/-- Keys, each of which one call of a method can hold at a time. The locks of a canister are a
variable of its state that is not saved in upgrades:

    transient state locks : Locks Principal := {}

    @[update] def withdraw (amount : Nat) : Update Unit := do
      locks.withLock (← caller) do
        …
-/
structure Locks (κ : Type) where
  private held : List κ := []

instance : Inhabited (Locks κ) := ⟨{}⟩

/-- Runs `body` while holding `key`, or throws if somebody else holds it. The key is given back
when `body` ends, also with an error or a trap. -/
def State.withLock [BEq κ] [Monad m] [MonadFinally m] [MonadLiftT Write m]
    (locks : State (Locks κ)) (key : κ) (body : m α) : m α := do
  acquire
  try body finally release
where
  acquire : Write Unit := do
    if (← locks.get).held.contains key then fail "busy: an earlier call is still being worked on"
    locks.modify fun l => { held := key :: l.held }
  release : Write Unit := locks.modify fun l => { held := l.held.erase key }

end IC

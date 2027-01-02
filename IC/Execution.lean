import IC.System

/-!
How a canister's code runs, as types.

A canister works on one message at a time. A *message execution* is one function call from the
system: nothing interleaves with it, and if it traps, everything it did is undone. A method
that calls another canister and waits for the response consists of several message
executions, and the canister works on other messages between them.

The type of a function says what it may do.

| Type                | May                                                       | Waits |
|---------------------|-----------------------------------------------------------|-------|
| `View α`            | read variables, and nothing else (`IC.View`)              | no    |
| `Read α`            | read the canister's state, and run everywhere             | no    |
| `Write α`           | also change the state; not in queries                     | no    |
| `Async α`           | also call other canisters; in updates, timers, heartbeats | yes   |
| `Query α`           | `Read`, and refuse the call: a query method               | no    |
| `CompositeQuery α`  | `Query`, and call other queries: a composite query method | yes   |
| `Update α`          | all of the above: an update method                        | yes   |

(`IC.Init`, `PreUpgrade` and `Inspect` are for the hooks of the same names.)

A function that does not wait runs within one message execution. What it reads of the state
stays as it was, except for its own changes, and its changes are made together or not at all.
In one that waits, every `await` ends a message execution. After it the state may have
been changed by others, and what was done before it stays done even if the rest traps.

Code can be used wherever everything it may do is allowed: `View` in all of these, `Read` in
all but `View`, `Write` in `Async` and `Update`, `Async` in `Update`. The reverse is a type
error.
-/

namespace IC

/-! ## Contexts -/

/-- Where code runs, or can run: what the system called the canister for. -/
inductive Context where
  /-- Everywhere. -/
  | any
  /-- Wherever all nodes of the subnet run the code, and what it changes lasts: everywhere but in
  queries and `inspect_message`. -/
  | replicated
  /-- When the canister is installed or upgraded: `canister_init` and `canister_post_upgrade`. -/
  | init
  /-- At the end of the old version in an upgrade: `canister_pre_upgrade`. -/
  | preUpgrade
  /-- For a timer, a heartbeat or low memory, and the responses that these wait for. -/
  | task
  /-- For a call of an update method, and the responses that it waits for. -/
  | update
  /-- For a call of a query method. -/
  | query
  /-- For a call of a composite query method, and the responses that it waits for. -/
  | compositeQuery
  /-- To decide whether to accept an ingress message: `canister_inspect_message`. -/
  | inspect

/-- Code in this context can call other canisters, and wait for them. -/
class Calls (c : Context) where
  /-- It can send cycles along. -/
  withCycles : Bool

instance : Calls .update := ⟨true⟩
instance : Calls .task := ⟨true⟩
instance : Calls .compositeQuery := ⟨false⟩

/-! ## Errors -/

/-- Why a call to another canister came to nothing, or may have. -/
inductive CallError where
  /-- The call was not made: the canister lacks the cycles for it, or has too many calls open.
  The callee knows nothing of it. -/
  | notSent (reason : String)
  /-- The system or the callee rejected the call. Unless the error `isClean`, the callee may have
  changed its state before that. -/
  | rejected (code : UInt32) (message : String)
  /-- The callee replied, with something other than the expected type. It has done what it was
  asked for. -/
  | badReply (reason : String)
  deriving Repr, Inhabited, BEq

namespace CallError

/-- The response to a call with `boundedWait` did not come in time. The callee may have worked on
the call, or not, or may still. -/
def isUnknown : CallError → Bool
  | .rejected 6 _ => true
  | _ => false

/-- It is certain that the callee did not work on the call, and never will. -/
def isClean : CallError → Bool
  | .notSent _ | .rejected 1 _ | .rejected 2 _ | .rejected 3 _ => true
  | _ => false

/-- The reject codes of the interface specification. -/
def codeName : UInt32 → String
  | 1 => "SYS_FATAL"
  | 2 => "SYS_TRANSIENT"
  | 3 => "DESTINATION_INVALID"
  | 4 => "CANISTER_REJECT"
  | 5 => "CANISTER_ERROR"
  | 6 => "SYS_UNKNOWN"
  | n => s!"reject code {n}"

instance : ToString CallError where
  toString
    | .notSent reason => s!"the call was not made: {reason}"
    | .rejected code message => s!"the call was rejected ({codeName code}): {message}"
    | .badReply reason => s!"the reply was not understood: {reason}"

end CallError

/-- What `throw` throws in canister code, and `catch` catches.

An error that nobody catches ends the method. It *traps*, unless it is a `reject`: the message
execution is undone, and the caller gets the reason. What was done before the last `await`
is not undone. If that would leave the state wrong, catch the error and set it right. -/
inductive Error where
  /-- `fail "…"`. -/
  | failure (message : String)
  /-- `reject "…"`: refuses the call and keeps the changes of the state. -/
  | reject (message : String)
  /-- An awaited call failed. -/
  | call (error : CallError)
  deriving Repr, Inhabited, BEq

instance : ToString Error where
  toString
    | .failure message | .reject message => message
    | .call error => toString error

instance : Coe CallError Error := ⟨.call⟩

/-- Throws an error with this message. If nobody catches it, the message execution is undone,
and the caller gets the message. -/
@[inline] def fail [MonadExceptOf Error m] (message : String) : m α := throw (.failure message)

/-! ## Code that does not wait -/

/-- An error thrown in the context `c`, which is here to make the types of code for different
contexts different: Lean compares definitions by what they stand for. -/
structure Thrown (c : Context) where
  error : Error

/-- Code for the context `c` that runs within one message execution. -/
def AtomicM (c : Context) (α : Type) : Type := EIO (Thrown c) α

namespace AtomicM

@[always_inline] instance : Monad (AtomicM c) := inferInstanceAs (Monad (EIO (Thrown c)))
instance : MonadExceptOf Error (AtomicM c) where
  throw e := (throw ⟨e⟩ : EIO (Thrown c) _)
  tryCatch x handler := (tryCatch x fun e => handler e.error : EIO (Thrown c) _)
instance : MonadFinally (AtomicM c) := inferInstanceAs (MonadFinally (EIO (Thrown c)))
instance : Inhabited (AtomicM c α) := ⟨(throw ⟨default⟩ : EIO (Thrown c) α)⟩

@[always_inline, inline] def ofBaseIO (x : BaseIO α) : AtomicM c α := x.toEIO
@[always_inline, inline] def toBaseIO (x : AtomicM c α) : BaseIO (Except Error α) := do
  match ← EIO.toBaseIO x with
  | .ok a => return .ok a
  | .error e => return .error e.error

@[inline] private unsafe def castUnsafe (x : AtomicM a α) : AtomicM b α := unsafeCast x
/-- Uses the code in another context. Whoever does this has to know that it can run there. -/
@[implemented_by castUnsafe] def cast (x : AtomicM a α) : AtomicM b α := EIO.adapt (fun e => ⟨e.error⟩) x

instance : MonadLift BaseIO (AtomicM c) := ⟨ofBaseIO⟩
/-- An `IO` error is thrown as an `Error`. `IO.println` prints to the canister's log. -/
instance : MonadLift IO (AtomicM c) := ⟨IO.toEIO fun e => ⟨.failure (toString e)⟩⟩
instance : MonadLift (Except Error) (AtomicM c) := ⟨fun x => EIO.ofExcept (x.mapError fun e => ⟨e⟩)⟩
instance : MonadLift (Except String) (AtomicM c) := ⟨fun x => EIO.ofExcept (x.mapError fun e => ⟨.failure e⟩)⟩

end AtomicM

/-! ## Code that waits -/

/-- What asynchronous code for the context `c` has come to when the canister gives control back
to the system. -/
inductive Step (c : Context) (α : Type) where
  | done (a : α)
  | failed (e : Error)
  /-- It waits. `resume` has to be given what to do with the result, which happens in a
  later message execution. -/
  | waiting (resume : (Except Error α → BaseIO Unit) → BaseIO Unit)

namespace Step

instance : Inhabited (Step c α) := ⟨.failed default⟩

/-- Hands the result to `k`, now or later. -/
@[inline] def finish (s : Step c α) (k : Except Error α → BaseIO Unit) : BaseIO Unit :=
  match s with
  | .done a => k (.ok a)
  | .failed e => k (.error e)
  | .waiting resume => resume k

end Step

private initialize next : IO.Ref (Option (BaseIO Unit)) ← IO.mkRef none

/-- Runs a part of a task until it waits: `x`, and what `Step.afterReturn` leaves to be run when `x`
has returned. All code that may wait has to be started with this, unless nothing comes after it. -/
partial def drive (x : BaseIO Unit) : BaseIO Unit := do
  x
  if let some x ← next.swap none then drive x

/-- Goes on with `x` after all calls have returned to `drive`, so that the stack is empty again. This
does not wait for anything: it stays the same message execution, and nothing else runs in between. -/
@[noinline] def Step.afterReturn (x : BaseIO (Step c α)) : Step c α :=
  .waiting fun k => next.set (some do (← x).finish k)

/-- One call of a method, from its first message execution to its last. -/
structure Task where
  private mk ::
  /-- What has to be done if the task ends without finishing: the last parts of the open
  `try … finally` blocks, the innermost first. -/
  private finalizers : IO.Ref (List (Nat × BaseIO Unit))
  /-- It trapped while it waited and is over, though responses to its calls may still come. -/
  private cancelled : IO.Ref Bool
  /-- The caller has its answer. -/
  private answered : IO.Ref Bool

namespace Task

private initialize cleansUp : IO.Ref Bool ← IO.mkRef false

/-- Is this a message execution in which the system lets a task that has trapped clean up? It allows less there. -/
def isCleaningUp : BaseIO Bool := cleansUp.get

/-- `answered` if there is nobody who waits for an answer. -/
def new (answered : Bool) : BaseIO Task :=
  return { finalizers := ← IO.mkRef [], cancelled := ← IO.mkRef false, answered := ← IO.mkRef answered }

def isCancelled (t : Task) : BaseIO Bool := t.cancelled.get

/-- Is this the task that is being answered for the first time? From now on it is answered. -/
def answer (t : Task) : BaseIO Bool := return !(← t.answered.swap true)

/-- Ends a task that trapped when it was resumed. The system has undone the changes of that
message execution, and calls this so that the canister can give back what earlier ones took. -/
def cancel (t : Task) : BaseIO Unit := do
  t.cancelled.set true
  let finalizers ← t.finalizers.swap []
  cleansUp.set true
  finalizers.forM fun (_, finalizer) => drive finalizer
  cleansUp.set false

/-- Runs `x`, which handles a response. After a trap in another part of the task nothing goes on,
but its caller has yet to be told. -/
def resume (t : Task) (x : BaseIO Unit) : BaseIO Unit := do
  if ← t.isCancelled then
    if ← t.answer then System.msgReject "the method trapped while it waited for more than one response"
  else drive x

/-- Registers a finalizer, until it is removed by the number this gives. -/
def addFinalizer (t : Task) (finalizer : BaseIO Unit) : BaseIO Nat :=
  t.finalizers.modifyGet fun fs => let id := (fs.head?.map (·.1 + 1)).getD 0; (id, (id, finalizer) :: fs)

def removeFinalizer (t : Task) (id : Nat) : BaseIO Unit := t.finalizers.modify (·.eraseP (·.1 == id))

/-- Are these the same task? -/
def same (t u : Task) : BaseIO Bool := t.finalizers.ptrEq u.finalizers

end Task

/-- Code for the context `c` that may wait for other canisters, with `await`. -/
def AsyncM (c : Context) (α : Type) : Type := Task → BaseIO (Step c α)

namespace AsyncM

/-- Runs `x` until it waits, and hands its result to `k`, now or later. -/
@[inline] def run (x : AsyncM c α) (t : Task) (k : Except Error α → BaseIO Unit) : BaseIO Unit :=
  drive do (← x t).finish k

@[always_inline, inline] protected def pure (a : α) : AsyncM c α := fun _ => return .done a

/-- If `x` does not wait, this calls `f`. Otherwise it leaves the rest in the heap. -/
@[always_inline, inline] protected def bind (x : AsyncM c α) (f : α → AsyncM c β) : AsyncM c β := fun t => do
  match ← x t with
  | .done a => f a t
  | .failed e => return .failed e
  | .waiting resume => return .waiting fun k => resume fun
    | .ok a => do (← f a t).finish k
    | .error e => k (.error e)

@[always_inline, inline] protected def map (f : α → β) (x : AsyncM c α) : AsyncM c β := fun t => do
  match ← x t with
  | .done a => return .done (f a)
  | .failed e => return .failed e
  | .waiting resume => return .waiting fun k => resume fun r => k (r.map f)

/-! ### Loops and the stack

A function that calls itself last takes no stack, since Lean makes a loop of it. But in a generic
function, say `mapM`, the next round is in the `f` of a `bind`. That is another function, as `f` has
to be kept if `x` waits, and the two call each other. If a hundred thousand rounds do not wait, all
of them are on the stack, which has 5 MiB.

So generic functions get a `bind` that gives back the stack from time to time: that of the instance
of `Monad`. A `do` block is only as long as somebody wrote it, and uses the faster `AsyncM.bind`. Its
usual loops use a function that calls itself last. `DoBlock` has both, also for the monad
transformers of `AsyncM`. -/

private initialize calls : IO.Ref Nat ← IO.mkRef 0

/-- Is it time to give back the stack? It is once in 250 times. -/
@[noinline] private def stackIsDeep : BaseIO Bool :=
  calls.modifyGet fun n => if n < 250 then (false, n + 1) else (true, 0)

/-- `bind` for functions that may call themselves in `f`. -/
@[always_inline, inline] protected def bindDeep (x : AsyncM c α) (f : α → AsyncM c β) : AsyncM c β := fun t => do
  match ← x t with
  | .done a => if ← stackIsDeep then return .afterReturn (f a t) else f a t
  | .failed e => return .failed e
  | .waiting resume => return .waiting fun k => resume fun
    | .ok a => do (← f a t).finish k
    | .error e => k (.error e)

@[always_inline] instance : Monad (AsyncM c) where
  pure := AsyncM.pure
  map := AsyncM.map
  bind := AsyncM.bindDeep

/-- A loop: `next` takes an element from `s`, and gives what is left. The result `r` of a round is
the state for the next one, or ends the loop, as `view r` says. If no element is left, the result is
`last` of the state. -/
@[specialize] protected partial def loop (next : σ → Option (α × σ)) (body : α → β → AsyncM c ρ)
    (view : ρ → β ⊕ γ) (last : β → γ) (s : σ) (b : β) : AsyncM c γ := fun t => do
  let some (a, s) := next s | return .done (last b)
  match ← body a b t with
  | .done r => match view r with
    | .inl b => AsyncM.loop next body view last s b t
    | .inr c => return .done c
  | .failed e => return .failed e
  | .waiting resume => return .waiting fun k => resume fun
    | .ok r => match view r with
      | .inl b => do (← AsyncM.loop next body view last s b t).finish k
      | .inr c => k (.ok c)
    | .error e => k (.error e)

end AsyncM

/-- What `do` blocks use in `AsyncM` and in monad transformers of it: how one thing follows another,
and how a loop runs (see `AsyncM.loop`). -/
class DoBlock (m : Type → Type) where
  monad : Monad m
  loop {σ α β γ ρ : Type} (next : σ → Option (α × σ)) (body : α → β → m ρ) (view : ρ → β ⊕ γ) (last : β → γ)
    (s : σ) (b : β) : m γ

namespace DoBlock

@[always_inline] instance (priority := high) [DoBlock m] : Bind m := monad.toBind

@[always_inline] instance : DoBlock (AsyncM c) where
  monad := { pure := AsyncM.pure, map := AsyncM.map, bind := AsyncM.bind }
  loop := AsyncM.loop

@[always_inline] instance [DoBlock m] : DoBlock (ExceptT ε m) where
  monad := @ExceptT.instMonad ε m monad
  loop next body view last := loop (m := m) next (fun a b => (body a b).run)
    (fun
      | .ok r => match view r with
        | .inl b => .inl b
        | .inr c => .inr (.ok c)
      | .error e => .inr (.error e))
    (fun b => .ok (last b))

@[always_inline] instance [DoBlock m] : DoBlock (OptionT m) where
  monad := @OptionT.instMonad m monad
  loop next body view last := loop (m := m) next (fun a b => (body a b).run)
    (fun
      | some r => match view r with
        | .inl b => .inl b
        | .inr c => .inr (some c)
      | none => .inr none)
    (fun b => some (last b))

@[always_inline] instance [DoBlock m] : DoBlock (StateT τ m) where
  monad := @StateT.instMonad τ m monad
  loop next body view last s b t := loop (m := m) next (fun a (b, t) => (body a b).run t)
    (fun (r, t) => match view r with
      | .inl b => .inl (b, t)
      | .inr c => .inr (c, t))
    (fun (b, t) => (last b, t)) s (b, t)

@[always_inline] instance [DoBlock m] : DoBlock (ReaderT τ m) where
  monad := @ReaderT.instMonad τ m monad
  loop next body view last s b t := loop next (fun a b => body a b t) view last s b

/-- The loop of a `for`. -/
@[always_inline, inline] def forLoop [DoBlock m] (next : σ → Option (α × σ)) (body : α → β → m (ForInStep β))
    (s : σ) (b : β) : m β :=
  loop next body (fun | .yield b => .inl b | .done b => .inr b) id s b

@[always_inline] instance [DoBlock m] : ForIn m Lean.Loop Unit where
  forIn _ b body := forLoop (fun _ => some ((), ())) body () b

@[always_inline] instance {α : Type} [DoBlock m] : ForIn' m (Array α) α inferInstance where
  forIn' as b body := forLoop (α := { a // a ∈ as })
    (fun i => if h : i < as.size then some (⟨as[i], as.getElem_mem h⟩, i + 1) else none)
    (fun a b => body a.1 a.2 b) 0 b

@[always_inline] instance {α : Type} [DoBlock m] : ForIn' m (List α) α inferInstance where
  forIn' as b body := forLoop (α := { a // a ∈ as }) (σ := { l : List α // ∀ a ∈ l, a ∈ as })
    (fun
      | ⟨[], _⟩ => none
      | ⟨a :: l, h⟩ => some (⟨a, h a (.head l)⟩, ⟨l, fun b hb => h b (.tail a hb)⟩))
    (fun a b => body a.1 a.2 b) ⟨as, fun _ h => h⟩ b

/-- `for i in [a:b]` -/
@[always_inline] instance [DoBlock m] : ForIn' m Std.Legacy.Range Nat inferInstance where
  forIn' r b body := forLoop (α := { i // i ∈ r }) (σ := { i // r.start ≤ i ∧ (i - r.start) % r.step = 0 })
    (fun ⟨i, h⟩ => if h' : i < r.stop then
        some (⟨i, h.1, h', h.2⟩, ⟨i + r.step, Nat.le_add_right_of_le h.1, by
          rw [Nat.sub_add_comm h.1, Nat.add_mod_right]; exact h.2⟩)
      else none)
    (fun i b => body i.1 i.2 b) ⟨r.start, Nat.le_refl _, by simp⟩ b

/-- `for i in a...b` -/
@[always_inline] instance [DoBlock m] : ForIn' m (Std.Rco Nat) Nat inferInstance where
  forIn' r b body := forLoop (α := { i // i ∈ r }) (σ := { i // r.lower ≤ i })
    (fun ⟨i, h⟩ => if h' : i < r.upper then some (⟨i, h, h'⟩, ⟨i + 1, Nat.le_succ_of_le h⟩) else none)
    (fun i b => body i.1 i.2 b) ⟨r.lower, Nat.le_refl _⟩ b

/-- `for i in a...=b` -/
@[always_inline] instance [DoBlock m] : ForIn' m (Std.Rcc Nat) Nat inferInstance where
  forIn' r b body := forLoop (α := { i // i ∈ r }) (σ := { i // r.lower ≤ i })
    (fun ⟨i, h⟩ => if h' : i ≤ r.upper then some (⟨i, h, h'⟩, ⟨i + 1, Nat.le_succ_of_le h⟩) else none)
    (fun i b => body i.1 i.2 b) ⟨r.lower, Nat.le_refl _⟩ b

end DoBlock

namespace AsyncM

instance : Inhabited (AsyncM c α) := ⟨fun _ => return default⟩

instance : MonadExceptOf Error (AsyncM c) where
  throw e := fun _ => return .failed e
  tryCatch x handler := fun t => do
    match ← x t with
    | .failed e => handler e t
    | .done a => return .done a
    | .waiting resume => return .waiting fun k => resume fun
      | .ok a => k (.ok a)
      | .error e => do (← handler e t).finish k

/-- `try … finally`. If the task traps while it waits in the first part, the last part runs
too, in a message execution of its own that the system starts for this. There is nothing to
wait for then: a call made there fails, which ends the last part. -/
instance : MonadFinally (AsyncM c) where
  tryFinally' {α β} x finalizer := fun t => do
    let id ← t.addFinalizer do (← finalizer none t).finish fun _ => pure ()
    let finish (r : Except Error α) : BaseIO (Step c (α × β)) := do
      t.removeFinalizer id
      match r with
      | .ok a => match ← finalizer (some a) t with
        | .done b => return .done (a, b)
        | .failed e => return .failed e
        | .waiting resume => return .waiting fun k => resume fun r => k (r.map (a, ·))
      | .error e => match ← finalizer none t with
        | .done _ => return .failed e
        | .failed e' => return .failed e'
        | .waiting resume => return .waiting fun k => resume fun
          | .ok _ => k (.error e)
          | .error e' => k (.error e')
    match ← x t with
    | .done a => finish (.ok a)
    | .failed e => finish (.error e)
    | .waiting resume => return .waiting fun k => resume fun r => do (← finish r).finish k

@[always_inline, inline] def ofAtomic (x : AtomicM a α) : AsyncM c α := fun _ => do
  match ← EIO.toBaseIO x with
  | .ok a => return .done a
  | .error e => return .failed e.error

@[inline] private unsafe def castUnsafe (x : AsyncM a α) : AsyncM b α := unsafeCast x
/-- Uses the code in another context. Whoever does this has to know that it can run there. -/
@[implemented_by castUnsafe] def cast (x : AsyncM a α) : AsyncM b α := fun t => do
  match ← x t with
  | .done a => return .done a
  | .failed e => return .failed e
  | .waiting resume => return .waiting resume

/-- Runs code for which nobody waits, as a task of its own. An error that it does not catch is a
trap. -/
@[inline] def runAlone (x : AsyncM c Unit) : BaseIO Unit := do
  x.run (← Task.new (answered := true)) fun
    | .ok () => pure ()
    | .error e => System.trap (toString e)

instance : MonadLift (AtomicM c) (AsyncM c) := ⟨ofAtomic⟩
instance : MonadLift BaseIO (AsyncM c) := ⟨fun x _ => return .done (← x)⟩

end AsyncM

/-- The monads in which code can wait: `AsyncM c`, and monad transformers of it, such as
`ExceptT TransferError Update`. -/
class MonadAsync (m : Type → Type) (c : outParam Context) where
  liftAsync : AsyncM c α → m α

export MonadAsync (liftAsync)

instance : MonadAsync (AsyncM c) c := ⟨id⟩
instance [Monad m] [MonadAsync m c] : MonadAsync (ExceptT ε m) c := ⟨fun x => ExceptT.lift (liftAsync x)⟩
instance [Monad m] [MonadAsync m c] : MonadAsync (OptionT m) c := ⟨fun x => OptionT.lift (liftAsync x)⟩
instance [Monad m] [MonadAsync m c] : MonadAsync (StateT σ m) c := ⟨fun x => StateT.lift (liftAsync x)⟩
instance [MonadAsync m c] : MonadAsync (ReaderT ρ m) c := ⟨fun x _ => liftAsync x⟩

/-! ## The types of canister code -/

/-- Code that reads the canister's state. It can run everywhere. -/
abbrev Read := AtomicM .any
/-- Code that changes the canister's state, within one message execution. It can run everywhere
but in queries and in `inspect_message`, whose changes would be lost. -/
abbrev Write := AtomicM .replicated
/-- Code that calls other canisters: a timer or heartbeat, or a part of an update method. -/
abbrev Async := AsyncM .task
/-- An update method, or a part of one that uses what comes with its call: the caller's cycles,
and the possibility to refuse. -/
abbrev Update := AsyncM .update
/-- A query method. It runs on one node, or on all if another canister calls it. -/
abbrev Query := AtomicM .query
/-- A composite query method, which can call other queries on the same subnet. -/
abbrev CompositeQuery := AsyncM .compositeQuery
/-- What runs when the canister is installed or upgraded. -/
abbrev Init := AtomicM .init
/-- What runs in the old version of the canister before an upgrade. -/
abbrev PreUpgrade := AtomicM .preUpgrade
/-- What decides whether to accept an ingress message. -/
abbrev Inspect := AtomicM .inspect

/-! ## What can be used where -/

/-- Code for the context `a` can run in the context `b` as well. -/
class Includes (b a : Context) : Prop

instance : Includes c c := ⟨⟩
instance : Includes c .any := ⟨⟩
instance : Includes .init .replicated := ⟨⟩
instance : Includes .preUpgrade .replicated := ⟨⟩
instance : Includes .task .replicated := ⟨⟩
instance : Includes .update .replicated := ⟨⟩
instance : Includes .update .task := ⟨⟩
instance : Includes .update .query := ⟨⟩
instance : Includes .compositeQuery .query := ⟨⟩

@[always_inline] instance [Includes b a] : MonadLiftT (AtomicM a) (AtomicM b) := ⟨AtomicM.cast⟩
@[always_inline] instance [Includes b a] : MonadLiftT (AtomicM a) (AsyncM b) := ⟨AsyncM.ofAtomic⟩
@[always_inline] instance [Includes b a] : MonadLiftT (AsyncM a) (AsyncM b) := ⟨AsyncM.cast⟩

/-- Refuses the call that is being answered, and keeps the changes that were made: the caller
gets the reject code `CANISTER_REJECT` and the message. To undo the changes use `fail`. -/
def reject (message : String) : Query α := throw (.reject message)

end IC

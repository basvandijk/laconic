/-
Timers: code that runs later, or again and again.

    @[every minutes 5] def sweep : Async Unit := do …

    @[update] def remind (text : String) : Update Unit := do
      discard <| setTimer (hours 1) do print text

A timer runs in a message execution of its own. If its code traps, the changes of that message
execution are undone, and nothing else is: other timers go on, and one that repeats runs
again when it is time for that. It runs at its time or a little later, by seconds or more if the
subnet is busy or the canister has been stopped.

An upgrade removes all timers, except those of `@[every …]`, which start anew. A timer that is
set in `@[canister_init]` and is to outlast upgrades has to be set in `@[post_upgrade]` as well.
-/
import IC.Api

namespace IC

/-- A timer that has been set. -/
structure Timer where
  private mk ::
  /-- What it does, until it is cancelled or has begun for the last time. -/
  private code : IO.Ref (Option (Async Unit))
  private interval? : Option Duration
  /-- It has begun, and is not finished. -/
  private busy : IO.Ref Bool

/-! ## The queue -/

namespace TimerQueue

/-- A turn of a timer. -/
structure Turn where
  time : Time
  /-- Turns for the same time are taken in the order in which they were added. -/
  number : Nat
  timer : Timer

/-- The turns that are to come, as a leftist heap: none comes before the one above it, and the
way to the right is the shortest one to an end, so it takes at most `log₂ n` steps. -/
inductive Queue where
  | empty
  | node (length : Nat) (first : Turn) (left right : Queue)

instance : Inhabited Queue := ⟨.empty⟩

/-- The number of steps to the right. -/
def Queue.length : Queue → Nat
  | empty => 0
  | node n .. => n

def Queue.merge : Queue → Queue → Queue
  | empty, q | q, empty => q
  | p@(node _ t l r), q@(node _ t' l' r') =>
    if t.time < t'.time || (t.time == t'.time && t.number < t'.number) then join t l (r.merge q)
    else join t' l' (p.merge r')
termination_by p q => sizeOf p + sizeOf q
decreasing_by all_goals subst_vars; simp only [Queue.node.sizeOf_spec]; omega
where
  join (t : Turn) (p q : Queue) : Queue :=
    if q.length ≤ p.length then node (q.length + 1) t p q else node (p.length + 1) t q p

/-- The turns to come, and the number for the next one. -/
initialize queue : IO.Ref (Queue × Nat) ← IO.mkRef (.empty, 0)

def add (time : Time) (timer : Timer) : BaseIO Unit :=
  queue.modify fun (q, number) => (q.merge (.node 1 { time, number, timer } .empty .empty), number + 1)

/-- Asks the system to call when the next turn has come. -/
def awaitTurn : Write Unit := do
  if let .node _ t .. := (← queue.get).1 then discard <| setGlobalTimer (min t.time (2 ^ 64 - 1)).toUInt64

end TimerQueue

open TimerQueue

/-! ## Setting timers -/

/-- Runs `x` once, after `delay`. With the delay 0 that is as soon as this message execution is
over: a way to call other canisters from `@[canister_init]`, or to go on with long work. -/
def setTimer (delay : Duration) (x : Async Unit) : Write Timer := do
  let timer := { code := ← IO.mkRef (some x), interval? := none, busy := ← IO.mkRef false }
  add ((← time) + delay) timer
  awaitTurn
  return timer

/-- Runs `x` every `interval`, for the first time after one interval. If `x` waits for other
canisters and is not finished when its next turn comes, that turn is left out. So are turns
that the canister has missed. -/
def setInterval (interval : Duration) (x : Async Unit) : Write Timer := do
  let interval := max interval 1
  let timer := { code := ← IO.mkRef (some x), interval? := some interval, busy := ← IO.mkRef false }
  add ((← time) + interval) timer
  awaitTurn
  return timer

namespace Timer

/-- The timer does not begin again. If it has begun and waits for something, it goes on. -/
def cancel (timer : Timer) : Write Unit := timer.code.set none

/-- Is the timer going to begin, once or again? -/
def isSet (timer : Timer) : Read Bool := return (← timer.code.get).isSome

/-! ## Running them

The system has one timer for a canister, and calls `canister_global_timer` when its time has come.
If the timers ran there, a trap in one of them would undo what the others did, and nothing would set
the system's timer again. So that function only takes out the turns that have come, and makes a
call for each. The system promises that every call gets one response, whatever becomes of it, and
that the response is a message execution of its own. There the timer runs. The call is one of this
canister to itself, for a method that it does not have, so there is nothing that others could call. -/

private def methodName := "laconic timer"

/-- Runs `x` in a message execution of its own. `false` if that is not possible now. -/
private def runApart (x : BaseIO Unit) (onCleanup : BaseIO Unit := pure ()) : BaseIO Bool := do
  if (← System.costCall methodName.utf8ByteSize.toUInt64 0) > (← System.canisterLiquidCycleBalance) then return false
  System.callNew (← System.canisterSelf) methodName x x onCleanup
  return (← System.callPerform) == 0

/-- Begins the timer's turn. `false` if that is not possible now. -/
private def begin (timer : Timer) : BaseIO Bool := do
  let over : BaseIO Unit := timer.busy.set false
  let forget : BaseIO Unit := if timer.interval?.isNone then timer.code.set none else pure ()
  let run : BaseIO Unit := do
    -- It may have been cancelled since the call.
    let some code ← timer.code.get | over
    forget
    AsyncM.runAlone (c := .task) (tryFinally code over)
  let called ← runApart run (onCleanup := do forget; over)
  if called then timer.busy.set true
  return called

/-- Takes at most `n` of the turns that have come by `now`, the first ones first. The result is
when to try again, if that is not at the time of the next turn. -/
private def takeTurns (now : Time) : Nat → BaseIO (Option Time)
  | 0 => return some now
  | n + 1 => do
    let (.node _ turn left right, number) ← queue.get | return none
    if turn.time > now then return none
    let timer := turn.timer
    if (← timer.code.get).isSome then
      -- Without cycles, or with too many calls open, it has to wait.
      unless ← (pure (← timer.busy.get) <||> timer.begin) do return some (now + seconds 10)
      if let some interval := timer.interval? then
        queue.set (left.merge right, number)
        add (turn.time + ((now - turn.time) / interval + 1) * interval) timer
        return ← takeTurns now n
    queue.set (left.merge right, number)
    takeTurns now n

/-- What `canister_global_timer` does. -/
def runDue : AtomicM .task Unit := do
  -- The system lets a canister have 500 calls to itself open. Leave some of them to others.
  match ← takeTurns (← time) 250 with
  | none => awaitTurn
  | some t => discard <| setGlobalTimer t.toUInt64

open CertifiedData in
/-- What `canister_global_timer` does in a canister that certifies something, where `own` is what it does otherwise. The system may
have called only for what waited to be certified. If the canister's time has come as well, `own` runs apart: a trap in it would undo
what has been certified. -/
def runCertifying (own : AsyncM .task Unit) : AsyncM .task Unit := do
  let waited ← settle
  let due ← isDue
  if due && !waited then return ← own
  if due then discard <| runApart ownIfDue (onCleanup := do timer.set 0; discard arm)
  -- Until `own` runs the canister's time is not over, and another message may still move it. So the timer stays on.
  discard arm
where
  isDue : BaseIO Bool := do
    let time ← timer.get
    return time != 0 && time ≤ (← System.time)
  ownIfDue : BaseIO Unit := do
    if ← isDue then
      timer.set 0
      -- If the system's timer is off, `own` has run already.
      if (← arm) != 0 then AsyncM.runAlone own

end Timer

end IC

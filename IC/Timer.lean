import IC.Api

/-!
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

namespace IC

/-- A timer that has been set. -/
structure Timer where
  private mk ::
  /-- What it does, until it is cancelled or has begun for the last time. -/
  private code : IO.Ref (Option (Async Unit))
  private interval? : Option Duration
  /-- It has begun, and is not finished. -/
  private busy : IO.Ref Bool
  /-- What to do when its code has trapped. No calls are possible then. -/
  private afterTrap : Write Unit := pure ()
  /-- It is given up if the system's timer cannot begin it at once. -/
  private optional : Bool := false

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
def awaitTurn : BaseIO Unit := do
  if let .node _ t .. := (← queue.get).1 then discard <| System.globalTimerSet (min t.time (2 ^ 64 - 1)).toUInt64

/-- Is the turn of a timer that runs once still in the queue? While the call for it is open it is not, although the timer is set. If a
snapshot from that moment is loaded, the response never comes. -/
def contains (timer : Timer) : BaseIO Bool := return (← timer.code.get).isSome && !(← timer.busy.get)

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

/-- Begins the timer's turn, if there are cycles for so many calls. `false` if that is not possible now. -/
private def begin (timer : Timer) (calls : Nat := 1) : BaseIO Bool := do
  if calls * (← System.costCall methodName.utf8ByteSize.toUInt64 0) > (← System.canisterLiquidCycleBalance) then return false
  let over : BaseIO Unit := timer.busy.set false
  let forget : BaseIO Unit := if timer.interval?.isNone then timer.code.set none else pure ()
  let run : BaseIO Unit := do
    -- It may have been cancelled since the call.
    let some code ← timer.code.get | over
    forget
    AsyncM.runAlone (c := .task) (tryFinally code over)
  System.callNew (← System.canisterSelf) methodName run run (onCleanup := do forget; over; AsyncM.runAlone (c := .task) timer.afterTrap)
  if (← System.callPerform) != 0 then return false
  timer.busy.set true
  return true

/-- Runs `x` as soon as this message execution is over, in one of its own, like `setTimer 0`, and `afterTrap` if its first part traps. With `now` it does not
wait for the system's timer, so it is mostly done in the same round. An installation or an upgrade cannot do that, since the system allows no calls there.
If that is not possible either, without cycles or with too many calls open, `x` does not run at all. -/
def Internal.start (x : Async Unit) (afterTrap : Write Unit) (now : Bool) : Write Timer := do
  let timer := { code := ← IO.mkRef (some x), interval? := none, busy := ← IO.mkRef false, afterTrap, optional := true }
  -- After a trap no call is possible, and while this one is open, the system sets cycles aside that the method may need for calls of its own. Then the
  -- system's timer has to do.
  unless ← (pure (now && !(← Task.isCleaningUp)) <&&> timer.begin (calls := 10)) do
    add (← time) timer
    awaitTurn
  return timer

/-- Takes at most `n` of the turns that have come by `now`, the first ones first. The result is
when to try again, if that is not at the time of the next turn. -/
private def takeTurns (now : Time) : Nat → BaseIO (Option Time)
  | 0 => return some now
  | n + 1 => do
    let (.node _ turn left right, number) ← queue.get | return none
    if turn.time > now then return none
    let timer := turn.timer
    if (← timer.code.get).isSome then
      -- Without cycles, or with too many calls open, it has to wait. Each try costs 6 million cycles, too much for one that is not needed.
      unless ← (pure (← timer.busy.get) <||> timer.begin) do
        if timer.optional then timer.code.set none else return some (now + seconds 10)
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
  | some t => discard <| System.globalTimerSet t.toUInt64

end Timer

end IC

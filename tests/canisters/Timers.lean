import IC
open IC

/-! Timers: that they run on time and in order, by themselves, and once. -/

state events : Array String := #[]
transient state intervals : Array Timer := #[]
state turns : Nat := 0

def note (event : String) : Write Unit := events.modify (·.push event)

@[query] def getEvents : Read (Array String) := events.get
@[query] def getTurns : Read Nat := turns.get

@[every seconds 7] def always : Write Unit := note "always"

/-- A canister cannot make calls while it is installed, but a timer can that is set then. -/
@[canister_init] def setup : Init Unit := do
  discard <| setTimer 0 do
    let me ← await (call (← canisterSelf) "whoami" () : Call Principal)
    note s!"started: {me == (← canisterSelf)}"

@[update] def whoami : Read Principal := caller

/-- Timers set out of order, one of which traps, and one that is cancelled. -/
@[update] def several : Update Unit := do
  discard <| setTimer (seconds 3) (note "third")
  discard <| setTimer (seconds 1) (note "first")
  let cancelled ← setTimer (seconds 1) (note "never")
  discard <| setTimer (seconds 2) do
    note "trapping"
    trap "a timer that traps"
  discard <| setTimer (seconds 2) (note "second")
  cancelled.cancel

/-- A timer that sets itself again. -/
partial def countDown (n : Nat) : Async Unit := do
  note s!"count {n}"
  if n > 0 then discard <| setTimer (seconds 1) (countDown (n - 1))

@[update] def startCounting : Update Unit := countDown 2

/-- A timer that traps after an `await`, and what comes of its `finally`. -/
@[update] def late : Update Unit := do
  discard <| setInterval (seconds 1) do
    try
      discard <| await (call (← canisterSelf) "whoami" () : Call Principal)
      note "undone"
      fail "too late"
    finally note "cleaned up"

@[update] def startInterval : Update Unit := do
  let timer ← setInterval (seconds 1) (turns.modify (· + 1))
  intervals.modify (·.push timer)

/-- An interval whose code traps before it waits for anything. -/
@[update] def startTrapping : Update Unit := do discard <| setInterval (seconds 1) (trap "every second")

@[update] def stopInterval : Update Bool := do
  for timer in ← intervals.get do timer.cancel
  (← intervals.get).anyM (·.isSet)

/-- An interval whose code takes as long as somebody lets it. -/
@[update] def startSlow : Update Unit := do
  discard <| setInterval (seconds 1) do
    turns.modify (· + 1)
    discard <| tryAwait (Management.httpRequest { url := "https://example.com/" })

/-- Two timers that run once, one of which traps. -/
@[update] def startOnce : Update Unit := do
  for code in [note "once", trap "once"] do
    let timer ← setTimer (seconds 1) code
    intervals.modify (·.push timer)

@[query] def areSet : Query (Array Bool) := do (← intervals.get).mapM (·.isSet)

/-- More at a time than one message execution starts. -/
@[update] def many (n : Nat) : Update Unit := do
  for _ in [0:n] do discard <| setTimer (seconds 1) (turns.modify (· + 1))

export_canister

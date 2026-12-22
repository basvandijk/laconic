import IC
open IC

/-! The system's timer, for a canister that does without `IC.Timer`. -/

state rung : Nat := 0

@[global_timer] def ring : Async Unit := rung.modify (· + 1)

/-- Sets the timer, and gives the time that it was set to before. -/
@[update] def wakeMe (time : UInt64) : Update UInt64 := System.globalTimerSet time

@[query] def getRung : Query Nat := rung.get

export_canister

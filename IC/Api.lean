/-
What a canister can ask of the system: the System API of the interface specification, with
the contexts in which its functions exist as types.
-/
import IC.Execution
import IC.Principal

namespace IC

/-! ## Time -/

/-- A length of time in nanoseconds. -/
abbrev Duration := Nat
/-- Nanoseconds since the beginning of 1970, in UTC. -/
abbrev Time := Nat

def nanoseconds (n : Nat) : Duration := n
def microseconds (n : Nat) : Duration := n * 1000
def milliseconds (n : Nat) : Duration := n * 1000000
def seconds (n : Nat) : Duration := n * 1000000000
def minutes (n : Nat) : Duration := seconds (n * 60)
def hours (n : Nat) : Duration := minutes (n * 60)
def days (n : Nat) : Duration := hours (n * 24)

/-- The time. It stands still during a message execution, and never goes back. -/
def time : Read Time := return (← System.time).toNat

/-! ## Who -/

/-- A principal that the system gave, which has no more bytes than one can have. -/
private def principalOfSystem (bytes : ByteArray) : Principal := (Principal.ofBytes? bytes).getD default

/-- Who sent the message: a user, or a canister that called this one. `Principal.anonymous` is
anybody. For a timer or a heartbeat it is the management canister, and during an
installation or upgrade the one who asked for that. -/
def caller : Read Principal := return principalOfSystem (← System.msgCaller)

/-- This canister. -/
def canisterSelf : Read Principal := return principalOfSystem (← System.canisterSelf)

/-- The subnet that this canister is on. -/
def subnetSelf : Read Principal := return principalOfSystem (← System.subnetSelf)

/-- Is this one of the canister's controllers? -/
def isController (p : Principal) : Read Bool := System.isController p.bytes

/-- Throws unless a controller of this canister sent the message. -/
def requireController : Read Unit := do
  unless ← isController (← caller) do fail "only a controller of this canister can do this"

/-- Throws if nobody signed the message. -/
def requireSigned : Read Unit := do
  if (← caller).isAnonymous then fail "an anonymous caller cannot do this"

/-! ## Cycles -/

/-- The cycles this canister has. -/
def cycleBalance : Read Nat := System.canisterCycleBalance
/-- The cycles this canister can spend without being frozen. -/
def liquidCycleBalance : Read Nat := System.canisterLiquidCycleBalance

/-- A 128-bit number as the System API takes it. A larger one becomes the largest. -/
private def halves (n : Nat) : UInt64 × UInt64 :=
  if n < 2 ^ 128 then ((n >>> 64).toUInt64, n.toUInt64) else (0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF)

/-- The cycles that came with the call and have not been accepted. What is left of them when the
call is answered goes back to the caller. -/
def cyclesAvailable : AtomicM .update Nat := System.msgCyclesAvailable

/-- Takes at most `max` of the cycles that came with the call, and says how many. -/
def acceptCycles (max : Nat) : AtomicM .update Nat :=
  let (high, low) := halves max
  System.msgCyclesAccept high low

/-- Accepts `amount` cycles, or throws if fewer came with the call. -/
def requireCycles (amount : Nat) : AtomicM .update Unit := do
  let available ← cyclesAvailable
  if available < amount then fail s!"this call costs {amount} cycles, and came with {available}"
  discard <| acceptCycles amount

/-- The cycles that came back with the response to a call. It is for the code right after an `await`:
before the first one it traps. -/
def cyclesRefunded : AtomicM .task Nat := System.msgCyclesRefunded

/-- Destroys at most `amount` of the canister's cycles, and says how many. -/
def burnCycles (amount : Nat) : Write Nat :=
  let (high, low) := halves amount
  System.cyclesBurn high low

/-! ## The canister -/

/-- A number that grows with every change of the canister's code, settings and status, and with
every message that may have changed its state. -/
def canisterVersion : Read Nat := return (← System.canisterVersion).toNat

inductive CanisterStatus where
  | running
  | stopping
  | stopped
  deriving DecidableEq, Repr, Inhabited

/-- Whether the canister is about to stop: a canister that is `stopping` still gets the responses
to its calls, and should not make more. -/
def canisterStatus : Read CanisterStatus := return match ← System.canisterStatus with
  | 1 => .running
  | 2 => .stopping
  | _ => .stopped

/-- The value of an environment variable, from the canister's settings. -/
def environmentVariable? (name : String) : Read (Option String) := do
  if name.utf8ByteSize > 128 then return none
  if ← System.envVarNameExists name then return some (← System.envVarValue name) else return none

/-- The names of the canister's environment variables. -/
def environmentVariables : Read (Array String) := do
  (Array.range (← System.envVarCount).toNat).mapM fun i => (System.envVarName i.toUInt32 : BaseIO String)

/-! ## The message -/

/-- Until when the caller waits for the answer, if it does not wait for as long as it takes. -/
def deadline? : Query (Option Time) := return match ← System.msgDeadline with
  | 0 => none
  | t => some t.toNat

/-- Do all nodes of the subnet run this? A query that a user calls runs on one. -/
def inReplicatedExecution : Read Bool := System.inReplicatedExecution

/-- What the caller attached to an ingress message for this canister, and who signed that.
Both are empty if there is none. Check the signer before believing the data. -/
def callerInfo : Query (Principal × ByteArray) :=
  return (principalOfSystem (← System.msgCallerInfoSigner), ← System.msgCallerInfoData)

/-! ## Certified data

The subnet signs 32 bytes for each canister, with which a query, whose answer comes from one
node, can prove that it is right.

In a `finally` that runs after a trap the system does not allow setting them. Then that waits for a moment: the system's timer
is set to a time that has passed, so that the system calls as soon as it can. Meanwhile `timer` has the time that the canister wants. -/

namespace CertifiedData

/-- What waits until the system allows setting the certified data. -/
initialize waiting : IO.Ref (Array (BaseIO Unit)) ← IO.mkRef #[]
/-- The time that the canister has set the system's timer to, or 0. If that timer is off, the time is over. -/
initialize timer : IO.Ref UInt64 ← IO.mkRef 0

/-- Sets the system's timer. Gives the time that it was set to before. -/
def arm : BaseIO UInt64 := do
  let time ← timer.get
  System.globalTimerSet (if (← waiting.get).isEmpty then time else 1)

/-- Has the system call for what waits. -/
def callSoon : BaseIO Unit := do if (← arm) == 0 then timer.set 0

/-- Does what waits. Was there anything? -/
def settle : BaseIO Bool := do
  let changes ← waiting.swap #[]
  for x in changes do x
  return !changes.isEmpty

/-- Does `x`, which sets the certified data, now or in a moment. -/
def change (x : BaseIO Unit) : BaseIO Unit := do
  if ← Task.isCleaningUp then
    waiting.modify (·.push x)
    callSoon
  else
    -- If something has waited the system still calls, and then its timer is set again.
    discard settle
    x

/-- Nothing is certified any more. -/
def clear : Write Unit := System.certifiedDataSet .empty

end CertifiedData

/-- Sets when the system calls the canister's `@[global_timer]`, in nanoseconds since 1970, or that it does not, with 0.
Gives the time that it was set to before. -/
def setGlobalTimer (time : UInt64) : Write UInt64 := do
  let before ← CertifiedData.timer.swap time
  return if (← CertifiedData.arm) == 0 then 0 else before

/-- Sets the bytes that the subnet certifies, 32 at most: the root hash of a hash tree. In a `finally` that runs after a trap this
happens a moment later, because the system does not allow it there. Until then the proofs of queries do not fit. -/
def setCertifiedData (data : ByteArray) : Write Unit := do
  if data.size > 32 then fail "certified data has at most 32 bytes"
  CertifiedData.change (System.certifiedDataSet data)

/-- The subnet's certificate of the certified data, which only a query called by a user has. -/
def dataCertificate? : Read (Option ByteArray) := do
  if ← System.dataCertificatePresent then return some (← System.dataCertificate) else return none

/-- The public key of the Internet Computer, with which certificates can be checked. -/
def rootKey : Write ByteArray := System.rootKey

/-! ## Costs and debugging -/

/-- The Wasm instructions that this message execution has taken. -/
def instructionCounter : Read Nat := return (← System.performanceCounter 0).toNat

/-- The Wasm instructions that this call of the method has taken, in all its message executions. -/
def callContextInstructionCounter : Read Nat := return (← System.performanceCounter 1).toNat

/-- Prints to the canister's log, which its controllers can read. -/
def print (message : String) : Read Unit := System.debugPrint message

/-- Ends the message execution at once, and undoes it. Unlike an error that is thrown, nobody
can catch this. -/
def trap (message : String) : Read α := do
  System.trap message
  throw (.failure message)

end IC

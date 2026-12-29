import IC
open IC

/-! A till, for tests that are wrong. -/

state count : Nat := 0

@[query] def get : Read Nat := count.get

@[update] def add (n : Nat) : Update Nat := do
  count.modify (· + n)
  count.get

/-- Traps if there is not enough. -/
@[update] def subtract (n : Nat) : Update Nat := do
  let old ← count.get
  if old < n then fail s!"there are only {old}"
  count.set (old - n)
  return old - n

/-- The answer is an error if there is not enough. -/
@[update] def withdraw (n : Nat) : Update (Except String Nat) := do
  let old ← count.get
  if old < n then return .error s!"there are only {old}"
  count.set (old - n)
  return .ok (old - n)

/-- Two results: what `withdraw` gives, and what is left. -/
@[update] def both (n : Nat) : Update (Args (Except String Nat × Nat)) := do
  let result ← withdraw n
  return args(result, ← count.get)

/-- Traps as Lean does, if there is no such digit. -/
@[update] def digit (i : Nat) : Update Nat := return #[1, 2, 3][i]!

/-- `Result` of Motoko. -/
inductive Outcome where
  | ok (_ : Nat)
  | err (_ : String)
  deriving CandidType

/-- The same as in a canister that was written in Motoko. -/
@[update] def take (n : Nat) : Update Outcome := do
  match ← withdraw n with
  | .ok left => return .ok left
  | .error e => return .err e

@[update (guard := requireController)] def reset : Update Unit := count.set 0

@[query] def whoami : Read Principal := caller

@[update] def prints (text : String) : Update Unit := print text

/-- Calls another canister `n` times, one call after the other. Then there is not enough. -/
@[update] def slowly (other : Principal) (n : Nat) : Update Nat := do
  for _ in [0:n] do discard <| await (call other "add" (1 : Nat) : Call Nat)
  subtract 1000

@[update] def fetch (url : String) : Update Nat := do
  let response ← await (Management.httpRequest { url, max_response_bytes := some 1000 })
  return response.status

/-- Sets a timer that traps. -/
@[update] def trapSoon : Update Unit := do discard <| setTimer (seconds 1) (trap "in a timer")

@[update] def fetchSoon (url : String) : Update Unit := do discard <| setTimer (seconds 1) (discard <| await (Management.httpRequest { url }))

export_canister

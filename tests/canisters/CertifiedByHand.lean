import IC
open IC

/-! Answers with a proof, made as in Rust: the canister sets the certified data itself, and has a hash tree of its own. -/

state names : CertifiedMap Principal String := {}
state scores : CertifiedMap String (CertifiedMap UInt32 Nat) := {}

/-- The hash tree, with what is shown of its two parts. -/
def tree (ofNames : CertifiedMap Principal String → HashTree := (·.hidden))
    (ofScores : CertifiedMap String (CertifiedMap UInt32 Nat) → HashTree := (·.hidden)) : Read HashTree := return .ofList [
  ("scores", ofScores (← scores.get)),
  ("names", ofNames (← names.get))]

@[canister_init, post_upgrade] def certify : Write Unit := do setCertifiedData (← tree).rootHash

@[update] def setName (name : String) : Update Unit := do
  names.modify (·.insert (← caller) name)
  certify
@[update] def setScore (game : String) (player : UInt32) (score : Nat) : Update Unit := do
  scores.modify (·.alter game fun players => some ((players.getD {}).insert player score))
  certify

@[query] def nameOf (user : Principal) : Query (Certified (Option String)) := do
  let some certificate ← dataCertificate? | fail "this is a query"
  let witness ← tree (ofNames := (·.witness user))
  return { value := (← names.get)[user]?, certificate, witness := witness.toCbor }
/-- Two witnesses in one. -/
@[query] def nameAndScore (user : Principal) (game : String) (player : UInt32) : Query (Certified Unit) := do
  let some certificate ← dataCertificate? | fail "this is a query"
  let witness := (← tree (ofNames := (·.witness user))).merge (← tree (ofScores := (·.witness game (·.witness player))))
  return { value := (), certificate, witness := witness.toCbor }

/-- What the canister's own timer was set to last, and before that. -/
transient state wanted : UInt64 := 0
transient state timerBefore : UInt64 := 0
def wake (time : UInt64) : Write Unit := do
  wanted.set time
  timerBefore.set (← setGlobalTimer time)

/-- Traps after an `await`. Then the system runs the last part, but does not allow it to certify. -/
@[update] def trapsLater (name : String) (changes : Nat) (wakeMeAt : Option UInt64) : Update Unit := do
  let user ← caller
  try
    discard <| await Management.rawRand
    trap "later"
  finally
    for _ in [0:changes] do
      names.modify (·.insert user name)
      certify
    if let some time := wakeMeAt then wake time
@[query] def getTimerBefore : Query UInt64 := timerBefore.get

/-! The canister's own timer. The library borrows the system's timer for a moment, which this one must not notice. -/

transient state rung : Nat := 0
transient state rungEarly : Nat := 0
transient state broken : Bool := false
@[global_timer] def ring : Async Unit := do
  if ← broken.get then trap "the bell is broken"
  if (← time) < (← wanted.get).toNat then rungEarly.modify (· + 1)
  rung.modify (· + 1)
@[update] def setBroken (is : Bool) : Update Unit := broken.set is
@[update] def wakeMe (time : UInt64) : Update UInt64 := do
  wake time
  timerBefore.get
@[query] def getRung : Query Nat := rung.get
@[query] def getRungEarly : Query Nat := rungEarly.get
/-- Certifies in each round, so what waits for the timer may be done before the system calls for it. -/
transient state beating : Bool := false
@[heartbeat] def beat : Async Unit := do if ← beating.get then certify
@[update] def setBeating (on : Bool) : Update Unit := beating.set on
/-- Takes half of a round. -/
@[update] def burn : Update Unit := do while (← instructionCounter) < 1_900_000_000 do discard <| time
/-- Waits for some rounds, `n` calls deep. The system lets a canister have 500 calls to itself open. -/
@[update] def deep (n : Nat) : Update Unit := do
  if n > 0 then await (call (← canisterSelf) "deep" (n - 1) : Call Unit)
  else for _ in [0:20] do discard <| await Management.rawRand

@[update] def getRootKey : Update ByteArray := rootKey

export_canister

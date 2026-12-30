import IC
open IC

/-! Loops in code that may wait. If their rounds do not wait, they could pile up on the stack, as the next
one is in what comes after the one before. The first methods give half of `n`, and never wait. -/

@[query] def same (n : Nat) : Query Nat := return n
def wait (n : Nat) : Async Nat := do await (call (← canisterSelf) "same" n)

/-- What a round does. It waits if `i = n`, which is never so. -/
def round (n i : Nat) : Async Nat := if i = n then wait n else return i % 2

/-! ## `for` and `while` -/

@[update] def range (n : Nat) : Update Nat := do
  let mut sum := 0
  for i in [0:n] do sum := sum + (← round n i)
  return sum

@[update] def ranges (n : Nat) : Update Nat := do
  let mut sum := 0
  for i in 0...(n / 2) do sum := sum + (← round n i)
  for h : i in (n / 2)...=(n - 1) do
    have : i ≤ n - 1 := h.2
    sum := sum + (← round n i)
  return sum

@[update] def steps (n : Nat) : Update Nat := do
  let mut sum := 0
  for h : i in [1:n:2] do
    have : i < n := h.upper
    sum := sum + (← round n i)
  return sum

@[update] def array (n : Nat) : Update Nat := do
  let numbers := Array.range n
  let mut sum := 0
  for h : i in numbers do
    have : i ∈ numbers := h
    sum := sum + (← round n i)
  return sum

@[update] def list (n : Nat) : Update Nat := do
  let numbers := List.range n
  let mut sum := 0
  for h : i in numbers do
    have : i ∈ numbers := h
    sum := sum + (← round n i)
  return sum

@[update] def «while» (n : Nat) : Update Nat := do
  let mut sum := 0
  let mut i := 0
  while i < n do
    i := i + 1
    if i % 2 = 0 then continue
    sum := sum + (← round n (i - 1 + 1))
  return sum

@[update] def «repeat» (n : Nat) : Update Nat := do
  let mut sum := 0
  let mut i := 0
  repeat
    if i = n then break
    sum := sum + (← round n i)
    i := i + 1
  return sum

@[update] def nested (n : Nat) : Update Nat := do
  let mut sum := 0
  for i in [0:n / 5] do
    for j in #[0, 1, 2, 3, 4, 5] do
      if j = 5 then break
      sum := sum + (← round n (5 * i + j))
  return sum

@[update] def returning (n : Nat) : Update Nat := do
  let mut sum := 0
  for i in [0:2 * n] do
    if i ≥ n then return sum
    sum := sum + (← round (2 * n) i)
  return 0

@[update] def catching (n : Nat) : Update Nat := do
  let mut sum := 0
  for i in [0:n] do
    try
      if (← round n i) = 1 then fail "odd"
    catch _ => sum := sum + 1
  return sum

/-! ## Loops over other things, for which there is no function of our own -/

@[update] def treeMap (n : Nat) : Update Nat := do
  let map : Std.TreeMap Nat Nat := (Array.range n).foldl (fun map i => map.insert i i) {}
  let mut sum := 0
  for (_, i) in map do sum := sum + (← round n i)
  return sum

@[update] def hashMap (n : Nat) : Update Nat := do
  let map : Std.HashMap Nat Nat := (Array.range n).foldl (fun map i => map.insert i i) {}
  let mut sum := 0
  for (_, i) in map do sum := sum + (← round n i)
  return sum

@[update] def slice (n : Nat) : Update Nat := do
  let mut sum := 0
  for i in (Array.range (n + 10))[0:n] do sum := sum + (← round (n + 10) i)
  return sum

@[update] def bytes (n : Nat) : Update Nat := do
  let mut sum := 0
  for i in ByteArray.mk ((Array.range n).map (·.toUInt8)) do sum := sum + (← round n i.toNat)
  return sum

/-! ## Functions -/

@[update] def arrayMapM (n : Nat) : Update Nat := return (← (Array.range n).mapM fun i => round n i).sum
@[update] def listMapM (n : Nat) : Update Nat := return (← (List.range n).mapM fun i => round n i).foldl (· + ·) 0
@[update] def foldlM (n : Nat) : Update Nat := (Array.range n).foldlM (fun sum i => return sum + (← round n i)) 0
@[update] def forM (n : Nat) : Update Nat := do
  let sum ← IO.mkRef 0
  (List.range n).forM fun i => do
    let r ← round n i
    sum.modify (· + r)
  sum.get

/-! ## Those who wait for the same future -/

def waiters [Calls c] (n : Nat) : AsyncM c Nat := do
  let sum ← IO.mkRef 0
  let future ← start (do await (call (← canisterSelf) "same" (1 : Nat)) : AsyncM c Nat)
  for i in [0:n] do
    discard <| start (do let one ← await future; sum.modify (· + one * (i % 2)) : AsyncM c Unit)
  discard <| await future
  sum.get

@[update] def waiting (n : Nat) : Update Nat := waiters n

/-- The function in an instance is not made for `Update`: it is the code for all contexts, and gets this one as an argument. -/
class Waiting (c : Context) where
  sum : Nat → AsyncM c Nat
instance [Calls c] : Waiting c := ⟨waiters⟩
@[noinline, nospecialize] def waitingAnywhere {c : Context} [Waiting c] (n : Nat) : AsyncM c Nat := Waiting.sum n
@[update] def waitingInInstance (n : Nat) : Update Nat := waitingAnywhere n

/-! ## Monad transformers -/

@[update] def exceptT (n : Nat) : Update Nat := do
  let result ← ExceptT.run (ε := String) do
    let mut sum := 0
    for i in [0:2 * n] do
      if i ≥ n then throw s!"{sum}"
      sum := sum + (← round (2 * n) i)
    return 0
  match result with
  | .ok n => return n
  | .error e => return e.toNat!

@[update] def optionT (n : Nat) : Update Nat := do
  let sum ← IO.mkRef 0
  let work : OptionT Update Unit := do
    for i in [0:2 * n] do
      if i ≥ n then failure
      let r ← round (2 * n) i
      sum.modify (· + r)
  if let some () ← work.run then return 0
  sum.get

@[update] def stateT (n : Nat) : Update Nat := do
  let work : ReaderT Nat (StateT Nat Update) Unit := do
    let mut i := 0
    while i < n do
      let r ← round (← read) i
      modify (· + r)
      i := i + 1
  return (← (work.run n).run 0).2

@[update] def transformedMapM (n : Nat) : Update Nat := do
  let work : StateT Nat Update (Array Nat) := (Array.range n).mapM fun i => do
    let r ← round n i
    modify (· + r)
    return r
  let (rounds, sum) ← work.run 0
  if rounds.sum = sum then return sum else return 0

/-! ## Our loops take the elements that Lean's do -/

/-- Waits in every third round, if it `waits` at all. -/
def visit (waits : Bool) (i : Nat) : Async Nat := if waits && i % 3 = 0 then wait i else return i

/-- The same code for `Update`, where the loop is ours, and for `Id`, where it is Lean's. -/
macro "elements% " visit:term:max r:term:max stop:term:max : term => `(do
  let mut seen := #[]
  for i in $r do
    if i % 4 = 1 then continue
    if i = $stop then break
    seen := seen.push (← ($visit i))
  return seen)

/-- What is different goes into `found`. The loops over the cases are `forM`, and not one of those that are tested: that could lose what is found. -/
def differs [ToString ρ] [ForIn Update ρ Nat] [ForIn Id ρ Nat] (found : IO.Ref (Array String)) (waits : Bool) (kind : String) (r : ρ) :
    Update Unit := [3, 100].forM fun stop => do
  let ours ← elements% (visit waits) r stop
  let leans := Id.run (elements% pure r stop)
  if ours != leans then found.modify (·.push s!"{kind} {r}: {ours} instead of {leans}")

instance : ToString Std.Legacy.Range := ⟨fun r => s!"[{r.start}:{r.stop}:{r.step}]"⟩
instance : ToString (Std.Rco Nat) := ⟨fun r => s!"{r.lower}...{r.upper}"⟩
instance : ToString (Std.Rcc Nat) := ⟨fun r => s!"{r.lower}...={r.upper}"⟩

/-- The same code for transformers of `Update` and of `Id`. It ends by an error, or by `break` if the limit
is even, or when all is done. -/
macro "transformed% " visit:term:max limit:term:max : term => `(do
  let mut seen := #[]
  for i in [0:20] do
    if i % 7 = 3 then continue
    modify (· + i)
    if (← get) > $limit then throw s!"{seen}"
    if i = 15 && $limit % 2 = 0 then break
    seen := seen.push (← ($visit i))
  modify (· + 1000)
  return seen)

/-- What is different, which has to be nothing. -/
@[update] def differences (waits : Bool) : Update (Array String) := do
  let found ← IO.mkRef #[]
  (List.range 3).forM fun start => do
    (List.range 7).forM fun stop => do
      ([[start:stop], [start:stop:2], [start:stop:3]] : List Std.Legacy.Range).forM (differs found waits "range")
      differs found waits "range" (start...stop)
      differs found waits "range" (start...=stop)
    let elements := (List.range 9).drop start
    differs found waits "list" elements
    differs found waits "array" elements.toArray
  [0, 1, 20, 119, 120, 1000, 1001].forM fun limit => do
    let ours ← ((transformed% (visit waits) limit : ExceptT String (StateT Nat Update) (Array Nat)).run.run 0)
    let leans := (transformed% pure limit : ExceptT String (StateT Nat Id) (Array Nat)).run.run 0
    if ours.1.toOption != leans.1.toOption || ours.2 != leans.2 then found.modify (·.push s!"ExceptT and StateT, {limit}")
    let ours ← ((transformed% (visit waits) limit : ReaderT Nat (StateT Nat (ExceptT String Update)) (Array Nat)).run 0 |>.run 0 |>.run)
    let leans := (transformed% pure limit : ReaderT Nat (StateT Nat (ExceptT String Id)) (Array Nat)).run 0 |>.run 0 |>.run
    if ours.toOption != leans.toOption then found.modify (·.push s!"ReaderT, StateT and ExceptT, {limit}")
    let ours ← (((transformed% (visit waits) limit : ExceptT String (StateT Nat (OptionT Update)) (Array Nat)).run.run 0).run)
    let leans := ((transformed% pure limit : ExceptT String (StateT Nat (OptionT Id)) (Array Nat)).run.run 0).run
    if ours.map (·.2) != leans.map (·.2) then found.modify (·.push s!"ExceptT, StateT and OptionT, {limit}")
  found.get

/-! ## Giving back the stack changes nothing else

`mapM` gives back the stack a few times in so many rounds. -/

transient state events : Array String := #[]
transient state count : Nat := 0
@[query] def getEvents : Read (Array String) := events.get
@[query] def getCount : Read Nat := count.get

def long : Async Unit := discard <| (Array.range 2000).mapM fun i => do count.modify (· + 1); round 2000 i

/-- `start` runs its code until it waits. -/
@[update] def starts : Update (Array String) := do
  let future ← start do long; events.modify (·.push "the future")
  events.modify (·.push "the method")
  await future
  events.get

/-- Two wait for the same future. -/
@[update] def share : Update (Array String) := do
  let future ← start (wait 1)
  let goOn (name : String) : Update Unit := do discard <| await future; long; events.modify (·.push name)
  let first ← start (goOn "first")
  let second ← start (goOn "second")
  await first
  await second
  events.get

@[update] def catches : Update (Array String) := do
  try
    try long; fail "an error" finally events.modify (·.push "finally")
  catch e => events.modify (·.push s!"caught: {e}")
  events.get

/-- It is one message execution, so a trap undoes all of it. -/
@[update] def undone : Update Unit := do
  long
  trap s!"after {← count.get} rounds"

/-- The last parts run one after the other after a trap. -/
@[update] def cleans : Update Unit := do
  try
    try
      discard <| wait 1
      trap "after waiting"
    finally long; events.modify (·.push "inner")
  finally long; events.modify (·.push "outer")

export_canister

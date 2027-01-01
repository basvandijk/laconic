/-
Pages that read variables in all ways, and methods that change them in all ways. After each change, no page may have an old proof.
-/
import IC
import Shared.Pages
open IC IC.Http

/-! ## Variables -/

/-- Keys with a proof that equal ones are the same, and without `Hashable`. -/
structure Point where
  x : Nat
  deriving CandidType
instance : Ord Point := ⟨fun a b => compare a.x b.x⟩
instance : Std.LawfulEqOrd Point where
  compare_self {a} := Std.ReflCmp.compare_self (cmp := (compare : Nat → Nat → Ordering)) (a := a.x)
  eq_of_compare {a b} h := by cases a; cases b; exact congrArg Point.mk (Std.LawfulEqCmp.eq_of_compare (cmp := (compare : Nat → Nat → Ordering)) h)

/-- Two of these can be the same key of a map although they differ, and so do their hashes. -/
structure Loose where
  x : Nat
  note : Nat
  deriving CandidType, Hashable
instance : Ord Loose := ⟨fun a b => compare a.x b.x⟩
/-- The same for a map that needs the hashes. -/
structure Rough where
  x : Nat
  note : Nat
  deriving CandidType
instance : BEq Rough := ⟨fun a b => a.x == b.x⟩
instance : Hashable Rough := ⟨fun a => hash a.x⟩

state number : Nat := 0
state tree : Std.TreeMap Nat Nat := {}
state table : Std.HashMap Nat Nat := {}
state points : Std.TreeMap Point Nat := {}
state loose : Std.TreeMap Loose Nat := {}
state rough : Std.HashMap Rough Nat := {}
state list : Array Nat := #[]
certified state names : CertifiedMap String Nat := {}
stable state stored : StableMap Nat Nat
stable state pairs : StableSet (Nat × Nat)
stable state log : StableArray Nat
/-- How many keys there are. -/
state keys : Nat := 6

/-! ## Ways to read and to change them -/

/-- A way to read and to change one entry of a map. Its key is made of two numbers, and the second one only makes it look different. -/
structure Way where
  get? : Nat → Nat → View (Option Nat)
  insert : Nat → Nat → Nat → Write Unit
  erase : Nat → Nat → Write Unit
  deriving Inhabited

def byEntries [State.Entries μ κ Nat] (m : State μ) (key : Nat → Nat → κ) : Way :=
  ⟨fun k x => m.get? (key k x), fun k x v => m.insert (key k x) v, fun k x => m.erase (key k x)⟩
/-! Helpers that know more or less about the keys. What one of them changes another one has read. -/
def byOrder [Ord κ] (m : State (Std.TreeMap κ Nat)) (key : Nat → Nat → κ) : Way := byEntries m key
def byLawfulOrder [Ord κ] [Std.LawfulEqOrd κ] (m : State (Std.TreeMap κ Nat)) (key : Nat → Nat → κ) : Way := byEntries m key
def byOrderAndHash [Ord κ] [Std.LawfulEqOrd κ] [Hashable κ] (m : State (Std.TreeMap κ Nat)) (key : Nat → Nat → κ) : Way := byEntries m key
def byHash [BEq κ] [Hashable κ] (m : State (Std.HashMap κ Nat)) (key : Nat → Nat → κ) : Way := byEntries m key
def byLawfulHash [BEq κ] [LawfulBEq κ] [Hashable κ] (m : State (Std.HashMap κ Nat)) (key : Nat → Nat → κ) : Way := byEntries m key
def byLabel [ToLabel κ] (m : CertifiedState (CertifiedMap κ Nat)) (key : Nat → Nat → κ) : Way :=
  ⟨fun k x => m.get? (key k x), fun k x v => m.insert (key k x) v, fun k x => m.erase (key k x)⟩

def ways : Array Way := #[
  byEntries tree fun k _ => k, byOrder tree fun k _ => k, byLawfulOrder tree fun k _ => k, byOrderAndHash tree fun k _ => k,
  byEntries table fun k _ => k, byHash table fun k _ => k, byLawfulHash table fun k _ => k,
  byEntries points fun k _ => ⟨k⟩, byOrder points fun k _ => ⟨k⟩,
  byEntries loose fun k x => ⟨k, x⟩, byOrder loose fun k x => ⟨k, x⟩, byEntries rough fun k x => ⟨k, x⟩, byHash rough fun k x => ⟨k, x⟩,
  ⟨fun k _ => names.get? (toString k), fun k _ v => names.insert (toString k) v, fun k _ => names.erase (toString k)⟩, byLabel names fun k _ => toString k,
  ⟨fun k _ => stored.get? k, fun k _ v => stored.insert k v, fun k _ => stored.erase k⟩,
  ⟨fun k _ => return if ← stored.contains k then some 1 else none, fun k _ v => stored.modify k (· + v), fun k _ => stored.alter k fun _ => none⟩,
  ⟨fun k x => return if ← pairs.contains (k, x) then some 1 else none, fun k x _ => pairs.insert (k, x), fun k x => pairs.erase (k, x)⟩,
  ⟨fun k _ => log.get? k, fun k _ v => do if k < (← log.size) then log.set k v, fun k _ => do if k < (← log.size) then log.modify k (· + 1)⟩]

def loop : View Nat := do
  let mut sum := 0
  for (k, v) in stored do sum := sum + k * v
  return sum
def loopUnder (k : Nat) : View Nat := do
  let mut sum := 0
  for (_, x) in pairs.under k do sum := sum + x + 1
  return sum
/-- After an error, other code reads variables too. -/
def orElse : View Nat := do
  try
    let n ← number.get
    if n % 3 != 0 then fail "this is none"
    return n
  catch _ => stored.size
/-- Ways to read more than one entry. -/
def wholes : Array (Nat → Nat → View Nat) := #[
  fun _ _ => number.get,
  fun k _ => return (← tree.get).getD k 0,
  fun _ _ => return (← tree.get).size,
  fun _ _ => return (← table.get).fold (fun n k v => n + k * v) 0,
  fun k _ => return (← points.get).getD ⟨k⟩ 0,
  fun k x => return (← loose.get).getD ⟨k, x⟩ 0,
  fun k x => return (← rough.get).getD ⟨k, x⟩ 0,
  fun _ _ => return (← list.get).foldl (· + ·) 0,
  fun k _ => return (← names.get)[toString k]?.getD 0,
  fun _ _ => return (← names.get).size,
  fun _ _ => stored.size,
  fun _ _ => loop,
  fun k _ => stored[k...k + 3].count,
  fun _ _ => return (← stored.maxEntry?).elim 0 (·.2),
  fun k _ => loopUnder k,
  fun _ _ => pairs.size,
  fun _ _ => return (← log.toArray).foldl (· + ·) 0,
  fun _ _ => return (← log.back?).getD 0,
  fun _ _ => orElse]

/-- Ways to change more than one entry, or a whole variable. -/
def changes : Array (Nat → Nat → Write Unit) := #[
  fun _ v => number.set v,
  fun _ _ => number.modify (· + 1),
  fun k v => tree.modify (·.insert k v),
  fun k _ => discard <| tree.modifyGet fun m => (m.size, m.erase k),
  fun k v => discard (tree.run fun m => if v % 2 == 0 then .ok ((), m.insert k v) else .error "no" : Write (Except String Unit)),
  fun _ _ => tree.set {},
  fun k v => table.modify (·.insert k v),
  fun k _ => table.modify (·.erase k),
  fun k v => points.modify (·.insert ⟨k⟩ v),
  fun k v => loose.modify (·.insert ⟨k, v % 3⟩ v),
  fun k v => rough.modify (·.insert ⟨k, v % 3⟩ v),
  fun _ v => list.modify fun l => if l.size > 5 then #[] else l.push v,
  fun k v => names.modify (·.insert (toString k) v),
  fun k _ => discard <| names.modifyGet fun m => (m.size, m.erase (toString k)),
  fun k v => discard (names.run fun m => if v % 2 == 0 then .ok ((), m.erase (toString k)) else .error "no" : Write (Except String Unit)),
  fun k v => names.set (CertifiedMap.insert {} (toString k) v),
  fun _ _ => stored.clear,
  fun k _ => stored[k...k + 2].clear,
  fun k _ => (pairs.under k).clear,
  fun _ _ => pairs.clear,
  fun _ v => log.push v,
  fun _ v => log.push v,
  fun _ _ => log.pop,
  fun _ _ => log.clear]

/-! ## Pages -/

def next (seed : Nat) : Nat := (seed * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
def pick (seed n : Nat) : Nat := (seed / 2 ^ 32) % n

/-- The number chooses what the page reads. What it finds can decide what it reads next, and whether there is anything here. Every other page mostly reads
single entries, so that some keep their proof when something changes. -/
@[get "/pages/{n}"] def page (n : Nat) (key : Option Nat) : View (Option Response) := do
  let mut seed := next (n + 12345)
  let mut found := #[]
  for i in [0:1 + n % 9] do
    seed := next seed
    let k := pick seed (← keys.get)
    let k := if i == 0 then key.getD k else k
    seed := next seed
    let kind := pick seed 1000
    let value? ← if n % 2 == 0 && kind < 900 then ways[kind % ways.size]!.get? k (kind % 3) else some <$> wholes[kind % wholes.size]! k (kind % 3)
    found := found.push value?
    if n % 3 == 0 then seed := next (seed + value?.getD 77)
    if n % 11 == 5 && value? == some 3 then return none
    if n % 11 == 5 && value? == some 4 then fail "an error in a page"
  return some (.text s!"{n}: {found}")

def readings : Nat := ways.size + wholes.size
/-- It reads something in one of the ways, and nothing else. -/
@[get "/one/{kind}/{k}"] def one (kind k : Nat) : View Response := do
  let value? ← if kind < ways.size then ways[kind]!.get? k 0 else some <$> wholes[kind - ways.size]! k 0
  return .text s!"{kind} {k}: {value?}"

@[get "/"] def home : View Response := return .text s!"{← number.get} {← tree.get? 0} {← names.get? "1"}"
@[get "/soon"] def soon (x : Option Nat) : View Response := return .text s!"{← stored.size} {(← table.get).size} {← tree.get? 2} {x}"
/-- Its code fails sometimes, and there is no way to catch that. -/
@[get "/fails"] def fails : View Response := do
  let n ← number.get
  if n % 5 == 3 then panic! "a trap in a page"
  return .text s!"{n}"
@[get "/fixed"] def fixed : Response := .text "fixed"
@[get "/below/*"] def below : View Response := return .text s!"{← number.get}"
@[get "/*"] def missing : View Response := return .text s!"nothing, {← list.get}" (status := 404)

/-! ## Methods -/

/-- A random change. -/
def change (seed : Nat) : Write String := do
  let s := next seed
  let k := pick s (← keys.get)
  let s := next s
  let v := pick s 20
  let s := next s
  let kind := pick s 1000
  let way := ways[kind % ways.size]!
  if kind < 400 then way.insert k (kind % 3) v; return s!"insert {kind % ways.size} {k} {v}"
  else if kind < 650 then way.erase k (kind % 3); return s!"erase {kind % ways.size} {k}"
  else changes[kind % changes.size]! k v; return s!"change {kind % changes.size} {k} {v}"

/-- Random visits, and then random changes. After each change, all pages that have a proof are made once more, to compare. -/
def walk (seed visits pages changes : Nat) : Update Unit := do
  let mut seed := next seed
  for _ in [0:visits] do
    seed := next seed
    let n := pick seed pages
    -- A page can fail.
    try Shared.ask (if n % 10 == 7 then s!"/pages/{n}?key={seed % 7}" else s!"/pages/{n}") catch _ => pure ()
  for i in [0:changes] do
    seed := next seed
    let what ← change seed
    let found ← Shared.mistakes
    unless found.isEmpty do fail s!"after {i + 1} changes, the last one being {what}: {found}"

@[update] def visitAndChange (seed visits pages changes : Nat) : Update Unit := walk seed visits pages changes
/-- The same on both sides of an `await`, and in a `finally`, which also runs after a trap. -/
@[update] def across (seed visits pages changes : Nat) (trap : Bool) : Update Unit := do
  try
    walk seed visits pages changes
    discard <| await Management.rawRand
    walk (seed + 1) visits pages changes
    if trap then panic! "a trap"
  finally
    for i in [0:3] do discard (change (seed + 2 + i))
    let found ← Shared.mistakes
    unless found.isEmpty do print s!"after the clean-up: {found}"

/-- The same in all variables, whatever there was before. -/
def fill : Write Unit := do
  let entries {κ : Type} (key : Nat → κ) : List (κ × Nat) := [0, 1, 2].map fun k => (key k, k + 5)
  number.set 3
  list.set #[1, 2]
  tree.set (.ofList (entries id))
  table.set (.ofList (entries id))
  points.set (.ofList (entries Point.mk))
  loose.set (.ofList (entries (Loose.mk · 0)))
  rough.set (.ofList (entries (Rough.mk · 0)))
  names.set (.ofList (entries toString))
  stored.clear
  pairs.clear
  log.clear
  for k in [0:3] do
    stored.insert k (k + 5)
    pairs.insert (k, 0)
    log.push (k + 5)

/-- Each way to change something, in order. -/
def oneByOne : Array (Write Unit) := ways.flatMap (fun way => #[way.insert 1 1 8, way.insert 1 0 8, way.erase 1 0]) ++ changes.map (· 1 8)
@[query] def howMany : Query Nat := return oneByOne.size
/-- Some of them, each while there are pages that read something in each of the ways. The result says how many of these have lost their proof. -/
@[update] def changeOneByOne (first last : Nat) : Update (Array Nat) := do
  let mut counts := #[]
  for i in [first:min last oneByOne.size] do
    fill
    for kind in [0:readings] do for k in [0:3] do Shared.ask s!"/one/{kind}/{k}"
    let before := (← Http.Internal.kept.get).size
    unless before ≥ 3 * readings do fail s!"only {before} pages have a proof"
    oneByOne[i]!
    let found ← Shared.mistakes
    unless found.isEmpty do fail s!"after change {i}: {found}"
    counts := counts.push (before - (← Http.Internal.kept.get).size)
  return counts

@[update] def setKeys (n : Nat) : Update Unit := keys.set n
/-- A certified variable beside the pages. -/
@[query] def nameOf (k : Nat) : Query (Certified (Option Nat)) := certified (names.at (toString k))
export_canister

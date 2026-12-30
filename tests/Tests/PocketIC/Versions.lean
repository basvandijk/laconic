/-
Versions of a canister in any order: what becomes of a `state` and of a `stable state` if the next version has one of them, both or neither under the
same name. The environment can say how much: `SEEDS="5 24" STEPS=1000 lake test -- --limit 1000 "random versions"`.
-/
import IC.Test
import Tests.Random
import Tests.Upgrading
open IC IC.Test
open Tests (Gen below once pick setting seedsFor)

import_canister Versions from StableVersions

/-- What a version can have under each of the names `a`, `b` and `c`: a `state`, which is in the heap, a `stable state`, or what an earlier version had.
In `StableVersions` a digit stands for it: its place here. -/
inductive Role where
  | nothing
  | heap
  /-- `former state a : T` -/
  | formerHeap
  | stable
  /-- With the clause `from state`. -/
  | stableFromHeap
  | both
  /-- A `former stable state`, whose entries the hook removes. -/
  | cleared
  /-- The same, but they are still there after the hook. -/
  | left
  /-- `former stable state a` -/
  | dropped
  | stableAndFormerHeap
  /-- `former state a` -/
  | droppedHeap
  | stableAndDroppedHeap
  deriving BEq, Repr, Inhabited

namespace Role

def all : Array Role :=
  #[nothing, heap, formerHeap, stable, stableFromHeap, both, cleared, left, dropped, stableAndFormerHeap, droppedHeap, stableAndDroppedHeap]

/-- Does it say what becomes of a `state` of the old version? -/
def knowsHeap (role : Role) : Bool := role matches heap | formerHeap | stableFromHeap | both | stableAndFormerHeap | droppedHeap | stableAndDroppedHeap
/-- Does it drop the `state`, so that nobody needs its entries? -/
def dropsHeap (role : Role) : Bool := role matches droppedHeap | stableAndDroppedHeap
/-- Does it say what becomes of a `stable state` of the old version? -/
def knowsStable (role : Role) : Bool := !(role matches nothing | heap | formerHeap | droppedHeap)
/-- Does it declare a `stable state` of its own? -/
def hasStable (role : Role) : Bool := role matches stable | stableFromHeap | both | stableAndFormerHeap | stableAndDroppedHeap

end Role

/-- What a version does under the names `a`, `b` and `c`. -/
abbrev Version := List Role

/-- The argument that installs a version. If it `traps`, that is in its hook. -/
def Version.number (version : Version) (traps := false) : Nat :=
  (if traps then 0x2000 else 0x1000) + (version.mapIdx fun i role => role.ctorIdx * 16 ^ i).sum

def names := ["a", "b", "c"]

/-- Upgrades a canister to a version, and `skips` the hook of the old one or not. -/
def to (version : Version) (c : Versions) (skips traps := false) : TestM Unit := do
  if skips then c.hideNow
  try discard <| upgradeTo Versions c (arguments := some (version.number traps)) (options := if skips then skipping else none)
  catch e =>
    if skips then c.revealNow
    throw e

/-- Adds these entries to the variable with this number, or to the structure. -/
def addAll (c : Versions) (name : Nat) (inHeap : Bool) (entries : Array (Nat × Nat)) : TestM Unit := do
  for (k, v) in entries do c.add name inHeap k v

/-! ## Entries that move -/

test "entries with the same key do not take the place of each other when they move" do
  let c ← deploy Versions (Version.number [.heap, .heap, .heap])
  let entries := #[(1, 5), (2, 6), (1, 7)]
  for name in [0, 1, 2] do addAll c name true entries
  expectReject "the entries of the `state` `a` cannot move into the `stable state`: of 3 entries only 2 would be left, since some have the same key. \
    The clause `from state (old : T) => …` can say what to do with them. …`former \"a\" state old : T`" do to [.stableFromHeap, .heap, .heap] c
  expectReject "the `state` `b` cannot move …: of 3 entries only 2 would be left" do to [.heap, .stableFromHeap, .heap] c
  check (← c.contents) == #[(entries, #[]), (entries, #[]), (entries, #[])]
  -- In an array each has a place of its own.
  to [.heap, .heap, .stableFromHeap] c
  check (← c.contents) == #[(entries, #[]), (entries, #[]), (#[], #[(0, 5), (1, 6), (2, 7)])]

test "entries that move do not take the place of those that the structure has already" do
  let c ← deploy Versions (Version.number [.both, .both, .both])
  for name in [0, 1, 2] do
    addAll c name true #[(1, 5), (2, 6)]
    addAll c name false #[(2, 7), (3, 8)]
  for version in [[.stableFromHeap, .both, .both], [.both, .stableFromHeap, .both]] do
    expectReject "cannot move into the `stable state`: of 2 entries, and 2 that it has already, only 3 would be left" do to version c
  -- With a `former state` instead of the clause, the program says what becomes of them.
  to [.stableAndFormerHeap, .both, .stableFromHeap] c
  check (← c.contents) == #[(#[], #[(2, 7), (3, 8)]), (#[(1, 5), (2, 6)], #[(2, 0), (3, 0)]), (#[], #[(0, 7), (1, 8), (2, 5), (3, 6)])]
  let d ← deploy Versions (Version.number [.both, .nothing, .nothing])
  addAll d 0 true #[(1, 5)]
  addAll d 0 false #[(2, 7)]
  to [.stableFromHeap, .nothing, .nothing] d
  check (← d.contents)[0]! == (#[], #[(1, 5), (2, 7)])

test "a key that is too large to move" do
  let c ← deploy Versions (Version.number [.heap, .nothing, .nothing])
  addAll c 0 true #[(2 ^ 72000, 1)]
  expectReject "the entries of the `state` `a` cannot move into the `stable state`: a key of 9037 bytes is too large: 8192 are possible" do
    to [.stableFromHeap, .nothing, .nothing] c

/-! ## What an upgrade should do -/

/-- What there is under a name: the entries of the `state`, and those of the `stable state`. -/
structure Place where
  heap : Option (Array (Nat × Nat)) := none
  stable : Option (Std.TreeMap Nat Nat) := none
  deriving Inhabited

/-- Puts an entry into the structure with this number: a map, a set, or an array, whose keys are positions. -/
def put (number : Nat) (entries : Std.TreeMap Nat Nat) (entry : Nat × Nat) : Std.TreeMap Nat Nat :=
  entries.insert (if number == 2 then entries.size else entry.1) (if number == 1 then 0 else entry.2)

/-- What goes wrong: the hook of the old version is skipped, or it traps, or that of the new one does. -/
structure Mishaps where
  skips := false
  trapsBefore := false
  traps := false
  deriving Repr

/-- What an upgrade makes of a canister, or why it is refused. The reasons are in the order in which the versions find them. -/
def upgraded (old : List Place) (version : Version) (mishaps : Mishaps := {}) : Except String (List Place) := do
  let places := names.zip (old.zip version)
  if mishaps.trapsBefore && !mishaps.skips then throw "the hook of the old version"
  if mishaps.skips then
    -- Without its hook the old version has not saved the variables. So there has to be nobody who needs them.
    let lost := places.filter fun (_, place, role) => place.heap.isSome && !role.dropsHeap
    unless lost.isEmpty do throw s!"For this it has to declare {", ".intercalate (lost.map fun (name, _) => s!"`former state {name}`")}"
  else for (name, place, role) in places do
    if place.heap.isSome && !role.knowsHeap then throw <| match role with
      | .nothing => s!"the old version has a variable `{name}`, and the new one does not"
      | .stable => s!"`{name}` was a `state`, and is a `stable state` now"
      | _ => s!"`{name}` was a `state`, and not a `stable state`"
  for (name, place, role) in places do
    if place.stable.isSome && !role.knowsStable then
      throw <| if version.any (·.knowsStable) then s!"the old version has a `stable state` `{name}`, and the new one does not"
        else "the old version has a `stable state`, and the new one has none"
  let next ← places.zipIdx.mapM fun ((name, place, role), i) => do
    let before := place.stable.getD {}
    let mut after := before
    if let (some entries, .stableFromHeap) := (place.heap, role) then
      after := entries.foldl (put i) before
      if after.size < before.size + entries.size then
        let more := if before.isEmpty then "" else s!", and {before.size} that it has already,"
        throw s!"the entries of the `state` `{name}` cannot move into the `stable state`: of {entries.size} entries{more} only {after.size} would be left"
    return ({ heap := if role matches .heap | .both then some (place.heap.getD #[]) else none, stable := if role.hasStable then some after else none } : Place)
  if mishaps.traps then throw "the hook of the new version"
  for (name, place, role) in places do
    if role == .left && place.stable.any (!·.isEmpty) then throw s!"the `former stable state` `{name}` still has entries"
  return next

/-- What an upgrade writes to the log, if it is possible: which data are gone after it. -/
def dropped (old : List Place) (version : Version) (skips : Bool) : List String :=
  let places := names.zip (old.zip version)
  let variables := places.filter fun (_, place, role) => place.heap.isSome && role.dropsHeap
  let why := if skips then "the old version did not save its state, and this one drops all of it" else "this version drops a `state` of the old one"
  (if variables.isEmpty then [] else [s!"{why}: {", ".intercalate (variables.map (·.1))}"]) ++ places.filterMap fun (name, place, role) =>
    match place.stable, role with
    | some entries, .dropped =>
      if entries.isEmpty then none else some s!"this version drops the `stable state` `{name}` of the old one. Its size was {entries.size}"
    | _, _ => none

/-! ## Random versions -/

/-- Can this follow what there is under the name? -/
def Place.allows (place : Place) (role : Role) : Bool := (place.heap.isNone || role.knowsHeap) && (place.stable.isNone || role.knowsStable)

/-- A version that can mostly follow the old one. It has only two roles if possible. So there are also versions that have nothing but variables, or
structures of earlier versions. -/
def nextVersion (there : List Place) : Gen Version := do
  let two := #[← pick Role.all, ← pick Role.all]
  there.mapM fun place => do
    if ← once 8 then return ← pick Role.all
    let wanted := two.filter place.allows
    pick (if wanted.isEmpty then Role.all.filter place.allows else wanted)

/-- A canister as it should be. -/
structure World where
  version : Version
  there : List Place
  /-- Has any version had a variable since the installation? -/
  hadVariables : Bool := false

/-- Is everything in the canister as it should be? -/
def World.isIn (world : World) (c : Versions) : TestM Unit := do
  check (← c.contents) == (world.there.map fun place => (place.heap.getD #[], (place.stable.getD {}).toArray)).toArray
  let variables := (names.zip world.there).filterMap fun (name, place) => place.heap.map fun _ => name
  let hasStable := world.there.any (·.stable.isSome)
  let marks := if world.hadVariables then some (if variables.isEmpty then 1 else 2, variables.toArray) else none
  check (← c.marks) == args(hasStable, marks)
  if hasStable then check (← c.pages) == #[]

/-- The world after a version has begun with these contents. -/
def World.next (world : World) (version : Version) (there : List Place) : World :=
  { version, there, hadVariables := world.hadVariables || there.any (·.heap.isSome) }

/-- Installs a version, and then does so many random steps: other versions, changes, installations and snapshots. The `story` says what has happened. -/
def play (seed steps : Nat) (story : IO.Ref (Array String)) : TestM Unit := do
  let tell (line : String) : BaseIO Unit := story.modify (·.push line)
  let generator ← IO.mkRef (mkStdGen seed)
  let random (n : Nat) : BaseIO Nat := (below n).from generator
  let empty : List Place := [{}, {}, {}]
  let install : IO World := do
    let version ← (nextVersion empty).from generator
    tell s!"installation: {repr version}"
    let there ← IO.ofExcept (upgraded empty version)
    return World.next { version, there } version there
  let mut world ← install
  let c ← deploy Versions world.version.number
  world.isIn c
  let mut snapshot? := none
  let mut refused := 0
  for i in [0:steps] do
    if (← random 5) == 0 then
      c.clearStructures
      world := { world with there := world.there.map fun place => { place with stable := place.stable.map fun _ => {} } }
    for _ in [0:← random 4] do
      let name ← random 3
      let entry := (← random 8, ← random 1000)
      let place := world.there[name]!
      let inHeap := place.heap.isSome && (place.stable.isNone || (← random 2) == 0)
      if inHeap || place.stable.isSome then
        addAll c name inHeap #[entry]
        let place := if inHeap then { place with heap := place.heap.map (·.push entry) } else { place with stable := place.stable.map (put name · entry) }
        world := { world with there := world.there.set name place }
    tell s!"step {i}: {repr world.version}, {repr (← c.contents)}"
    world.isIn c
    match ← random 20 with
    | 0 =>
      world ← install
      reinstall c world.version.number
    | 1 =>
      let snapshot ← as developer <| Management.takeCanisterSnapshot { canister_id := c, replace_snapshot := snapshot?.map (·.1) }
      snapshot? := some (snapshot.id, world)
    | 2 =>
      if let some (id, before) := snapshot? then
        as developer do Management.loadCanisterSnapshot { canister_id := c, snapshot_id := id }
        world := before
        tell s!"back to the snapshot: {repr world.version}"
    | _ =>
      let mishaps : Mishaps := { skips := (← random 4) == 0, traps := (← random 8) == 0, trapsBefore := (← random 8) == 0 }
      -- Often the same version again. And without the hook, often one that needs nothing of what is lost.
      let mut version ← if (← random 3) == 0 then pure world.version else (nextVersion world.there).from generator
      if mishaps.skips && (← random 2) == 0 then
        version ← (version.zip world.there).mapM fun (role, place) =>
          if place.heap.isSome then (pick #[.droppedHeap, .stableAndDroppedHeap]).from generator else pure role
      tell s!"to {repr version}, with {repr mishaps}"
      if mishaps.trapsBefore then c.trapInHook true
      let before ← logs c
      let mut lines := before
      match upgraded world.there version mishaps with
      | .error why =>
        expectReject why do to version c mishaps.skips mishaps.traps
        c.trapInHook false
        refused := refused + 1
        -- An upgrade that fails says why in the log, but not what it would have dropped.
        let last := (← logs c).back?.getD ""
        check last.startsWith "[TRAP]"
        check mentions last why
        lines := lines.push last
      | .ok there =>
        to version c mishaps.skips mishaps.traps
        lines := lines ++ dropped world.there version mishaps.skips
        world := world.next version there
      -- The first lines are gone when there are too many.
      let after ← logs c
      check after == lines.extract (lines.size - after.size) lines.size
    world.isIn c
  IO.println s!"seed {seed}: {refused} of {steps} steps were refused"

/-- Plays with the seeds of the test with this number. -/
def playAll (number : Nat) : TestM Unit := do
  for seed in ← seedsFor number 4 (usual := 8) do step s!"seed {seed}" do
    let story ← IO.mkRef #[s!"seed {seed}:"]
    -- If something is wrong, the test shows what has happened before.
    try
      play seed (← setting "STEPS" 100) story
      story.set #[]
    finally for line in ← story.get do IO.println line

test "random versions, 1" do playAll 1
test "random versions, 2" do playAll 2
test "random versions, 3" do playAll 3
test "random versions, 4" do playAll 4

import IC
import Shared.Store
open IC IC.Stable

/-! Many versions of a canister in one program: the argument of an installation or an upgrade says which. They have other types for the same
structure in stable memory. What `export_canister` does with the variables and the structures of a canister is done by hand here. -/

structure User where
  name : String
  email : Option String
  deriving CandidType, Repr

/-- With a field that has a default value, and one that can be missing. -/
structure Older where
  name : String
  email : Option String
  age : Nat := 18
  friend : Option Nat
  deriving CandidType, Repr

/-- Something else. -/
structure Card where
  title : String
  deriving CandidType, Repr

/-- A field is missing. -/
structure Nameless where
  email : Option String
  deriving CandidType, Repr

/-- The email address is not needed any more. -/
structure Reduced where
  name : String
  email : Reserved := .mk
  deriving CandidType, Repr

/-- A condition is new. -/
structure Named where
  name : String
  email : Option String
  named : name ≠ ""
  deriving CandidType

/-- A number with a condition whose text is the same for all limits: so an upgrade cannot notice that it means something else now. -/
structure Below (limit : Nat) where
  n : Nat
instance : CandidType (Below limit) :=
  .via (condition := "a small number") (·.n) fun n => if n < limit then .ok ⟨n⟩ else .error s!"{n} is not small"

/-- A type that contains itself, and how a later version has it. An old value then has an option around each of its levels. -/
inductive Chain where
  | stop
  | link (n : Nat) (next : Chain)
  deriving CandidType
def Chain.links : Chain → Nat
  | stop => 0
  | link _ next => next.links + 1
inductive Loose where
  | stop
  | link (n : Int) (next : Option Loose)
  deriving CandidType
def Loose.links : Loose → Nat
  | link _ (some next) => next.links + 1
  | _ => 0

/-- A type for each of many versions, which differ in the default value of a field. -/
structure Numbered (version : Nat) where
  name : String
  email : Option String
  age : Nat := version
  deriving CandidType

/-- There is so much to say about this type that the directory needs other pages for each change. -/
structure Wide where
  name : String
  text : String := "".pushn 'x' 40000
  deriving CandidType

/-- The keys of a set say who likes what. -/
structure UserId where
  id : Nat
  deriving StableKey, Repr
structure PostId where
  id : Nat
  deriving StableKey, Repr

initialize users : StableMap Nat User ← Stable.Container.new
initialize older : StableMap Nat Older ← Stable.Container.new
initialize cards : StableMap Nat Card ← Stable.Container.new
initialize nameless : StableMap Nat Nameless ← Stable.Container.new
initialize named : StableMap Nat Named ← Stable.Container.new
initialize reduced : StableMap Nat Reduced ← Stable.Container.new
initialize wide : StableMap Nat Wide ← Stable.Container.new
initialize likes : StableSet (UserId × PostId) ← Stable.Container.new
initialize likedBy : StableSet (PostId × UserId) ← Stable.Container.new
initialize likeNumbers : StableSet (Nat × Nat) ← Stable.Container.new
initialize pairs : StableMap (Nat × Nat) User ← Stable.Container.new
initialize set : StableSet Nat ← Stable.Container.new
initialize names : StableMap String Nat ← Stable.Container.new
/-- Every text is also an array of bytes, but not the other way round. -/
initialize bytes : StableMap ByteArray Nat ← Stable.Container.new
initialize members : StableSet Nat ← Stable.Container.new
initialize log : StableArray Nat ← Stable.Container.new
initialize logAsMap : StableMap UInt64 Nat ← Stable.Container.new
initialize small : StableMap Nat (Below 100) ← Stable.Container.new
initialize smaller : StableMap Nat (Below 10) ← Stable.Container.new
initialize chains : StableMap Nat Chain ← Stable.Container.new
initialize loose : StableMap Nat Loose ← Stable.Container.new

/-- What `stable state name : T` declares. -/
def declared [Stable.Container T α] (name : String) (x : T) (former : List (IC.Candid.Former α) := []) : Structure where
  name
  attach old := some <$> Stable.Container.attach x name former old

/-- What `former stable state name : T` declares. -/
def formerly [Stable.Container T α] (name : String) (x : T) : Structure where
  name
  isFormer := true
  attach
    | none => return none
    | old => some <$> Stable.Container.attach x name [] old
  finish := finishFormer name (Stable.Container.isEmpty x) (Stable.Container.forget x)

/-- What 130 versions do, one after the other. Three of them write an entry, and the number of the last one takes two bytes. -/
def many : Init Unit := do
  for i in [0:130] do
    let users : StableMap Nat (Numbered i) ← Stable.Container.new
    start [declared "users" users]
    if i % 64 == 0 then users.insert i { name := toString i, email := none }

/-- The structures of each version, what its hook does, and its entries as text. -/
def versions : Array (List Structure × Init Unit × Read (Array String)) :=
  let shown {α} [CandidType α] [Repr α] (m : StableMap Nat α) : Read (Array String) := return (← m.toArray).map fun e => toString (repr e)
  let copy : Init Unit := do for (n, user) in users do names.insert user.name n
  let listed : Read (Array String) := return (← members.toArray).map toString ++ (← log.toArray).map toString
  #[([declared "users" users], pure (), shown users),
    ([declared "users" older], pure (), shown older),
    ([declared "users" cards [{ Old := User, convert := fun user => { title := s!"{user.name}, {user.email}" } }]], pure (), shown cards),
    ([declared "users" cards], pure (), shown cards),
    ([declared "users" nameless], pure (), shown nameless),
    ([declared "users" named], pure (), pure #[]),
    ([declared "users" pairs], pure (), pure #[]),
    ([declared "users" set], pure (), return (← set.toArray).map toString),
    ([declared "names" names], pure (), return (← names.toArray).map toString),
    ([drop "users"], pure (), pure #[]),
    ([formerly "users" users, declared "names" names], (do copy; users.clear), return (← names.toArray).map toString),
    ([formerly "users" users, declared "names" names], copy, return (← names.toArray).map toString),
    ([], pure (), pure #[]),
    ([declared "names" bytes], pure (), return (← bytes.toArray).map toString),
    ([formerly "users" users], users.clear, pure #[]),
    ([declared "users" users, declared "names" names], pure (), shown users),
    ([declared "members" members, declared "log" log], (do members.insert 3; log.push 5), listed),
    ([formerly "members" members, formerly "log" log], log.clear, listed),
    ([formerly "members" members, formerly "log" log], members.clear, listed),
    ([formerly "members" members, formerly "log" log], (do members.clear; log.clear), return #[toString (← members.size), toString (← log.size)]),
    ([declared "members" members, declared "log" logAsMap], pure (), pure #[]),
    ([declared "numbers" small], (do small.insert 1 ⟨5⟩; small.insert 2 ⟨50⟩), return (← small.toArray).map (toString ·.2.n)),
    ([declared "numbers" smaller], pure (), return #[toString ((← smaller.get? 1).map (·.n)), toString ((← smaller.get? 2).map (·.n))]),
    ([declared "chains" chains], pure (), return (← chains.toArray).map fun (k, chain) => toString (k, chain.links)),
    ([declared "chains" loose], pure (), return (← loose.toArray).map fun (k, chain) => toString (k, chain.links)),
    ([declared "users" reduced], pure (), shown reduced),
    ([declared "likes" likes], likes.insert (⟨1⟩, ⟨2⟩), return (← likes.toArray).map (toString <| repr ·)),
    ([declared "likes" likedBy], pure (), return (← likedBy.toArray).map (toString <| repr ·)),
    ([declared "likes" likeNumbers], pure (), return (← likeNumbers.toArray).map toString),
    ([declared "names" names, drop "users"], pure (), return (← names.toArray).map toString),
    ([], many, pure #[]),
    ([declared "users" wide], pure (), return (← wide.toArray).map (·.2.name))]

/-! ## Versions that a test puts together

Three names, `a`, `b` and `c`, each of which can be that of a variable, of a structure, or of both. The digits of a version from 0x1000 on say
what it has. -/

/-- What there can be under a name: a variable, one of an earlier version, and a structure. -/
structure Place (T : Type) where
  heap : State (Array (Nat × Nat))
  old : FormerState (Array (Nat × Nat))
  stable : T
  deriving Nonempty
def Place.new [Stable.Container T α] : BaseIO (Place T) :=
  return { heap := ← State.new #[], old := ← FormerState.new, stable := ← Stable.Container.new }

initialize a : Place (StableMap Nat Nat) ← Place.new
initialize b : Place (StableSet Nat) ← Place.new
initialize c : Place (StableArray Nat) ← Place.new

structure Version where
  variables : List Persistent := []
  structures : List Structure := []
  hook : Init Unit := pure ()

instance : Append Version := ⟨fun v w => ⟨v.variables ++ w.variables, v.structures ++ w.structures, do v.hook; w.hook⟩⟩

/-- What a version has under a name. The numbers are the places in the type `Role` of `tests/Tests/PocketIC/Versions.lean`. `clear` removes all entries of
the structure. -/
def Place.version [Stable.Container T α] [Stable.MovesInto γ T] (p : Place T) (name : String) (convert : Array (Nat × Nat) → γ) (clear : Write Unit) :
    Nat → Version
  | 1 => { variables := [p.heap.persistent name] }
  | 2 => { variables := [p.old.persistent name] }
  | 3 => { variables := [wasInHeap (declared name p.stable)], structures := [declared name p.stable] }
  -- The clause `from state`.
  | 4 => { variables := [p.old.persistent name], structures := [{ declared name p.stable with move := p.old.moveInto convert p.stable }] }
  | 5 => { variables := [p.heap.persistent name], structures := [declared name p.stable] }
  | 6 => { variables := [wasInHeap (formerly name p.stable)], structures := [formerly name p.stable], hook := clear }
  | 7 => { variables := [wasInHeap (formerly name p.stable)], structures := [formerly name p.stable] }
  | 8 => { variables := [wasInHeap (drop name)], structures := [drop name] }
  -- `former state` instead of the clause.
  | 9 => { variables := [p.old.persistent name], structures := [declared name p.stable] }
  -- And without a type.
  | 10 => { variables := [FormerState.dropped name] }
  | 11 => { variables := [FormerState.dropped name], structures := [declared name p.stable] }
  | _ => {}

/-- A variable of the versions with a number below 0x1000. -/
initialize ballast : State String ← State.new ""

def version (n : Nat) : Version :=
  if n < 0x1000 then let (structures, hook, _) := versions[n]!; { variables := [ballast.persistent "ballast"], structures, hook } else
    let digit (i : Nat) := n / 16 ^ i % 16
    a.version "a" id a.stable.clear (digit 0) ++ b.version "b" (·.map (·.1)) b.stable.clear (digit 1)
      ++ c.version "c" (·.map (·.2)) c.stable.clear (digit 2) ++ { hook := if digit 3 == 2 then trap "the hook of the new version" else pure () }

transient state current : Nat := 0
transient state mustTrap : Bool := false
@[update] def trapInHook (yes : Bool) : Update Unit := mustTrap.set yes

/-! `export_canister` sees neither variables nor structures in this program. So what it adds to the hooks would refuse to start if there are
some in stable memory. It would see this from two numbers: that of the structures in the directory, and that of the variables, with the mark in front
of it. They are hidden from it, in bytes of page 0 that nobody else uses, and it finds that there is nothing. -/

def zeros (n : Nat) : ByteArray := ⟨.replicate n 0⟩
/-- Where a number is, what is there instead of it, and where it is hidden. -/
def numbers : List (Region × Nat × ByteArray × UInt64) :=
  [(storeRegion, pageSize + 8, zeros 8, 16), (stateRegion, 7, ⟨#[1]⟩ ++ zeros 8, 24)]
def hideNumbers : Write Unit := do
  for (r, place, nothing, hidden) in numbers do if (← r.size) > place then
    System.stableWrite hidden (← r.read place nothing.size) 0 nothing.size.toUInt64
    r.write place nothing
def revealNumbers : Write Unit := do
  if (← System.stableSize) == 0 then return
  for (r, place, nothing, hidden) in numbers do
    let number ← System.stableRead hidden nothing.size.toUInt64
    if number != zeros nothing.size then
      r.write place number
      System.stableWrite hidden (zeros nothing.size) 0 nothing.size.toUInt64

/-- What a test does before an upgrade that skips the next hook. -/
@[update] def hideNow : Update Unit := hideNumbers
@[pre_upgrade] def hide : PreUpgrade Unit := do
  if ← mustTrap.get then trap "the hook of the old version"
  SavedState.save (version (← current.get)).variables
  hideNumbers
/-- And what it does if that upgrade was refused. -/
@[update] def revealNow : Update Unit := revealNumbers

@[canister_init] def first (n : Nat) : Init Unit := do
  current.set n
  let { variables, structures, hook } := version n
  unless variables.isEmpty do SavedState.note variables
  unless structures.isEmpty do start structures
  hook
/-- How many instructions the last upgrade has taken. -/
transient state upgradeTook : Nat := 0
@[query] def took : Query Nat := upgradeTook.get
@[post_upgrade] def again (n : Nat) : Init Unit := do
  revealNumbers
  current.set n
  let { variables, structures, hook } := version n
  SavedState.restore variables
  if structures.isEmpty then startWithout else start structures
  hook
  unless structures.isEmpty do finish structures
  upgradeTook.set (← instructionCounter)

@[query] def all : Query (Array String) := do versions[← current.get]!.2.2

/-- The variables and the structures of the names `a`, `b` and `c`. An element of a set comes with 0, and one of an array with its position. -/
@[query] def contents : Query (Array (Array (Nat × Nat) × Array (Nat × Nat))) := return #[(← a.heap.get, ← a.stable.toArray),
  (← b.heap.get, (← b.stable.toArray).map (·, 0)), (← c.heap.get, (← c.stable.toArray).mapIdx fun i v => (i, v))]
/-- Adds an entry to the variable with one of these names, or to the structure. -/
@[update] def add (name : Nat) (inHeap : Bool) (k v : Nat) : Update Unit := do
  match name, inHeap with
  | 0, true => a.heap.modify (·.push (k, v))
  | 1, true => b.heap.modify (·.push (k, v))
  | _, true => c.heap.modify (·.push (k, v))
  | 0, false => a.stable.insert k v
  | 1, false => b.stable.insert k
  | _, false => c.stable.push v
@[update] def clearStructures : Update Unit := do a.stable.clear; b.stable.clear; c.stable.clear
/-- What the next version finds out before it reads anything: is there a `stable state`? And what does the region of the `state` begin with, and
which names are there? -/
@[query] def marks : Query (Args (Bool × Option (Nat × Array String))) := do
  if (← stateRegion.size) == 0 then return args(← hasStructures, none)
  let start ← stateRegion.read 0 16
  let mut names := #[]
  let mut offset := 16
  for _ in [0:start[8]!.toNat] do
    let sizes ← stateRegion.read offset 16
    names := names.push (String.fromUTF8! (← stateRegion.read (offset + 16) sizes[0]!.toNat))
    offset := offset + 16 + sizes[0]!.toNat + sizes[8]!.toNat
  return args(← hasStructures, some (start[7]!.toNat, names))

/-- Writes an entry, in the type of the version. For those that are not mentioned here it is a card. -/
@[update] def put (n : Nat) (name : String) (email : Option String) : Update Unit := do
  match ← current.get with
  | 0 => users.insert n { name, email }
  | 1 => older.insert n { name, email, friend := some (n + 1) }
  | 8 => names.insert name n
  | 25 => reduced.insert n { name }
  | 31 => wide.insert n { name, text := "" }
  | _ => cards.insert n { title := name }
@[update] def erase (n : Nat) : Update Unit := do users.erase n; older.erase n; cards.erase n
@[update] def putInVain (n : Nat) : Update Unit := do put n "x" none; trap "in vain"
/-- The answer is the error, if there is one. -/
@[update] def tryToPut (n : Nat) (name : String) : Update String := do
  try put n name none; return "" catch e => return toString e
/-- Writes an entry with a name of `size` bytes for each of the keys below `count`, in the type of the version. -/
@[update] def putMany (count size : Nat) : Update Unit := do
  let name := "".pushn 'x' size
  for n in [0:count] do put n name none
/-- Writes a value with so many levels in one another, in the type of the version. The answer is the error, if there is one. -/
@[update] def putChain (n links : Nat) : Update String := do
  try
    if (← current.get) == 23 then chains.insert n (links.fold (fun i _ next => .link i next) .stop)
    else loose.insert n (links.fold (fun i _ next => .link i (some next)) .stop)
    return ""
  catch e => return toString e

/-- What is wrong with the pages of the store, or nothing. -/
@[query] def pages : Query (Array String) := Shared.storeErrors

/-- The number of entries of the directory, and for each generation of `users` whether it is known to have no values. -/
@[query] def directory : Query (Args (Nat × Array Bool)) := do
  let some bytes ← treeGet? StableTree.directory "users".toUTF8 | return args(← treeSize StableTree.directory, #[])
  let .ok entry := decodeCandid Entry bytes | fail "the directory cannot be read"
  return args(← treeSize StableTree.directory, entry.generations.map (·.empty))

/-- Another region gets all of stable memory that it can have, and trees that nobody knows get all pages that are left for structures. The answer
is how many parts of 128 pages that region has. -/
@[update] def fill : Update Nat := do
  let mut parts := 32768
  while parts > 0 do
    unless ← (region 7).grow (128 * parts) do parts := parts / 2
  while (← treeCreate).isSome do pure ()
  return (← (region 7).size) / (128 * pageSize)
/-- Changes the variable, and then tries to give a region so many pages more. -/
@[update] def tryToGrow (pages : Nat) : Update String := do
  try
    ballast.modify (·.push 'x')
    return if ← (region 6).grow pages then "larger" else "as before"
  catch e => return toString e

/-- The variable gets so many bytes. -/
@[update] def load (size : Nat) : Update Unit := ballast.set ("".pushn 'x' size)
@[query] def loaded : Query Nat := do
  let text ← ballast.get
  return if text == "".pushn 'x' text.utf8ByteSize then text.utf8ByteSize else 0

/-- Something else is in a region of the library: in that of the `state`, or in that of the structures. -/
@[update] def overwrite (ofState : Bool) (text : String) : Update Unit := do
  (if ofState then stateRegion else storeRegion).write 0 text.toUTF8
/-- Damages what the next version has to read at its start: the version of the layout, a name, an entry, or the type of its values. -/
@[update] def damage (what : Nat) : Update Unit := do
  let write (name value : ByteArray) : Update Unit := discard <| treeInsert StableTree.directory name value
  match what with
  | 0 => storeRegion.write 4 ⟨#[2]⟩
  | 1 => write ⟨#[255]⟩ .empty
  | 2 => write "users".toUTF8 (encodeCandid "something else")
  | _ =>
    let some bytes ← treeGet? StableTree.directory "users".toUTF8 | fail "there are no users"
    let .ok entry := decodeCandid Entry bytes | fail "the directory cannot be read"
    let unreadable (g : IC.Candid.Generation) : IC.Candid.Generation := { g with schema.header := "?".toUTF8 }
    write "users".toUTF8 (encodeCandid { entry with generations := entry.generations.map unreadable })

export_canister

import IC.Stable
import IC.View
import IC.Candid.Class

/-!
The canister's state: variables that keep their values between messages.

    /-- The balance of every account that has one. -/
    state balances : Std.TreeMap Principal Nat := {}

    @[query] def balanceOf (account : Principal) : Query Nat :=
      return (← balances.get).getD account 0

    @[update] def credit (account : Principal) (amount : Nat) : Update Unit := do
      requireController
      balances.modify (·.alter account fun old => some (old.getD 0 + amount))

A variable is read in every context, and written where changes last: writing one in a query
is a type error. Between two `await`s nobody else changes it.

**Upgrades.** An upgrade replaces the canister's memory. The old version saves its variables
in stable memory, each as a Candid message, and the new version reads them. So the type
of a variable may change as a Candid type may: a record may get a new `Option` field, or a
number may become an `Int`. A variable that the old version did not have gets its initial
value. If the new version cannot read a variable, the upgrade fails, and the old version stays.
That includes a value that does not fit in an `Option`, which would be `none` in a message, and
keys of a map or a set that are equal now. The upgrade also fails if the old version has a
variable that the new one does not have. There are two more kinds of variables for this.

* `transient state x : T := …` is not saved. It gets its initial value at every upgrade.
* `former state x : T` was a variable of an earlier version. The new version can read it with
  `x.get?`, in a `@[post_upgrade]` hook, and does not save it again. Without a type, as in
  `former state x`, its value is dropped. `former "name" state x` is for one with another name.

Saving and reading take instructions, of which an upgrade has 300 billion, and room in the heap.
If the old version cannot save its variables, an upgrade can skip its `pre_upgrade` hook, but only
to a version that drops them all.
Data that is too large for that belongs in a `stable state` (`IC.StableMap`), which an upgrade
leaves where it is.
-/

namespace IC

/-! ## Variables -/

/-- A variable of the canister's state, which the command `state` declares. -/
structure State (α : Type) where
  private mk ::
  private ref : IO.Ref α
  /-- The pages that have to be made again if this changes. -/
  private readers : View.Watch.Readers

namespace State

instance [Nonempty α] : Nonempty (State α) := ⟨⟨Classical.choice inferInstance, Classical.choice inferInstance⟩⟩

/-- Use the command `state` instead: only what it declares is saved in an upgrade. -/
def new (initial : α) : BaseIO (State α) := return ⟨← IO.mkRef initial, ← View.Watch.Readers.new⟩

/-- The value. -/
@[inline] def get (x : State α) : View α := x.readers.read x.ref.get

/-- Replaces the value. -/
@[inline] def set (x : State α) (a : α) : Write Unit := do x.ref.set a; x.readers.changed

/-- Applies `f` to the value. An array or a hash map that nobody else refers to is changed in
place. -/
@[inline] def modify (x : State α) (f : α → α) : Write Unit := do x.ref.modify f; x.readers.changed

/-- Applies `f` to the value, which gives a result as well. -/
@[inline] def modifyGet (x : State α) (f : α → β × α) : Write β := do let b ← x.ref.modifyGet f; x.readers.changed; return b

/-- Runs a transition of the state that may fail, and keeps the new value only if it does not.
With this, the logic of a canister can be ordinary Lean functions, to test and to prove
theorems about:

    def transfer (source target : Principal) (amount : Nat) :
        StateT Balances (Except TransferError) Unit

As the old value may be needed again, changing an array or a hash map copies it. Trees, such as
`Std.TreeMap`, share what has not changed. -/
def run (x : State σ) (transition : StateT σ (Except ε) α) : Write (Except ε α) := do
  match transition (← x.ref.get) with
  | .ok (a, new) => x.set new; return .ok a
  | .error e => return .error e

/-- A map in a variable, whose entries can be read and changed one by one. -/
class Entries (μ : Type) (κ β : outParam Type) where
  get? : μ → κ → Option β
  insert : μ → κ → β → μ
  erase : μ → κ → μ
  /-- Keys that are equal in the map have the same hash. `none` if nobody knows here which keys are equal: then an entry counts as the whole map. So a
  type of keys may have an instance of `Hashable` in one file and not in another, but it must not have two different ones. -/
  hash? : Option (κ → UInt64)

instance [Ord κ] [Std.LawfulEqOrd κ] [Hashable κ] : Entries (Std.TreeMap κ β) κ β := ⟨(·.get? ·), (·.insert), (·.erase ·), some hash⟩
instance [BEq κ] [LawfulBEq κ] [Hashable κ] : Entries (Std.HashMap κ β) κ β := ⟨(·.get? ·), (·.insert), (·.erase ·), some hash⟩
/-- For other types nobody knows here which keys are equal, so a change of one entry counts as a change of all. -/
instance (priority := low) {cmp : κ → κ → Ordering} : Entries (Std.TreeMap κ β cmp) κ β := ⟨(·.get? ·), (·.insert), (·.erase ·), none⟩
instance (priority := low) [BEq κ] [Hashable κ] : Entries (Std.HashMap κ β) κ β := ⟨(·.get? ·), (·.insert), (·.erase ·), none⟩

section
variable [Entries μ κ β]

/-- What the map has at a key. A page that reads only this keeps its proof when another entry changes. -/
@[inline] def get? (x : State μ) (key : κ) : View (Option β) := x.readers.readEntry (Entries.hash? μ) key do return Entries.get? (← x.ref.get) key
@[inline] def insert (x : State μ) (key : κ) (value : β) : Write Unit := do x.ref.modify (Entries.insert · key value); x.readers.changedEntry (Entries.hash? μ) key
@[inline] def erase (x : State μ) (key : κ) : Write Unit := do x.ref.modify (Entries.erase · key); x.readers.changedEntry (Entries.hash? μ) key

end
end State

/-- A variable of an earlier version of the canister, which `former state` declares. -/
structure FormerState (α : Type) where
  private mk ::
  /-- The value, and the name under which it was saved. -/
  private ref : IO.Ref (Option (String × α))

namespace FormerState

instance : Nonempty (FormerState α) := ⟨⟨Classical.choice inferInstance⟩⟩

/-- Use the command `former state` instead. -/
def new : BaseIO (FormerState α) := return ⟨← IO.mkRef none⟩

/-- The value it had, if the version before the last upgrade had the variable. -/
def get? (x : FormerState α) : Read (Option α) := return (← x.ref.get).map (·.2)

/-- Forgets the value, which else stays in the heap until the next upgrade. -/
def clear (x : FormerState α) : Write Unit := x.ref.set none

/-- The value, with the name under which it was saved. From then on it is forgotten. -/
def take? (x : FormerState α) : Write (Option (String × α)) := x.ref.modifyGet (·, none)

end FormerState

/-! ## Upgrades -/

namespace Upgrade

private initialize remarks : IO.Ref (Array String) ← IO.mkRef #[]

/-- Something that an upgrade has to say in the log, for example what it drops. The system keeps what a message has printed also if the message fails, and
then none of this has happened. So it waits until nothing can fail any more. -/
def remark (line : String) : BaseIO Unit := remarks.modify (·.push line)

/-- Prints the remarks, at the end of an upgrade. -/
def printRemarks : Init Unit := do for line in ← remarks.swap #[] do System.debugPrint line

end Upgrade

/-- How an upgrade treats a variable. -/
structure Persistent where
  name : String
  /-- The value to save, unless it is not saved. -/
  save : Option (BaseIO ByteArray)
  /-- What `save` writes before the value. This depends only on the type, and can fail, or take too long. A version whose `pre_upgrade` hook were the first to
  find that out could never be replaced. So `SavedState.note` makes it when a version begins, and one for which this fails cannot be installed. An empty one
  counts as such a failure, if there is something to save. -/
  header : Unit → ByteArray
  load : ByteArray → Except String (BaseIO Unit)
  /-- Does the program say that the value of an earlier version is not needed any more? -/
  isDropped : Bool := false

/-- What a message with a value of this type has before it. The compiler makes a constant of it for each type, which is computed only once. -/
@[noinline, specialize] def Persistent.headerFor (α : Type) [CandidType α] (_ : Unit) : ByteArray := Candid.header [CandidType.type α]

/-- The value in a message, as with `encodeCandid`. -/
@[inline] def Persistent.message [CandidType α] (a : α) : ByteArray := CandidType.encode a (headerFor α ())

/-- The variable `x`, saved under `name`. It can be read whatever number of values it has. This is for upgrades only: web pages that show the variable do not
learn that `load` changes it. -/
def State.persistent [CandidType α] (x : State α) (name : String) : Persistent where
  name
  save := some do return Persistent.message (← x.ref.get)
  header := Persistent.headerFor α
  load bytes := match decodeCandid α bytes (fuel := 2 ^ 62) (strict := true) with
    | .ok a => .ok (x.ref.set a)
    | .error e => .error (toString e)

def FormerState.persistent [CandidType α] (x : FormerState α) (name : String) : Persistent where
  name
  save := none
  header _ := .empty
  load bytes := match decodeCandid α bytes (fuel := 2 ^ 62) (strict := true) with
    | .ok a => .ok (x.ref.set (some (name, a)))
    | .error e => .error (toString e)

/-- A variable of an earlier version whose value is not needed any more. -/
def FormerState.dropped (name : String) : Persistent where
  name
  save := none
  header _ := .empty
  load _ := .ok (pure ())
  isDropped := true

/-!
The saved state in its region of stable memory:

    "icstate" and a byte: 1 if a version has saved its variables at its end,
                          2 if they are those that the running one has to save
    the number of variables (8 bytes)
    for each variable: the size of its name (8 bytes) and of its value (8 bytes),
                       the name, the value (without bytes if it is not saved)
-/
namespace SavedState

private def magic : ByteArray := "icstate".toUTF8
private def uint64 (n : Nat) : ByteArray := Candid.pushUInt64 n.toUInt64 .empty
private def number (bytes : ByteArray) (i : Nat) : Nat := (8 : Nat).fold (fun j _ n => n + bytes[i + j]!.toNat * 256 ^ j) 0

private def write (mark : UInt8) (variables : List (String × BaseIO ByteArray)) : Write Unit := do
  let region := Stable.stateRegion
  region.write 0 (magic.push mark ++ uint64 variables.length)
  let mut offset := 16
  for (name, value) in variables do
    let value ← value
    let name := name.toUTF8
    let start := uint64 name.size ++ uint64 value.size ++ name
    region.write offset start
    region.write (offset + start.size) value
    offset := offset + start.size + value.size

/-- Saves the variables, at the end of the old version. If there are none, `note` has said so. -/
def save (variables : List Persistent) : PreUpgrade Unit := do
  let saved := variables.filterMap fun x => x.save.map (x.name, ·)
  unless saved.isEmpty do write 1 saved

/-- Writes which variables this version has to save, in an installation or an upgrade, before the canister's own hooks run. If its `pre_upgrade` hook
traps or is skipped, the next version has to notice that something is missing, and what it is. A version without variables has nothing to save, and its
hook can be skipped. What the hook needs of the types is made here too (`Persistent.header`). -/
def note (variables : List Persistent) : Init Unit := do
  let saved := variables.filter (·.save.isSome)
  for x in saved do if (x.header ()).isEmpty then fail s!"the type of the variable `{x.name}` cannot be written"
  if !saved.isEmpty then write 2 (saved.map fun x => (x.name, pure .empty))
  else if ← Stable.canHaveRegions then if (← Stable.stateRegion.size) != 0 then write 1 []

/-- Reads the variables, at the start of the new version. -/
private def read (variables : List Persistent) : Init Unit := do
  let region := Stable.stateRegion
  -- Where there can be no regions, variables could not be saved in the next upgrade. So this one fails
  -- already, but a canister without variables does not need any.
  if variables.all (·.save.isNone) then unless ← Stable.canHaveRegions do return
  Stable.claim region magic "the `state`"
  let notSaved := "the old version did not save its state, so its `pre_upgrade` hook must have been skipped"
  if (← region.size) == 0 then
    -- Before versions wrote the names of their variables there, a byte of page 0 said whether they had some.
    if (← System.stableSize) != 0 then if (← System.stableRead 8 1)[0]! == 1 then fail s!"{notSaved}. Upgrade without skipping it"
    return
  let start ← region.read 0 16
  let isSaved := start[7]! == 1
  unless isSaved || start[7]! == 2 do
    -- Such versions put a 0 there when they had read what the one before them had saved.
    fail <| if start[7]! == 0 then s!"{notSaved}. Upgrade without skipping it" else
      "the old version saved its state in a way that this version of Laconic cannot read"
  let mut offset := 16
  let mut lost := #[]
  let mut dropped := #[]
  for _ in [0:number start 8] do
    let sizes ← region.read offset 16
    let (nameSize, size) := (number sizes 0, number sizes 8)
    let some name := String.fromUTF8? (← region.read (offset + 16) nameSize) | fail "a saved name is not text"
    offset := offset + 16 + nameSize
    let x? := variables.find? (·.name == name)
    if !isSaved then
      if x?.any (·.isDropped) then dropped := dropped.push name else lost := lost.push name
    else
      let some x := x?
        | fail s!"the old version has a variable `{name}`, and the new one does not. If it has another name now, `former {name.quote} state old : T`, with \
            the type T that it had, gives a `@[post_upgrade]` function its value. If it is not needed any more, declare `former {name.quote} state old`"
      if x.isDropped then dropped := dropped.push name
      match x.load (← region.read offset size) with
      | .ok set => set
      | .error e => fail s!"the saved value of the variable `{name}` cannot be read: {e}"
    offset := offset + size
  if let some name := lost[0]? then
    let isIdentifier (name : String) : Bool := (name.splitOn ".").all fun part =>
      part != "_" && !part.isEmpty && !part.front.isDigit && !"'!?".contains part.front && part.all fun (c : Char) => c.isAlphanum || "_'!?".contains c
    let declarations := lost.toList.zipIdx.map fun (name, i) =>
      if isIdentifier name then s!"`former state {name}`" else s!"`former {name.quote} state old{i + 1}`"
    fail s!"{notSaved}. If that hook always traps, so that no version could be installed any more, one that drops all variables can: it has what is in \
      stable memory, and nothing else. For this it has to declare {", ".intercalate declarations}. (If something else has the name now, or if it is a \
      word of Lean, it is `former {name.quote} state old`. A clause `from state` for one of them has to go.)"
  unless dropped.isEmpty do
    Upgrade.remark s!"{if isSaved then "this version drops a `state` of the old one" else
      "the old version did not save its state, and this one drops all of it"}: {", ".intercalate dropped.toList}"

/-- What an upgrade does at the start of the new version. -/
def restore (variables : List Persistent) : Init Unit := do
  read variables
  note variables

end SavedState

end IC

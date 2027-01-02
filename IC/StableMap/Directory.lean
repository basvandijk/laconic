import IC.Candid.Stored
import IC.StableKey.Format
import IC.StableMap.Memory
import IC.State

/-!
The directory of the `stable state`: which structures there are in stable memory, and what their bytes mean.

It is a tree itself, with an entry for each structure under its name. When a version of the canister starts, it finds its structures
there, and compares the types of their keys and values with its own. If it could not read something that there is, or does not know a
structure, it does not start, and the version before stays.
-/

namespace IC.Stable

open StableTree (Range)

/-- Writes an entry, or fails, and then nothing has changed: a failure can be caught, and that undoes nothing. -/
def put (root : Nat) (key value : ByteArray) : Write Unit := do
  match ← treeInsert root key value with
  | .new | .replaced => return
  | .keyTooLarge => fail s!"a key of {key.size} bytes is too large: {StableTree.maxKeySize BaseIO} are possible"
  | .noMemory => fail "there is not enough stable memory"

/-- What kind of structure it is for its author. The bytes are the same. -/
inductive Kind where
  | map
  | set
  | array
  deriving DecidableEq, Inhabited, CandidType

def Kind.shown : Kind → String
  | .map => "a map"
  | .set => "a set"
  | .array => "an array"

/-- What the directory has about a structure. -/
structure Entry where
  /-- The first page of its tree. -/
  root : Nat
  kind : Kind
  /-- What the bytes of its keys mean. -/
  key : StableKey.Format
  /-- What the bytes of its values mean. -/
  generations : Array Candid.Generation
  deriving CandidType

/-- Reads an entry. It comes from this library, so it may have any number of values. -/
private def readEntry (bytes : ByteArray) : Except Candid.Unreadable Entry := decodeCandid Entry bytes (fuel := 2 ^ 62) (strict := true)

/-! ## Structures at the start of the program -/

/-- A structure that the program declares. -/
structure Structure where
  name : String
  /-- Is it one of an earlier version? -/
  isFormer : Bool := false
  /-- Takes what the directory has, if it has something. The answer is what it has from now on. -/
  attach : Option Entry → Init (Option Entry)
  /-- Puts the entries of a `state` into it, if there is a clause for that. This is after `attach`, since only a structure that the directory has can
  get entries. -/
  move : Init Unit := return
  /-- What there is to do after the hooks of an upgrade. -/
  finish : Init Unit := return

/-- Is there a value of each generation? This goes through all entries, and reads the beginning of each value. -/
private def inUse (root count : Nat) : Read (Array Bool) := do
  let range : Range := { root, valueLimit := some Candid.Stored.maxNumberSize }
  let mut cursor ← treeBegin range
  let mut used := Array.replicate count false
  repeat
    cursor ← treeNext range cursor
    unless cursor.isEntry do break
    if let some i := Candid.Stored.generationOf cursor.value then used := used.set! i true
  return used

/-- Finds a structure in stable memory, or makes it. The answer also has the first page of its tree, and how its values are read. -/
@[nospecialize] def attach [CandidType α] (name : String) (kind : Kind) (key : StableKey.Format) (former : List (Candid.Former α)) (old? : Option Entry) :
    Init (Entry × Candid.Stored α) := do
  let entry ← match old? with
    | some old =>
      unless old.kind == kind do
        fail s!"the `stable state` `{name}` was {old.kind.shown}, and is {kind.shown} now. Give the new one another name. \
          `former stable {name.quote} state old : T`, with the type T that the old one had, gives access to it, and without a type this drops it"
      if let .error why := old.key.accepts key then
        fail s!"the `stable state` `{name}` has keys of an earlier version: {why}. Keys are found by their bytes, so they stay as they are. Give \
          the new `stable state` another name, declare `former stable {name.quote} state old : T` with the type T that the old one had, and copy its \
          entries in a `@[post_upgrade]` function"
      pure old
    | none =>
      let some root ← treeCreate | fail "there is not enough stable memory"
      pure { root, kind, key, generations := #[] }
  let «open» (used : Option (Array Bool)) : Init (Option (Candid.Stored.Opened α)) := match Candid.Stored.open entry.generations former used with
    | .ok opened => return opened
    | .error why => fail s!"the `stable state` `{name}` has values of an earlier version that this one cannot read: {why}"
  let mut opened? ← «open» none
  if opened?.isNone then opened? ← «open» (some (← inUse entry.root entry.generations.size))
  let some opened := opened? | fail "unreachable: it is known which values there are"
  unless entry.generations.isEmpty do for type in opened.unused do
    Upgrade.remark s!"as far as is known, the values of the `stable state` `{name}` never had the type of one of its clauses `from (old : …)`: {type}"
  match opened.again with
  | .no => pure ()
  | .back => Upgrade.remark s!"the values of the `stable state` `{name}` have a type again that they had before, and nothing is left of what was written \
      since then. So they are as they were, and the versions in between are forgotten"
  | .new type => Upgrade.remark s!"the values of the `stable state` `{name}` have a type again that they had before: {type}. It has to mean the same as \
      it did then"
  return ({ entry with key, generations := opened.generations }, { opened.stored with name })

/-- Gives the pages of a structure back. -/
def drop (name : String) : Structure where
  name
  isFormer := true
  attach old? := do
    if let some old := old? then
      let size ← treeSize old.root
      unless size == 0 do Upgrade.remark s!"this version drops the `stable state` `{name}` of the old one. Its size was {size}"
      treeDrop old.root
    return none

private def directory : Nat := StableTree.directory

/-- All entries of the directory. -/
private def readDirectory : Init (List (String × Entry)) := do
  let range : Range := { root := directory }
  let mut cursor ← treeBegin range
  let mut entries := []
  repeat
    cursor ← treeNext range cursor
    unless cursor.isEntry do break
    let some name := String.fromUTF8? cursor.key | fail "the directory of the `stable state` cannot be read: a name is not text"
    match readEntry cursor.value with
    | .ok entry => entries := (name, entry) :: entries
    | .error e => fail s!"the directory of the `stable state` cannot be read, where it is about `{name}`: {e}"
  return entries.reverse

/-- Finds the structures of the program when a version of the canister starts. -/
def start (structures : List Structure) : Init Unit := do
  -- A new canister does not need a store to find nothing in it.
  if structures.all (·.isFormer) then unless ← hasStore do return
  claim storeRegion storeMagic "`stable state`"
  findStore
  if let .error why ← treeOpenStore then fail s!"the region of the `stable state` cannot be used: {why}"
  let entries ← readDirectory
  for (name, _) in entries do
    unless structures.any (·.name == name) do
      fail s!"the old version has a `stable state` `{name}`, and the new one does not. If only its name or its namespace is another one now, \
        declare it as `stable {name.quote} state newName : T`. If it has other keys, declare `former stable {name.quote} state old : T` with the \
        type T that it had, and copy it in a `@[post_upgrade]` function. If it is not needed any more, declare \
        `former stable {name.quote} state old`, which drops it"
  -- What is dropped makes room for what is new.
  for s in structures.filter (·.isFormer) ++ structures.filter (!·.isFormer) do
    let old? := entries.lookup s.name
    match ← s.attach old? with
    | none => if old?.isSome then discard <| treeErase directory s.name.toUTF8
    | some new =>
      let bytes := encodeCandid new
      unless old?.any (encodeCandid · == bytes) do put directory s.name.toUTF8 bytes
  for s in structures do s.move

/-- The end of a `former stable state`. It has to be empty: otherwise the next upgrade, maybe with the same program, would copy its entries
once more, over what has changed since. Then its pages are given back, and the version after this one need not mention it. -/
def finishFormer (name : String) (isEmpty : Read Bool) (forget : BaseIO Unit) : Init Unit := do
  unless ← isEmpty do
    fail s!"the `former stable state` `{name}` still has entries at the end of the upgrade. When they have been copied, call its `clear`: \
      otherwise the next upgrade copies them once more, over all that has changed until then. If it takes more than one message to copy them, keep \
      it as a `stable state` for as long"
  let some bytes ← treeGet? directory name.toUTF8 | return
  if let .ok entry := readEntry bytes then treeDrop entry.root
  discard <| treeErase directory name.toUTF8
  forget

/-- What there is to do at the end of an upgrade, after the hooks. -/
def finish (structures : List Structure) : Init Unit := do
  -- Without a store `start` has found nothing, and nothing has a place.
  if ← hasStore then for s in structures do s.finish

/-- Notes in the directory that from now on there are values of the last generation of a structure. -/
@[noinline] def noteFirst (name : String) : Write Unit := do
  let some bytes ← treeGet? directory name.toUTF8 | fail s!"the directory of the `stable state` has nothing about `{name}`"
  match readEntry bytes with
  | .ok entry =>
    let generations := entry.generations.modify (entry.generations.size - 1) ({ · with empty := false })
    put directory name.toUTF8 (encodeCandid { entry with generations })
  | .error e => fail s!"the directory of the `stable state` cannot be read, where it is about `{name}`: {e}"

/-- What an upgrade says if the old version has a `state` with the name of this structure in its heap. -/
def wasInHeap (s : Structure) : Persistent where
  name := s.name
  save := none
  header _ := .empty
  load _ := .error <| if s.isFormer then
      s!"`{s.name}` was a `state`, and not a `stable state`. With the type T that it had, `former {s.name.quote} state old : T` gives access to it, and \
        without a type this drops it"
    else
      s!"`{s.name}` was a `state`, and is a `stable state` now. The clause `from state (old : T)` after its declaration, where T is the type that it \
        had, moves the entries. If they are not needed any more, `former {s.name.quote} state old` drops them"

end IC.Stable

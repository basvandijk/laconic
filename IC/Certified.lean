import IC.State
import IC.CertifiedMap
import IC.Timer
import IC.Candid.Derive

/-!
Variables whose contents queries can prove:

    certified state names : CertifiedMap Principal String := {}

    @[update] def setName (name : String) : Update Unit := do
      names.modify (·.insert (← caller) name)

    @[query] def nameOf (user : Principal) : Query (Certified (Option String)) :=
      certified (names.at user)

One node answers a query, and it could lie. So the subnet signs 32 bytes for each canister, the certified data. Here these are
the root hash of a hash tree that has a label for each certified variable. Whatever changes such a variable sets them as
well, and so do installations and upgrades.
-/

namespace IC

/-- An answer that a client can check. -/
structure Certified (α : Type) where
  value : α
  /-- What the subnet has signed: the certified data of this canister at some time. -/
  certificate : ByteArray
  /-- The part of the canister's hash tree that shows the value, in CBOR. -/
  witness : ByteArray
  deriving CandidType

/-- The labels of the certified variables, and the hash of what is below each. The hash of this tree is certified. -/
initialize CertifiedState.roots : IO.Ref (CertifiedMap String HashTree) ← IO.mkRef ∅

/-! ## Reading with a proof -/

/-- Code that reads certified variables, and nothing else that can change. What it reads is in the witness of its result, except
with `revealOnly`. -/
def Witnessed (α : Type) : Type := IO.Ref HashTree → Query α

namespace Witnessed

/-- Adds what it reads to the witness. -/
@[inline] private def run (x : Witnessed α) (witness : IO.Ref HashTree) : Query α := x witness

/-- As for `ReaderT`, so that loops take no stack. -/
@[always_inline] instance : Monad Witnessed := inferInstanceAs (Monad (ReaderT (IO.Ref HashTree) Query))

instance : MonadExceptOf Error Witnessed where
  throw e := fun _ => throw e
  tryCatch x handler := fun w => tryCatch (x.run w) fun e => (handler e).run w

end Witnessed

/-- Something in the hash tree of the canister: a certified variable, or what a map in it has at a key. -/
structure CertifiedView (α : Type) [ToHashTree α] where
  private mk ::
  private value : BaseIO α
  /-- The tree of the canister with `part` in the place of this value's tree, and of the rest only the hashes. -/
  private within (part : HashTree) : BaseIO HashTree

namespace CertifiedView
variable [ToHashTree α]

/-- The value, and `part` of it in the witness. That has to be its hash tree, with hashes in the place of what is left out. -/
private def prove (x : CertifiedView α) (part : α → HashTree) : Witnessed α := fun w => do
  let a ← x.value
  let tree ← x.within (part a)
  w.modify (·.merge tree)
  return a

/-- The value, all of which the witness shows. -/
def reveal (x : CertifiedView α) : Witnessed α := x.prove toHashTree

/-- The value, of which the witness shows what you choose: `part` gives its hash tree, with hashes in the place of what is left out.
Take care that your answer depends on nothing else. -/
def revealOnly (x : CertifiedView α) (part : α → HashTree) : Witnessed α := fun w => do
  let a ← x.value
  -- This comes first, because the code can catch the error and go on with the same witness.
  if (part a).digest != ToHashTree.digest a then fail "a witness has another root hash than the value that it is for"
  x.prove part w

/-- A part of the value that stands for all of it in the hash tree: `ledger.view (·.balances)`, if there is
`instance : ToHashTree Ledger := .via (·.balances)`. -/
def view [ToHashTree β] (x : CertifiedView α) (part : α → β)
    (_same : ∀ a, toHashTree (part a) = toHashTree a := by intro; rfl) : CertifiedView β :=
  { value := part <$> x.value, within := x.within }

/-- What code gets for a value in a certified map. That is the value, but for a map in the map it is a view: the proof for one entry
must not show all the others. -/
class Entry (α : Type) [ToHashTree α] (β : outParam Type) where
  /-- What the witness shows of the value at first. -/
  shown : α → HashTree
  get : α → CertifiedView α → β

instance (priority := low) : Entry α α := ⟨toHashTree, fun a _ => a⟩

/-- A view, of which the witness shows nothing at first. For values with a map in them:
`instance : CertifiedView.Entry Ledger (CertifiedView Ledger) := .view`. -/
@[reducible] def Entry.view : Entry α (CertifiedView α) := ⟨fun a => .pruned (ToHashTree.digest a), fun _ view => view⟩

section
variable [ToLabel κ]

instance : Entry (CertifiedMap κ α) (CertifiedView (CertifiedMap κ α)) := .view

private def entry [Entry α β] (x : CertifiedView (CertifiedMap κ α)) (m : CertifiedMap κ α) (k : κ) (a : α) : β :=
  Entry.get a { value := pure a, within := fun part => x.within (m.witness k fun _ => part) }

/-- What the map has at `k`. If that is `none`, the witness proves it. -/
protected def «at» [Entry α β] (x : CertifiedView (CertifiedMap κ α)) (k : κ) : Witnessed (Option β) := do
  let m ← x.prove (·.witness k Entry.shown)
  return m[k]?.map (x.entry m k)

/-- The entries from `first` to `last`, in ascending order. The witness proves that there are no others. -/
def range [Entry α β] (x : CertifiedView (CertifiedMap κ α)) (first last : κ) : Witnessed (List (κ × β)) := do
  let m ← x.prove (·.witnessRange first last Entry.shown)
  return (m.range first last).map fun (k, a) => (k, x.entry m k a)

end
end CertifiedView

/-- The result of code that reads certified variables, with the proof, if there is a certificate: only a query that a user calls has
one, and a composite query only until its first `await`. -/
def certified? (x : Witnessed α) : Query (Option (Certified α)) := do
  let some certificate ← dataCertificate? | return none
  let witness ← IO.mkRef (← CertifiedState.roots.get).hidden
  let value ← x.run witness
  return some { value, certificate, witness := (← witness.get).toCbor }

/-- The result of code that reads certified variables, with the proof for clients. It proves what `x` reads: that the value
follows from this is up to `x`. Without a certificate it fails. -/
def certified (x : Witnessed α) : Query (Certified α) := do
  let some answer ← certified? x
    | fail "there is no certificate: only a query that a user calls, and as a query, has one, and only before its first `await`"
  return answer

-- Else a function that reads something else would pass as code for `certified`.
attribute [irreducible] Witnessed

/-! ## Setting the certified data

In a `finally` that runs after a trap the system does not allow that. Then a timer does it a moment later. -/

namespace CertifiedData

/-- What waits until the system allows setting the certified data. -/
private initialize waiting : IO.Ref (Array (BaseIO Unit)) ← IO.mkRef #[]
/-- The timer for that. -/
private initialize timer : IO.Ref (Option Timer) ← IO.mkRef none

/-- Does what waits. -/
private def settle : BaseIO Unit := do for x in ← waiting.swap #[] do x

/-- Has a timer do what waits. If there is one in the queue already, the system may have forgotten it: a snapshot that is loaded has the
queue, but the system's timer stays as it was. -/
private def callSoon : Write Unit := do
  if let some set ← timer.get then if ← TimerQueue.contains set then return ← TimerQueue.awaitTurn
  timer.set (some (← setTimer 0 settle))

/-- Does `x`, which sets the certified data, now or in a moment. -/
private def change (x : BaseIO Unit) : Write Unit := do
  if ← Task.isCleaningUp then
    waiting.modify (·.push x)
    callSoon
  else
    settle
    x

end CertifiedData

/-- Sets the bytes that the subnet certifies, 32 at most: the root hash of a hash tree. In a `finally` that runs after a trap this
happens a moment later, because the system does not allow it there. Until then the proofs of queries do not fit. -/
def setCertifiedData (data : ByteArray) : Write Unit := do
  if data.size > 32 then fail "certified data has at most 32 bytes"
  CertifiedData.change (System.certifiedDataSet data)

/-! ## Variables -/

/-- A variable of the canister's state that is certified. The command `certified state` declares it. -/
structure CertifiedState (α : Type) [ToHashTree α] extends CertifiedView α where
  private mk ::
  private label : String
  private ref : IO.Ref α
  /-- The value that is still certified, if the present one waits for that. -/
  private before : IO.Ref (Option α)
  /-- The pages that have to be made again if this changes. -/
  private readers : View.Watch.Readers

instance [ToLabel κ] [ToHashTree α] : State.Entries (CertifiedMap κ α) κ α := ⟨(·.get? ·), (·.insert), (·.erase ·), some fun key => hash (toLabel key)⟩

namespace CertifiedState
variable [ToHashTree α]

instance [Nonempty α] : Nonempty (CertifiedState α) := ⟨⟨⟨Classical.choice inferInstance, fun _ => pure .empty⟩, "", Classical.choice inferInstance, Classical.choice inferInstance, Classical.choice inferInstance⟩⟩

private def certifyRoots : BaseIO Unit := do System.certifiedDataSet (← roots.get).rootHash

/-- Certifies what these variables have at the start. -/
def certify : Write Unit := CertifiedData.change certifyRoots

/-- Puts the hash of its value into the tree. -/
private def enter (x : CertifiedState α) : BaseIO Unit := do
  x.before.set none
  let digest := ToHashTree.digest (← x.ref.get)
  roots.modify (·.insert x.label (.pruned digest))

/-- Before a change that cannot be certified yet: queries go on to prove the old value until the new one is certified. Does
this variable wait for that already? -/
private def keep (x : CertifiedState α) : BaseIO Bool := do
  unless ← Task.isCleaningUp do return false
  if (← x.before.get).isSome then return true
  x.before.set (some (← x.ref.get))
  return false

/-- Use the command `certified state` instead. -/
def new (label : String) (initial : α) : BaseIO (CertifiedState α) := do
  let ref ← IO.mkRef initial
  let before ← IO.mkRef none
  let value := do match ← before.get with
    | some a => pure a
    | none => ref.get
  let x : CertifiedState α := { value, within := fun part => return (← roots.get).witness label fun _ => part, label, ref, before, readers := ← View.Watch.Readers.new }
  x.enter
  return x

@[inline] def get (x : CertifiedState α) : View α := x.readers.read x.ref.get

@[inline] private def change (x : CertifiedState α) (f : α → β × α) (tell : Write Unit) : Write β := do
  let waits ← x.keep
  let b ← x.ref.modifyGet f
  -- If it waits already, its hash is made of the value that it has then.
  if waits then CertifiedData.callSoon else CertifiedData.change do x.enter; certifyRoots
  tell
  return b

/-- Applies `f` to the value, which gives a result as well. -/
@[inline] def modifyGet (x : CertifiedState α) (f : α → β × α) : Write β := x.change f x.readers.changed

def set (x : CertifiedState α) (a : α) : Write Unit := x.modifyGet fun _ => ((), a)

/-- Changes the value. Make many changes in one `modify`, since the certified data is set at the end of each. -/
@[inline] def modify (x : CertifiedState α) (f : α → α) : Write Unit := x.modifyGet fun a => ((), f a)

/-- Runs a transition that may fail, and keeps the new value only if it does not. -/
def run [ToHashTree σ] (x : CertifiedState σ) (transition : StateT σ (Except ε) α) : Write (Except ε α) := do
  match transition (← x.ref.get) with
  | .ok (a, new) => x.set new; return .ok a
  | .error e => return .error e

section
variable [State.Entries μ κ β] [ToHashTree μ]

/-- What the map has at a key. A page that reads only this keeps its proof when another entry changes. -/
@[inline] def get? (x : CertifiedState μ) (key : κ) : View (Option β) := x.readers.readEntry (State.Entries.hash? μ) key do return State.Entries.get? (← x.ref.get) key
@[inline] def insert (x : CertifiedState μ) (key : κ) (value : β) : Write Unit := x.change (fun m => ((), State.Entries.insert m key value)) (x.readers.changedEntry (State.Entries.hash? μ) key)
@[inline] def erase (x : CertifiedState μ) (key : κ) : Write Unit := x.change (fun m => ((), State.Entries.erase m key)) (x.readers.changedEntry (State.Entries.hash? μ) key)

end

/-- How upgrades treat it. The certified data is set when all variables have been read. Web pages do not learn that `load` changes the variable. -/
def persistent [CandidType α] (x : CertifiedState α) (name : String) : Persistent where
  name
  save := some do return Persistent.message (← x.ref.get)
  header := Persistent.headerFor α
  load bytes := match decodeCandid α bytes (fuel := 2 ^ 62) (strict := true) with
    | .ok a => .ok do x.ref.set a; x.enter
    | .error e => .error (toString e)

end CertifiedState
end IC

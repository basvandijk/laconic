import IC.Execution
import Std.Data.TreeMap

/-!
Code that reads the canister's variables, and nothing else, so that its result can change only if one of them does:

    def total : View Nat := return (← balances.get).foldl (fun n _ balance => n + balance) 0

Web pages are made of such code (`IC.Http`), and each variable knows which pages have read it.
-/

namespace IC

/-- Something that `View` code has made. It is out of date when one of the variables changes that the code has read. -/
structure View.Watch where
  private mk ::
  /-- What to do then. It is done once. -/
  private act : IO.Ref (Option (Write Unit))
  private reads : IO.Ref Nat

/-- Code that reads variables of the canister, and nothing else: not the time, not who asks, not another canister. It can be used wherever
code reads the state.

(The argument is what the code makes, if somebody has to know when that is out of date. Nobody else can make a `View` of a function, since `View` is
irreducible. With a structure, each round of a loop would take stack.) -/
@[irreducible] def View (α : Type) : Type := Option View.Watch → Read α

namespace View

unseal View in
@[always_inline, inline] private def mk (run : Option Watch → Read α) : View α := run
unseal View in
@[always_inline, inline] private def run (x : View α) (w : Option Watch) : Read α := x w

unseal View in
@[always_inline] instance : Monad View := inferInstanceAs (Monad (ReaderT (Option Watch) Read))
instance : MonadExceptOf Error View where
  throw e := mk fun _ => throw e
  tryCatch x handler := mk fun w => tryCatch (x.run w) fun e => (handler e).run w
instance : Inhabited (View α) := ⟨throw default⟩
instance : MonadLift (Except Error) View := ⟨fun x => mk fun _ => liftM x⟩
instance : MonadLift (Except String) View := ⟨fun x => mk fun _ => liftM x⟩

@[always_inline] instance [MonadLiftT Read μ] : MonadLiftT View μ := ⟨fun x => liftM (x.run none)⟩

/-- Code whose result never changes while the canister runs this version of the program. Nothing checks that it is so. -/
def ofConstant (x : Read α) : View α := mk fun _ => x

namespace Watch

/-- What to do when all have been told that a variable has changed. If the argument is `true`, nobody has been told, and all have to start again. -/
initialize afterwards : IO.Ref (Bool → Write Unit) ← IO.mkRef fun _ => pure ()

/-- Has nothing changed yet of what the code has read? -/
def isWaiting (w : Watch) : BaseIO Bool := return (← w.act.get).isSome

/-- How many variables, and entries of maps, the code has read. A watch needs memory for each. -/
def size (w : Watch) : BaseIO Nat := w.reads.get

/-- Those who have read a variable, or single entries of it. -/
private structure Lists where
  all : Array Watch := #[]
  /-- All who have read single entries. So a change of everything need not go through the entries, of which there can be a million. -/
  single : Array Watch := #[]
  /-- By the hash of the entry's key. Two keys with the same hash count as one. This is no hash map, since strangers choose the keys: with numbers that fall
  into one bucket they could make each visit take more work than the one before. To change a tree takes ten times as long as to look something up, so what
  changes often is in an `IO.Ref`. -/
  entries : Std.TreeMap UInt64 (IO.Ref (Array Watch)) := {}
  /-- `used` has them. If not, they are empty. -/
  isUsed : Bool := false
  deriving Inhabited

/-- While a page is being made, no other one is. So if it is there already, it is the last one. -/
private def push (l : Array Watch) (w : Watch) (counts := true) : BaseIO (Array Watch) := do
  if ← l.back?.elim (pure false) (·.act.ptrEq w.act) then return l
  if counts then w.reads.modify (· + 1)
  return l.push w

/-- The lists in which there may be something, each once. -/
private initialize used : IO.Ref (List (IO.Ref Lists)) ← IO.mkRef []
/-- What has been taken out of them, and is not freed yet. -/
private initialize over : IO.Ref (List Lists) ← IO.mkRef []
/-- How much has been put into them, and how much of it was left when `tidy` has gone through them. -/
private initialize entered : IO.Ref (Nat × Nat) ← IO.mkRef (0, 0)

/-- What a variable has, so that it can tell when it changes. -/
structure Readers where
  private mk ::
  private any : IO.Ref Bool
  private lists : IO.Ref Lists

namespace Readers

def new : BaseIO Readers := return ⟨← IO.mkRef false, ← IO.mkRef {}⟩
instance : Nonempty Readers := ⟨⟨Classical.choice inferInstance, Classical.choice inferInstance⟩⟩

/-- Nobody else may refer to the lists, or this would copy them each time. -/
@[noinline] private def add (r : Readers) (w : Watch) (entry? : Option UInt64) : BaseIO Unit := do
  let { all, single, entries, isUsed } ← r.lists.swap {}
  unless isUsed do used.modify (r.lists :: ·)
  match entry? with
  | none =>
    let all ← push all w
    r.lists.set { all, single, entries, isUsed := true }
  | some key =>
    let single ← push single w (counts := false)
    match entries[key]? with
    | some waiting =>
      waiting.set (← push (← waiting.swap #[]) w)
      r.lists.set { all, single, entries, isUsed := true }
    | none =>
      let waiting ← IO.mkRef (← push #[] w)
      r.lists.set { all, single, entries := entries.insert key waiting, isUsed := true }
  r.any.set true

/-- Reads the variable. -/
@[always_inline, inline] def read (r : Readers) (value : Read α) : View α := View.mk fun
  | none => value
  | some w => do r.add w none; value
/-- Reads the entry of the variable at this key. Without a hash it counts as all. -/
@[always_inline, inline] def readEntry {κ : Type} (r : Readers) (hash? : Option (κ → UInt64)) (key : κ) (value : Read α) : View α := View.mk fun
  | none => value
  | some w => do r.add w (hash?.map (· key)); value

private def tellAll (l : Array Watch) : Write Unit := do for w in l do if let some act ← w.act.swap none then act

@[noinline] private def tell (r : Readers) (entry? : Option UInt64) : Write Unit := do
  let l ← r.lists.swap {}
  let single ← match entry? with
    | none => pure l.single
    | some key => l.entries[key]?.elim (pure #[]) (·.get)
  -- Only other entries have been read.
  if entry?.isSome && l.all.isEmpty && single.isEmpty then return ← r.lists.set l
  -- The pages lie all over the memory, and for each 64 KiB that a message changes the system counts 160,000 instructions. A clean-up after a trap may have
  -- only two billion, and what it does matters more: it may give back a lock.
  if l.all.size + single.size > 1000 && (← Task.isCleaningUp) then
    over.modify (l :: ·)
    return ← (← afterwards.get) true
  tellAll l.all
  tellAll single
  match entry? with
  | some key => r.lists.set { l with all := #[], entries := l.entries.erase key }
  | none =>
    r.lists.set { isUsed := l.isUsed }
    if l.entries.size > 1000 then over.modify (l :: ·)
  r.any.set !(← r.lists.get).entries.isEmpty
  (← afterwards.get) false

/-- The variable has changed. -/
@[inline] def changed (r : Readers) : Write Unit := do if ← r.any.get then r.tell none
/-- One entry of the variable has changed, or is new, or gone. -/
@[inline] def changedEntry {κ : Type} (r : Readers) (hash? : Option (κ → UInt64)) (key : κ) : Write Unit := do if ← r.any.get then r.tell (hash?.map (· key))

end Readers

/-- Runs `x`, and notes what it reads. -/
def run (x : View α) : Read (α × Watch) := do
  let w : Watch := ⟨← IO.mkRef none, ← IO.mkRef 0⟩
  try return (← x.run (some w), w) finally
    let n ← w.reads.get
    entered.modify fun (all, left) => (all + n, left)

/-- When a variable changes that the code has read, `act` is done. Nothing may have changed since `run`. -/
def wait (w : Watch) (act : Write Unit) : BaseIO Unit := w.act.set (some act)
/-- What it is for is over. -/
def cancel (w : Watch) : BaseIO Unit := w.act.set none

/-- No watch is needed any more: the variables forget all. -/
def cancelAll : BaseIO Unit := do
  for lists in ← used.swap [] do
    let l ← lists.swap {}
    over.modify (l :: ·)
  entered.set (0, 0)

/-- Frees what is over, as soon as it can be more than half. A million entries take a billion instructions, and a change may happen in a clean-up after a
trap, which has only two. So this is done before the next page is made, and never between `run` and `wait`. -/
def tidy : BaseIO Unit := do
  over.set []
  let (n, left) ← entered.get
  if n < 2 * left + 1000 then return
  let all ← used.swap []
  let mut n := 0
  for lists in all do
    let { all, single, entries, .. } ← lists.swap {}
    let all ← all.filterM isWaiting
    let single ← single.filterM isWaiting
    let mut kept := #[]
    let mut gone := #[]
    for (key, waiting) in entries do
      let left ← (← waiting.swap #[]).filterM isWaiting
      waiting.set left
      if left.isEmpty then gone := gone.push key else kept := kept.push (key, waiting)
      n := n + left.size
    -- It takes out what is gone, or begins again with what is left, whichever is less.
    let entries := if gone.size < kept.size then gone.foldl (·.erase ·) entries else kept.foldl (fun all (key, waiting) => all.insert key waiting) {}
    n := n + all.size
    unless all.isEmpty && single.isEmpty do
      lists.set { all, single, entries, isUsed := true }
      used.modify (lists :: ·)
  entered.set (n, n)

end IC.View.Watch

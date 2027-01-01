/-
Code of all shapes that Lean must accept where asynchronous code is started, which errors of calls are
clean, and types whose names end alike.
-/
import IC
open IC

namespace Tests.Accepted

state n : Nat := 0
def f (p : Principal) : Call Nat := remote p "f"
-- Blocks that end in code of other contexts, nested ones, and in transformers.
def a (p : Principal) : Update Nat := do
  let x ← start do
    let y ← await (f p)
    n.set y
  let z ← start (await (f p))
  let w ← start do
    let v ← start do
      n.modify (· + 1)
      n.get
    detach do
      n.set 5
    return (← await v) + (← cyclesAvailable)
  await x
  let (b, c) ← both (await (f p)) do n.get
  let (d, _) ← both n.get (n.set 3)
  return (← await z) + (← await w) + b + c + d
def b (p : Principal) : ExceptT String Update Nat := do
  let x ← start do await (f p)
  let (y, z) ← both (await (f p)) (await (f p))
  if y = z then throw "same"
  detach do discard <| await (f p)
  await x
def helper (p : Principal) : Async Nat := do await (f p)
def c (p : Principal) : Update Nat := do
  let x ← start (helper p)
  let y ← start do let z ← helper p; return z * 2
  let (u, v) ← both (helper p) (helper p)
  return (← await x) + (← await y) + u + v
def d (p : Principal) : CompositeQuery Nat := do
  let x ← start (await (f p))
  let fs ← #[1, 2].mapM fun _ => start (await (f p))
  return (← await x) + (← fs.mapM await).sum

/-! ## Code that reads variables only, wherever code can read them -/

namespace Views
def atLeast (limit : Nat) : View Unit := do unless limit ≤ (← n.get) do fail s!"less than {limit}"
def atLeastOne : View Unit := atLeast 1
def caught : View Nat := do try atLeast 5; return 1 catch e => print s!"{e}"; return 0
def thrown : View Nat := do throw (.failure "no number")
def converted : View Nat := do let x ← (.ok 5 : Except String Nat); return x
def inRead : Read Nat := return (← caught) + (← time)
def inWrite : Write Nat := do n.set (← caught); n.get
def inUpdate (p : Principal) : Update Nat := do return (← await (f p)) + (← caught)
def withError : ExceptT String View Nat := do if (← n.get) == 0 then throw "zero" else return 1
def withState : StateT Nat View Nat := do set (← n.get); get
def withOption : OptionT View Nat := do guard ((← n.get) > 0); n.get
def loop : View Nat := do
  let mut sum := 0
  for i in [0:10] do if i > (← n.get) then break else sum := sum + i
  return sum
/-- Lean has no order for pairs, so the variable has one of its own. -/
def order : String × Nat → String × Nat → Ordering := compareLex (compareOn Prod.fst) (compareOn Prod.snd)
state pairs : Std.TreeMap (String × Nat) Nat order := {}
def ofPair : View (Option Nat) := pairs.get? ("a", 1)
def changePairs : Write Unit := do pairs.insert ("a", 1) 5; pairs.erase ("a", 2)
@[query] def method : View Nat := caught
@[query (guard := atLeastOne)] def guarded : View (Except String Nat) := withError.run
@[update] def asUpdate : View Principal := canisterSelf
end Views

/-! ## Errors of calls -/

-- Only of these it is certain that the callee did nothing. After the fifth, a trap of the callee, an
-- earlier message execution of its method may have changed something.
#guard [1, 2, 3, 4, 5, 6].map (fun code => (CallError.rejected code "").isClean) == [true, true, true, false, false, false]
#guard [1, 2, 3, 4, 5, 6].map (fun code => (CallError.rejected code "").isUnknown) == [false, false, false, false, false, true]
#guard (CallError.notSent "").isClean && !(CallError.badReply "").isClean

end Tests.Accepted

/-! ## Names of types that are declared together -/

-- What is derived for `Folder.Folder` has a name that `Folder.Folder.Folder` ends with too.
namespace Folder
mutual
structure Folder where
  name : String
  folder : Option Folder.Folder
  deriving CandidType
structure Folder.Folder where
  parent : Folder
  since : Nat
  deriving CandidType
end
#guard (decodeCandid Folder (encodeCandid (⟨"a", some ⟨⟨"b", none⟩, 7⟩⟩ : Folder))).toOption.any fun a => a.folder.any (·.since == 7)
end Folder

/-! ## Several types at once, and private ones that contain themselves -/

namespace Several
structure Step where
  number : Nat
inductive Answer (α : Type) where
  | one (value : α) (after : Step)
  | none
deriving instance CandidType for Step, Answer
#guard (encodeCandid (Answer.one "a" ⟨5⟩)).size > 0
private inductive Path where
  | here
  | under (names : Array String) (rest : Path)
  deriving CandidType
#guard (decodeCandid Path (encodeCandid (Path.under #["a"] .here))).toOption.any (· matches .under #["a"] .here)
structure Inner (α : Type) where
  value : α
structure Outer (α : Type) where
  inner : Array α × Inner α
abbrev Outers (α : Type) := Array (Outer α)
structure Outermost (α : Type) where
  outer : Outers α
-- The order makes no difference.
deriving instance CandidType for Outermost, Outer, Inner
#guard (encodeCandid (α := Outermost String) ⟨#[⟨#["a"], ⟨"b"⟩⟩]⟩).size > 0
end Several

/-! ## Types that have an instance for a parameter themselves -/

namespace Own
structure Page (α : Type) [CandidType α] where
  items : Array α
  next : Option Nat := none
  deriving CandidType
inductive Tree (α β : Type) [CandidType β] where
  | leaf (name : α)
  | node (value : β) (left right : Tree α β)
  deriving CandidType
def again [CandidType α] (page : Page α) : Option (Page α) := (decodeCandid (Page α) (encodeCandid page)).toOption
#guard (again ⟨#["a", "b"], some 5⟩).any fun page => page.items == #["a", "b"] && page.next == some 5
#guard (decodeCandid (Tree String Nat) (encodeCandid (.node 7 (.leaf "a") (.leaf "b") : Tree String Nat))).toOption matches some (.node 7 (.leaf "a") (.leaf "b"))
end Own

/-! ## Conversions that take every value, although not in one step -/

namespace Conversion
inductive Answer where
  | yes | no
instance : CandidType Answer := .via (· matches .yes) fun | true => .ok .yes | false => .ok .no
inductive Price where
  | euros (n : Nat)
  | dollars (n : Nat)
structure Money where
  n : Nat
  inDollars : Bool
  deriving CandidType
instance : CandidType Price := .via (fun | .euros n => ({ n, inDollars := false } : Money) | .dollars n => { n, inDollars := true })
  fun m => if m.inDollars then .ok (.dollars m.n) else .ok (.euros m.n)
structure Percent where
  n : Nat
instance : CandidType Percent := .via (·.n) fun n =>
  let most := 100
  if n < most then .ok ⟨n⟩ else .ok ⟨most⟩
instance : StableKey Percent := .via (·.n) (fun | 0 => some ⟨0⟩ | n + 1 => some ⟨n + 1⟩) (h := fun ⟨n⟩ => by cases n <;> rfl)
#guard (CandidType.type (α := Answer × Price × Percent)).toDid == "record { bool; Money; nat }"
end Conversion

/-! ## Conditions with a constant that has no code

A message needs no text for it. Only a `stable state` does. -/

namespace Uncomputable
theorem exists_limit : ∃ n : Nat, n = 10 := ⟨10, rfl⟩
noncomputable def limit : Nat := exists_limit.choose
instance (n : Nat) : Decidable (n < limit) := decidable_of_iff (n < 10) (by rw [limit, exists_limit.choose_spec])
structure Below where
  n : Nat
  small : n < limit
  deriving CandidType
#guard (decodeCandid Below (encodeCandid 9)).toOption.isNone && (decodeCandid Below (encodeCandid (α := Below) ⟨9, by decide⟩)).toOption.any (·.n == 9)
end Uncomputable

/-! ## Names of variables -/

-- What the command `state` declares beside a variable must not come before what the program means.
namespace Variables
def initial : Nat := 5
state count : Nat := initial
def persistent : Nat := 6
state other : Nat := persistent
namespace Names
state initial : Nat := 0
state persistent : Nat := 0
certified state certified : Nat := 0
former state former : Nat
private state «private» : Nat := 0
state A.b : Nat := 0
state _root_.Variables.c : Nat := 0
-- An upgrade saves the second one of these under its name, and not the first one, whose full name begins with the namespace twice.
state Variables.Names.d : Nat := 1
state d : Nat := 2
example : d.persistent = State.persistent d "Variables.Names.d" := rfl
end Names
@[query] def all : Query Nat := return (← count.get) + (← other.get) + (← Names.initial.get) + (← Names.A.b.get) + (← c.get)
#guard_msgs in
export_canister
end Variables

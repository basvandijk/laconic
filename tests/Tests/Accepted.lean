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

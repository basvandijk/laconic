import Std.Data.HashSet.Basic
import Std.Data.TreeSet.Basic
import IC.StableSet
import IC.StableArray

/-!
From the heap to stable memory: the clause `from state (old : T)` of a `stable state`.

An upgrade that finds a `state` with the name of the structure puts its entries into it. This takes one insertion for each of them.
-/

namespace IC

/-- The collections `γ` whose elements can move into a structure `T` in stable memory. -/
class Stable.MovesInto (γ T : Type) where
  move : γ → T → Write Unit
  /-- The number of elements of the collection. -/
  count : γ → Nat
  /-- The number of elements of the structure. -/
  size : T → Read Nat

namespace Stable.MovesInto

/-! The loops of the standard library are not used here for the same reason as in `IC.Candid.pushEach`: where the compiler does not know the
types, they would call themselves once for each entry. -/

@[specialize] private def each (f : β → Write Unit) (xs : Array β) (i : Nat := 0) : Write Unit := do
  if h : i < xs.size then
    f xs[i]
    each f xs (i + 1)

@[specialize] private def eachOf (f : β → Write Unit) : List β → Write Unit
  | [] => return
  | x :: xs => do
    f x
    eachOf f xs

@[specialize] private def eachBelow (f : κ → α → Write Unit) : Std.DTreeMap.Internal.Impl κ (fun _ => α) → Write Unit
  | .leaf => return
  | .inner _ k a left right => do
    eachBelow f left
    f k a
    eachBelow f right

@[specialize] private def eachIn (f : κ → α → Write Unit) : Std.DHashMap.Internal.AssocList κ (fun _ => α) → Write Unit
  | .nil => return
  | .cons k a rest => do
    f k a
    eachIn f rest

variable [StableKey κ] [CandidType α]

instance {cmp : κ → κ → Ordering} : Stable.MovesInto (Std.TreeMap κ α cmp) (StableMap κ α) :=
  ⟨fun old m => eachBelow m.insert old.inner.inner, (·.size), (·.size)⟩
instance [BEq κ] [Hashable κ] : Stable.MovesInto (Std.HashMap κ α) (StableMap κ α) :=
  ⟨fun old m => each (eachIn m.insert) old.inner.inner.buckets, (·.size), (·.size)⟩
instance : Stable.MovesInto (Array (κ × α)) (StableMap κ α) := ⟨fun old m => each (fun (k, a) => m.insert k a) old, (·.size), (·.size)⟩
instance : Stable.MovesInto (List (κ × α)) (StableMap κ α) := ⟨fun old m => eachOf (fun (k, a) => m.insert k a) old, (·.length), (·.size)⟩

instance {cmp : κ → κ → Ordering} : Stable.MovesInto (Std.TreeSet κ cmp) (StableSet κ) :=
  ⟨fun old s => eachBelow (fun k _ => s.insert k) old.inner.inner.inner, (·.size), (·.size)⟩
instance [BEq κ] [Hashable κ] : Stable.MovesInto (Std.HashSet κ) (StableSet κ) :=
  ⟨fun old s => each (eachIn fun k _ => s.insert k) old.inner.inner.inner.buckets, (·.size), (·.size)⟩
instance : Stable.MovesInto (Array κ) (StableSet κ) := ⟨fun old s => each s.insert old, (·.size), (·.size)⟩
instance : Stable.MovesInto (List κ) (StableSet κ) := ⟨fun old s => eachOf s.insert old, (·.length), (·.size)⟩

instance : Stable.MovesInto (Array α) (StableArray α) := ⟨fun old a => each a.push old, (·.size), (·.size)⟩
instance : Stable.MovesInto (List α) (StableArray α) := ⟨fun old a => eachOf a.push old, (·.length), (·.size)⟩

end Stable.MovesInto

/-- The end of the clause: what a hook of the upgrade would do with a `former state`. No entry may take the place of another one with the same
key: of one from the same array or list, or of one that the structure has already, if the old version had both a variable and a structure with
this name. -/
def FormerState.moveInto [Stable.MovesInto γ T] (old : FormerState β) (convert : β → γ) (target : T) : Init Unit := do
  let some (name, b) ← old.take? | return
  let entries := convert b
  let count := Stable.MovesInto.count T entries
  let had ← Stable.MovesInto.size γ target
  let refuse (why : String) : Init Unit := fail s!"the entries of the `state` `{name}` cannot move into the `stable state`: {why}"
  try Stable.MovesInto.move entries target catch e => refuse (toString e)
  let left ← Stable.MovesInto.size γ target
  unless left == had + count do
    refuse s!"of {count} entries{if had == 0 then "" else s!", and {had} that it has already,"} only {left} would be left, since some have the \
      same key. The clause `from state (old : T) => …` can say what to do with them. So can a `@[post_upgrade]` function, with \
      `former {name.quote} state old : T` instead of the clause"

end IC

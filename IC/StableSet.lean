import IC.StableMap

/-!
Sets in stable memory, which the command `stable state` declares.

    stable state admins : StableSet Principal
    /-- Who follows whom. -/
    stable state follows : StableSet (Principal × Principal)

    @[query] def followedBy (user : Principal) : Query (Array Principal) := do
      return (← (follows.under user).toArray).map (·.2)

They are like the maps of `IC.StableMap`.
-/

namespace IC

/-- A set in stable memory, sorted, which `stable state` declares. `κ` needs an instance of `StableKey`, which belongs to the type (see
`StableMap`). -/
structure StableSet (κ : Type) [StableKey κ] where
  private mk ::
  private entries : StableMap κ Unit

namespace StableSet
variable [StableKey κ]

instance : Nonempty (StableSet κ) := ⟨⟨Classical.choice inferInstance⟩⟩

/-- The number of elements. This is known, and not counted. -/
def size (s : StableSet κ) : Read Nat := s.entries.size

/-- Is there no element? -/
def isEmpty (s : StableSet κ) : Read Bool := s.entries.isEmpty

/-- Is this an element? -/
def contains (s : StableSet κ) (k : κ) : Read Bool := s.entries.contains k

/-- Adds an element, which may be there already. It is an error if it has more than 8 KiB, or if there is not enough stable memory.
Then nothing changes. If the canister cannot pay for more stable memory, the message traps (see `IC.StableMap.insert` for all of this). -/
def insert (s : StableSet κ) (k : κ) : Write Unit := s.entries.insert k ()

/-- Removes an element, if it is there. -/
def erase (s : StableSet κ) (k : κ) : Write Unit := s.entries.erase k

/-- Removes all elements. This takes no longer if there are many. -/
def clear (s : StableSet κ) : Write Unit := s.entries.clear

/-! ## Parts of a set -/

/-- A part of a set: `s[a...b]`, or another range, `s.under p` or `s.startingWith text`, and all of these in `reverse`. A loop over it
may change the set, and wait for other canisters, as one over a part of a map (`IC.StableMap.Slice`). -/
structure Slice (κ : Type) [StableKey κ] where
  /-- The part of a map that has the elements as its keys. -/
  part : StableMap.Slice κ Unit

/-- All elements, as a part. -/
private def all (s : StableSet κ) : Slice κ := ⟨{ whole := s.entries }⟩

/-- The elements that begin with `p`: the first component of a tuple, the first field of a structure, or a tuple of the first
few. The types have to be the same (see `IC.StableMap.under`). For the beginning of a text there is `startingWith`. -/
def under (s : StableSet κ) [KeyBeginning π κ] (p : π) : Slice κ := ⟨s.entries.under p⟩

/-- The elements, which are texts, that begin with a text. -/
def startingWith (s : StableSet String) (text : String) : Slice String := ⟨s.entries.startingWith text⟩

/-- The elements from the last to the first. -/
def reverse (s : StableSet κ) : Slice κ := ⟨s.entries.reverse⟩

section
open StableKey.ToRange

instance : Std.Rcc.Sliceable (Slice κ) κ (Slice κ) := ⟨fun s r => ⟨s.part.within (toRange r)⟩⟩
instance : Std.Rco.Sliceable (Slice κ) κ (Slice κ) := ⟨fun s r => ⟨s.part.within (toRange r)⟩⟩
instance : Std.Rci.Sliceable (Slice κ) κ (Slice κ) := ⟨fun s r => ⟨s.part.within (toRange r)⟩⟩
instance : Std.Roc.Sliceable (Slice κ) κ (Slice κ) := ⟨fun s r => ⟨s.part.within (toRange r)⟩⟩
instance : Std.Roo.Sliceable (Slice κ) κ (Slice κ) := ⟨fun s r => ⟨s.part.within (toRange r)⟩⟩
instance : Std.Roi.Sliceable (Slice κ) κ (Slice κ) := ⟨fun s r => ⟨s.part.within (toRange r)⟩⟩
instance : Std.Ric.Sliceable (Slice κ) κ (Slice κ) := ⟨fun s r => ⟨s.part.within (toRange r)⟩⟩
instance : Std.Rio.Sliceable (Slice κ) κ (Slice κ) := ⟨fun s r => ⟨s.part.within (toRange r)⟩⟩
instance : Std.Rii.Sliceable (Slice κ) κ (Slice κ) := ⟨fun s _ => s⟩

instance : Std.Rcc.Sliceable (StableSet κ) κ (Slice κ) := ⟨fun s r => s.all[r.lower...=r.upper]⟩
instance : Std.Rco.Sliceable (StableSet κ) κ (Slice κ) := ⟨fun s r => s.all[r.lower...r.upper]⟩
instance : Std.Rci.Sliceable (StableSet κ) κ (Slice κ) := ⟨fun s r => s.all[r.lower...*]⟩
instance : Std.Roc.Sliceable (StableSet κ) κ (Slice κ) := ⟨fun s r => s.all[r.lower<...=r.upper]⟩
instance : Std.Roo.Sliceable (StableSet κ) κ (Slice κ) := ⟨fun s r => s.all[r.lower<...r.upper]⟩
instance : Std.Roi.Sliceable (StableSet κ) κ (Slice κ) := ⟨fun s r => s.all[r.lower<...*]⟩
instance : Std.Ric.Sliceable (StableSet κ) κ (Slice κ) := ⟨fun s r => s.all[*...=r.upper]⟩
instance : Std.Rio.Sliceable (StableSet κ) κ (Slice κ) := ⟨fun s r => s.all[*...r.upper]⟩
instance : Std.Rii.Sliceable (StableSet κ) κ (Slice κ) := ⟨fun s _ => s.all⟩

end

section
variable [Monad μ] [MonadLiftT Read μ] [ForIn μ Lean.Loop Unit]

instance : ForIn μ (Slice κ) κ := ⟨fun s init f => forIn s.part.keys init f⟩
instance : ForIn μ (StableSet κ) κ := ⟨fun s init f => forIn s.entries.keys init f⟩

end

namespace Slice

/-- The same elements in the other order. -/
def reverse (s : Slice κ) : Slice κ := ⟨s.part.reverse⟩

/-- All elements of the part. -/
def toArray (s : Slice κ) : Read (Array κ) := s.part.keys.toArray

/-- At most the first `limit` elements. -/
def take (s : Slice κ) (limit : Nat) : Read (Array κ) := s.part.keys.take limit

/-- The first element, if there is one. -/
def first? (s : Slice κ) : Read (Option κ) := s.part.keys.first?

/-- How many elements the part has. They are counted. -/
def count (s : Slice κ) : Read Nat := s.part.count

/-- Is there no element in the part? -/
def isEmpty (s : Slice κ) : Read Bool := s.part.isEmpty

/-- Removes the elements of the part, one after the other. -/
def clear (s : Slice κ) : Write Unit := s.part.clear

end Slice

/-- All elements. -/
def toArray (s : StableSet κ) : Read (Array κ) := s.all.toArray

/-- At most the first `limit` elements. -/
def take (s : StableSet κ) (limit : Nat) : Read (Array κ) := s.all.take limit

/-- The first element, if there is one. -/
def min? (s : StableSet κ) : Read (Option κ) := s.all.first?

/-- The last element, if there is one. -/
def max? (s : StableSet κ) : Read (Option κ) := s.reverse.first?

instance : Stable.Container (StableSet κ) Unit where
  new := return ⟨← Stable.Container.new⟩
  key := StableKey.format κ
  attach s := s.entries.attach .set
  isEmpty := isEmpty
  forget s := Stable.Container.forget s.entries

end StableSet
end IC

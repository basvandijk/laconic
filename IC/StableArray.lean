import IC.StableMap

/-!
Arrays in stable memory, which the command `stable state` declares.

    stable state log : StableArray Entry

    @[update] def act (what : String) : Update Unit := do
      log.push { time := ← time, who := ← caller, what }

    @[query] def page (start count : Nat) : Query (Array Entry) := do
      log[start...start + count].toArray

An array is a map (`IC.StableMap`) whose keys are the positions. So it can grow and shrink only at its end.
-/

namespace IC

/-- An array in stable memory, which `stable state` declares. `α` needs an instance of `CandidType`, which belongs to the type (see
`StableMap`). -/
structure StableArray (α : Type) [CandidType α] where
  private mk ::
  private entries : StableMap UInt64 α

namespace StableArray
variable [CandidType α]

instance : Nonempty (StableArray α) := ⟨⟨Classical.choice inferInstance⟩⟩

/-- The number of elements. This is known, and not counted. -/
def size (a : StableArray α) : View Nat := a.entries.size

/-- Is there no element? -/
def isEmpty (a : StableArray α) : View Bool := a.entries.isEmpty

/-- The key of a position. No array is so large that it has one at the largest of them. -/
private def key (i : Nat) : UInt64 := if i < 2 ^ 64 then i.toUInt64 else 0xFFFFFFFFFFFFFFFF

/-- The element at a position, if there is one. -/
def get? (a : StableArray α) (i : Nat) : View (Option α) := a.entries.get? (key i)

/-- The element at a position, or `default` if there is none. -/
def getD (a : StableArray α) (i : Nat) (default : α) : View α := a.entries.getD (key i) default

/-- The last element, if there is one. -/
def back? (a : StableArray α) : View (Option α) := return (← a.entries.maxEntry?).map (·.2)

/-- Adds an element at the end. It is an error if it is nested too deeply, or if there is not enough stable memory. Then nothing changes. If
the canister cannot pay for more stable memory, the message traps (see `IC.StableMap.insert`). -/
def push (a : StableArray α) (x : α) : Write Unit := do a.entries.insert (key (← a.size)) x

/-- Removes the last element, if there is one. -/
def pop (a : StableArray α) : Write Unit := do
  let n ← a.size
  if 0 < n then a.entries.erase (key (n - 1))

/-- Replaces the element at a position. It is an error if there is none. This can also fail as `push` can. -/
def set (a : StableArray α) (i : Nat) (x : α) : Write Unit := do
  let n ← a.size
  unless i < n do fail s!"there is no element {i} in an array of {n}"
  a.entries.insert (key i) x

/-- Changes the element at a position, if there is one. This can fail as `push` can. -/
def modify (a : StableArray α) (i : Nat) (f : α → α) : Write Unit := a.entries.modify (key i) f

/-- Removes all elements. This takes no longer if there are many. -/
def clear (a : StableArray α) : Write Unit := a.entries.clear

/-! ## Parts of an array -/

/-- A part of an array: `a[i...j]`, or this in `reverse`. A loop over it may change the array, and wait for other canisters, as one over a
part of a map (`IC.StableMap.Slice`).

The positions `i` and `j` are those in the array, and a part has no ranges itself. `a.reverse.take 10` are the last ten elements, and
`a[n - 20...n - 10].reverse` the ten before them, if `n` is the size of the array. -/
structure Slice (α : Type) [CandidType α] where
  /-- The part of a map that has the elements as its values. It is private, since it can be cleared, and an array has no holes. -/
  private part : StableMap.Slice UInt64 α

/-- All elements, as a part. -/
private def all (a : StableArray α) : Slice α := ⟨{ whole := a.entries }⟩

/-- The elements from the last to the first. -/
def reverse (a : StableArray α) : Slice α := ⟨a.entries.reverse⟩

instance : Std.Rco.Sliceable (StableArray α) Nat (Slice α) := ⟨fun a r => ⟨a.entries[key r.lower...key r.upper]⟩⟩
instance : Std.Rci.Sliceable (StableArray α) Nat (Slice α) := ⟨fun a r => ⟨a.entries[key r.lower...*]⟩⟩
instance : Std.Rio.Sliceable (StableArray α) Nat (Slice α) := ⟨fun a r => ⟨a.entries[*...key r.upper]⟩⟩
instance : Std.Rcc.Sliceable (StableArray α) Nat (Slice α) := ⟨fun a r => a[r.lower...r.upper + 1]⟩
instance : Std.Roc.Sliceable (StableArray α) Nat (Slice α) := ⟨fun a r => a[r.lower + 1...r.upper + 1]⟩
instance : Std.Roo.Sliceable (StableArray α) Nat (Slice α) := ⟨fun a r => a[r.lower + 1...r.upper]⟩
instance : Std.Roi.Sliceable (StableArray α) Nat (Slice α) := ⟨fun a r => a[r.lower + 1...*]⟩
instance : Std.Ric.Sliceable (StableArray α) Nat (Slice α) := ⟨fun a r => a[*...r.upper + 1]⟩
instance : Std.Rii.Sliceable (StableArray α) Nat (Slice α) := ⟨fun a _ => a.all⟩

section
variable [Monad μ] [MonadLiftT View μ] [ForIn μ Lean.Loop Unit]

instance : ForIn μ (Slice α) α := ⟨fun s init f => forIn s.part init fun (_, x) => f x⟩
instance : ForIn μ (StableArray α) α := ⟨fun a init f => forIn a.entries init fun (_, x) => f x⟩

end

namespace Slice

/-- The same elements in the other order. -/
def reverse (s : Slice α) : Slice α := ⟨s.part.reverse⟩

/-- All elements of the part. -/
def toArray (s : Slice α) : View (Array α) := s.part.takeValues none

/-- At most the first `limit` elements. `log.reverse.take 10` are the last ten, the newest first. -/
def take (s : Slice α) (limit : Nat) : View (Array α) := s.part.takeValues (some limit)

/-- The first element, if there is one. -/
def first? (s : Slice α) : View (Option α) := return (← s.take 1)[0]?

/-- How many elements the part has. They are counted, but not read. -/
def count (s : Slice α) : View Nat := s.part.count

/-- Is there no element in the part? -/
def isEmpty (s : Slice α) : View Bool := s.part.isEmpty

end Slice

/-- All elements. -/
def toArray (a : StableArray α) : View (Array α) := a.all.toArray

/-- At most the first `limit` elements. -/
def take (a : StableArray α) (limit : Nat) : View (Array α) := a.all.take limit

instance : Stable.Container (StableArray α) α where
  new := return ⟨← Stable.Container.new⟩
  key := StableKey.format UInt64
  attach a := a.entries.attach .array
  isEmpty := isEmpty
  forget a := Stable.Container.forget a.entries

end StableArray
end IC

import Std.Data.HashMap.Basic
import Std.Data.HashSet.Basic
import Std.Data.TreeMap.Basic
import Std.Data.TreeSet.Basic
import IC.Candid.Class
import IC.Candid.Tree

/-!
The maps and sets of the standard library in messages, and in the state that upgrades save.

A map is a `vec record { K; V }`, the pairs of its keys and values, and a set is a `vec` of its
elements. If there are several values for a key, the last one counts. In the state that an upgrade reads this is an
error (`distinct`), since entries would get lost. For a `stable state`, that no key is there twice is a condition on the
values: an array in them does not become a map or a set without a clause.

`Std.TreeMap` is the better choice for a map whose keys come from callers: they can choose keys that
make a `Std.HashMap` slow. A tree also shares what does not change with its old value, so
`State.run`, which keeps that in case of an error, copies nothing.
-/

namespace IC.CandidType

open IC.Candid

variable [CandidType κ] [CandidType α]

/-- A key and its value: a record of two, also if the value is a tuple. -/
def entryType (κ α : Type) [CandidType κ] [CandidType α] : Ty := .record [(.id 0, type κ), (.id 1, type α)]
def mapType (κ α : Type) [CandidType κ] [CandidType α] : Ty := .where (fun _ => noKeyTwice) (fun _ => false) (.vec (entryType κ α))
def setType (α : Type) [CandidType α] : Ty := .where (fun _ => noElementTwice) (fun _ => false) (.vec (type α))
@[inline] def entry : Decoder (κ × α) :=
  record 2 do return (← field (.id 0) 0 default? decode, ← field (.id 1) 1 default? decode)

@[noinline] private def coincide? (input : Input) (pos size : Nat) : Option Mismatch :=
  match readCount input.bytes pos with
  | .ok n _ => if n = size then none else some (.invalid s!"of its {n} entries only {size} would be left, since some of them count as equal now")
  | .error _ => none

/-- Reads a map or a set, of which `size` is the size. What came from other entries of the state must not be equal: a new version can have
another order of the keys, or a set where there was an array. -/
@[inline] def distinct (size : β → Nat) (d : Decoder β) : Decoder β := fun input wire stall pos fuel =>
  match d input wire stall pos fuel with
  | .ok b next fuel => match if input.common.strict then coincide? input pos (size b) else none with
    | none => .ok b next fuel
    | some why => .mismatch why next fuel
  | r => r

/-- Appends each entry of a map, in the order of `Std.HashMap.fold`. That is not used for the same reason as in `pushEach`, so
this goes over the buckets by itself, which are internals of Lean's standard library. -/
@[specialize] def pushEntries [BEq κ] [Hashable κ] (entry : κ → α → ByteArray → ByteArray) (m : Std.HashMap κ α) (bs : ByteArray) : ByteArray :=
  pushEach bucket m.inner.inner.buckets bs
where
  @[specialize] bucket : Std.DHashMap.Internal.AssocList κ (fun _ => α) → ByteArray → ByteArray
    | .nil, bs => bs
    | .cons k a rest, bs => bucket rest (entry k a bs)

/-- The table grows with the entries, though the sender says how many there are. If it had room for all of them from the
start, they would come in another order than in earlier versions of this library, also where `encodeCandid` writes them
again. And it would stay too large if many of them had the same key. -/
instance [BEq κ] [Hashable κ] : CandidType (Std.HashMap κ α) where
  type := mapType κ α
  encode m bs := pushEntries (fun k a bs => encode a (encode k bs)) m (pushNat m.size bs)
  decode := distinct (·.size) (vector entry (fun m (k, a) => m.insert k a) ∅)

instance {cmp : κ → κ → Ordering} : CandidType (Std.TreeMap κ α cmp) where
  type := mapType κ α
  encode m bs := m.foldl (fun bs k a => encode a (encode k bs)) (pushNat m.size bs)
  decode := distinct (·.size) ((vector entry (fun m (k, a) => m.add .insert k a) (Growing.map ∅) Growing.new).map Growing.toMap)

instance [BEq α] [Hashable α] : CandidType (Std.HashSet α) where
  type := setType α
  encode s bs := pushEntries (fun a _ bs => encode a bs) s.inner (pushNat s.size bs)
  decode := distinct (·.size) (vector decode (fun s a => s.insert a) ∅)

instance {cmp : α → α → Ordering} : CandidType (Std.TreeSet α cmp) where
  type := setType α
  encode s bs := s.foldl (fun bs a => encode a bs) (pushNat s.size bs)
  decode := distinct (·.size) ((vector decode (fun s a => s.add .insertIfNew a ()) (Growing.map ∅) Growing.new).map fun s => ⟨s.toMap⟩)

end IC.CandidType

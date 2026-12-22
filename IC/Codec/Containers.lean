/-
The maps and sets of the standard library in messages, and in the state that upgrades save.

A map is a `vec record { K; V }`, the pairs of its keys and values, and a set is a `vec` of its
elements. If there are several values for a key, the last one counts.

`Std.TreeMap` is the better choice for a map whose keys come from callers: they can choose keys that
make a `Std.HashMap` slow. A tree also shares what does not change with its old value, so
`State.run`, which keeps that in case of an error, copies nothing.
-/
import Std.Data.HashMap.Basic
import Std.Data.HashSet.Basic
import Std.Data.TreeMap.Basic
import Std.Data.TreeSet.Basic
import IC.Codec.Class

namespace IC.CandidType

open Codec

variable [CandidType κ] [CandidType α]

/-- A key and its value: a record of two, also if the value is a tuple. -/
private def entryType (κ α : Type) [CandidType κ] [CandidType α] : Ty := .record [(.id 0, type κ), (.id 1, type α)]
@[specialize] private def entries (insert : β → κ → α → β) (empty : β) : Decoder β :=
  vector (record do return (← field (.id 0) 0 default? decode, ← field (.id 1) 1 default? decode)) (fun m (k, a) => insert m k a) empty

instance [BEq κ] [Hashable κ] : CandidType (Std.HashMap κ α) where
  type := .vec (entryType κ α)
  encode m bs := m.fold (fun bs k a => encode a (encode k bs)) (pushNat m.size bs)
  decode := entries Std.HashMap.insert ∅

instance {cmp : κ → κ → Ordering} : CandidType (Std.TreeMap κ α cmp) where
  type := .vec (entryType κ α)
  encode m bs := m.foldl (fun bs k a => encode a (encode k bs)) (pushNat m.size bs)
  decode := entries Std.TreeMap.insert ∅

instance [BEq α] [Hashable α] : CandidType (Std.HashSet α) where
  type := .vec (type α)
  encode s bs := s.fold (fun bs a => encode a bs) (pushNat s.size bs)
  decode := vector decode (fun s a => s.insert a) ∅

instance {cmp : α → α → Ordering} : CandidType (Std.TreeSet α cmp) where
  type := .vec (type α)
  encode s bs := s.foldl (fun bs a => encode a bs) (pushNat s.size bs)
  decode := vector decode (fun s a => s.insert a) ∅

end IC.CandidType

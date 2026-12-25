import IC
open IC

/-! Structures for which the canister would have functions that are too complex for the network if each were read by one
function, or if `wasm-opt` put into one what reads the fields (`lasm/src/ic/ic-link.mjs`). -/

open Lean in
/-- Declares the structures that have too many fields to be written here. -/
macro "declare" : command => do
  let names (letter : String) (count : Nat) : Array Ident := (Array.range count).map fun i => mkIdent (.mkSimple s!"{letter}{i}")
  let (options, numbers, proofs) := (names "f" 200, names "f" 60, names "p" 60)
  `(structure $(mkIdent `Optional) where
      ($options* : Option Nat)
      deriving CandidType
    structure $(mkIdent `Checked) where
      ($numbers* : Nat)
      $[$proofs:ident : $numbers < 1000]*
      deriving CandidType)
declare

/-- Only a few fields, but what reads one is used for no other. -/
structure Mixed where
  a : Option Nat
  b : Option Int
  c : Option String
  d : Option Principal
  e : Option ByteArray
  f : Option Bool
  g : Option UInt8
  h : Option UInt16
  i : Option UInt32
  j : Option UInt64
  k : Array Nat
  l : Array Int
  m : Array String
  n : Array Principal
  o : Array (Option Nat)
  p : Array (Nat × String)
  deriving CandidType

structure Few (α : Type) where
  first : α
  second : α
  third : Option α
  deriving CandidType

open Lean in
/-- Declares `Level1` to `Level12`. Each has a few values of the one before, and these represent it. If what reads a type were put
into what reads the next one, there would be three times as much code at each level, and Lean could not compile this. -/
macro "declareLevels" : command => do
  let level (i : Nat) := mkIdent (if i = 0 then ``Nat else .mkSimple s!"Level{i}")
  return ⟨mkNullNode (← (Array.range 12).mapM fun i => `(
    structure $(level (i + 1)) where
      few : Few $(level i)
    instance : CandidType $(level (i + 1)) := .via (·.few) (.ok ⟨·⟩)))⟩
declareLevels

@[query] def options (x : Optional) : Optional := x
@[query] def numbers (x : Checked) : Checked := x
@[query] def mixed (x : Mixed) : Mixed := x
@[query] def levels (x : Level12) : Level12 := x

export_canister

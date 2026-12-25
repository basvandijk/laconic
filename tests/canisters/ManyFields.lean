import IC
open IC

/-! Types for which the canister would have functions that are too complex for the network if each were read by one function, or if
`wasm-opt` put into one what reads the fields or the alternatives (`lasm/src/ic/ic-link.mjs`). And types that could not be compiled,
or only in minutes, if the code for a type were a part of the code for each type around it. -/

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
/-- Declares `Level1` to `Level12`, and `Nested1` to `Nested12`. Each has a few values of the one before: these represent a `Level`, and
a `Nested` has them for its fields. If what reads a type were put into what reads the next one, there would be three times as much
code at each level, and Lean could not compile this. -/
macro "declareLevels" : command => do
  let type (name : String) (i : Nat) := mkIdent (if i = 0 then ``Nat else .mkSimple s!"{name}{i}")
  return ⟨mkNullNode (← (Array.range 12).flatMapM fun i => do
    let (level, nested) := (type "Level" (i + 1), type "Nested" (i + 1))
    return #[← `(structure $level where few : Few $(type "Level" i)), ← `(instance : CandidType $level := .via (·.few) (.ok ⟨·⟩)),
      ← `(structure $nested where
        (first second : $(type "Nested" i))
        third : Option $(type "Nested" i)
        deriving CandidType)])⟩
declareLevels

open Lean in
/-- Declares an enumeration, for which the C compiler took four minutes when each of its cases was inside the one before it, and a
variant with so many values that one function cannot read them all. -/
macro "declareVariants" : command => do
  let names (name : String) (count : Nat) : Array Ident := (Array.range count).map fun i => mkIdent (.mkSimple s!"{name}{i}")
  let colors ← (names "color" 300).mapM fun name => `(Parser.Command.ctor| | $name:ident)
  let [number, text, other] := [`number, `text, `other].map mkIdent | Macro.throwUnsupported
  let events ← (names "event" 64).mapM fun name =>
    `(Parser.Command.ctor| | $name:ident ($number : Nat) ($text : String) ($other : Option Nat))
  `(inductive $(mkIdent `Color) where $colors* deriving CandidType
    inductive $(mkIdent `Event) where $events* deriving CandidType)
declareVariants

@[query] def options (x : Optional) : Optional := x
@[query] def numbers (x : Checked) : Checked := x
@[query] def mixed (x : Mixed) : Mixed := x
@[query] def levels (x : Level12) : Level12 := x
@[query] def nested (x : Nested12) : Nested12 := x
@[query] def colors (x : Array (Option Color)) : Array (Option Color) := x
@[query] def events (x : Array Event) : Array Event := x

export_canister

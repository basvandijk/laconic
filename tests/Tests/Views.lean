/-
Who is told when a variable changes (`IC.View`), against a simple model: a list of all who have read something.
-/
import IC
import Tests.Random
open IC Tests

namespace Tests.Views

open Lean Elab Term in
/-- What is private in `IC/View.lean`. -/
local elab "hidden% " name:ident x:(ppSpace colGt term:max)? : term => do
  let private_ := .const (mkPrivateNameCore `IC.View name.getId) []
  match x with
  | none => return private_
  | some x => elabAppArgs private_ #[] #[.stx x] none false false

/-- How much there is in the lists of all variables. -/
private def held : BaseIO Nat := do
  let mut n := 0
  for lists in ← (hidden% IC.View.Watch.used).get do
    let l ← lists.get
    let (all, single, entries) := (hidden% IC.View.Watch.Lists.all l, hidden% IC.View.Watch.Lists.single l, hidden% IC.View.Watch.Lists.entries l)
    n := n + all.size + single.size
    for (_, waiting) in entries do n := n + 1 + (← waiting.get).size
  return n

/-- Something that has read variables, and waits for a change. -/
structure Reader where
  id : Nat
  watch : View.Watch
  /-- The numbers of the variables, and the keys of their entries, or `none` for a whole variable. -/
  reads : List (Nat × Option Nat)

/-- Random reads, changes of variables and of single entries, and readers that are not needed any more. Each time those have to be told who have read what
has changed, once, and nobody else. -/
def watches (seed steps : Nat) : IO Unit := do
  let generator ← IO.mkRef (mkStdGen seed)
  let random {α : Type} (g : Gen α) : BaseIO α := Gen.from generator g
  let now {α : Type} (x : Write α) : IO α := do
    match ← x.toBaseIO with
    | .ok a => return a
    | .error e => throw (.userError s!"{e}")
  let first ← View.Watch.Readers.new
  let others ← (Array.range 3).mapM fun _ => View.Watch.Readers.new
  let named (v : Nat) : View.Watch.Readers := others.getD v first
  let told : IO.Ref (List Nat) ← IO.mkRef []
  let mut readers : List Reader := []
  -- How many readers there are at most, and how many entries
  let mut (most, keys) := (0, 1)
  for step in [0:steps] do
    let atEnd := 4 * step ≥ 3 * steps
    if step % 1000 == 0 || atEnd then
      most ← if atEnd then pure 5 else random (pick #[5, 50, 400])
      keys ← if atEnd then pure 1_000_000 else random (pick #[10, 1000, 1_000_000])
      for r in readers.drop most do r.watch.cancel
      readers := readers.take most
    match ← random (below 20) with
    | 0 =>
      let i ← random (below readers.length)
      if let some r := readers[i]? then
        r.watch.cancel
        readers := readers.eraseIdx i
    | 1 | 2 | 3 | 4 | 5 =>
      let v ← random (below 4)
      let key ← random (below keys)
      -- A change of the whole variable, or of an entry, which counts as one of the whole if nobody knows the hash of its key
      let all := !atEnd && (← random (once 20))
      now <| if !all then (named v).changedEntry (some Nat.toUInt64) key else if step % 2 == 0 then (named v).changed else (named v).changedEntry none key
      let (expected, rest) := readers.partition fun r => r.reads.any fun (v', key?) => v' == v && (all || key?.all (· == key))
      let ids := (← told.swap []).mergeSort
      unless ids == (expected.map (·.id)).mergeSort do
        throw (.userError s!"step {step}: after a change of {v} {if all then none else some key} these are told: {ids}, and not {expected.map fun r => (r.id, r.reads)}")
      readers := rest
    | _ =>
      let reads ← random do times (← below 8) do
        let (v, key) := (← below 4, ← below keys)
        return (v, if ← once 4 then none else some key)
      View.Watch.tidy
      let read : Nat × Option Nat → View Unit
        | (v, some key) => (named v).readEntry (some Nat.toUInt64) key (pure ())
        | (v, none) => if step % 2 == 0 then (named v).read (pure ()) else (named v).readEntry (κ := Nat) none 7 (pure ())
      let (before, after) := reads.splitAt (reads.length / 2)
      let ((), watch) ← now (View.Watch.run do try before.forM read; fail "an error" catch _ => after.forM read)
      unless (← watch.size) == reads.eraseDups.length do throw (.userError s!"step {step}: it has read {← watch.size} things, and not {reads.eraseDups}")
      -- Some pages get no proof.
      unless ← random (once 10) do
        watch.wait (told.modify (step :: ·))
        readers := { id := step, watch, reads } :: readers
        for r in readers.drop most do r.watch.cancel
        readers := readers.take most
  -- What is over does not stay for ever.
  let held ← held
  if held > 4000 then throw (.userError s!"the lists have {held} elements, for {readers.length} readers")

end Tests.Views

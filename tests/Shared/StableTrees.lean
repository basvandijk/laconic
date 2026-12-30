/-
What has to hold of the pages of search trees (IC/StableTree), and random entries for them. The native test
(tests/StableTreeTest.lean) and the canister `StableTrees` use this.
-/
import IC.StableTree.Range
import Std.Data.TreeMap

namespace Shared.StableTrees

open IC IC.StableTree

/-! ## What has to hold of a store -/

structure Check where
  /-- Where each page is that was seen. -/
  seen : Std.TreeMap Nat String := {}
  errors : Array String := #[]
  leaves : Nat := 0
  inner : Nat := 0
  /-- What the cells of all leaves take. -/
  fill : Nat := 0
  /-- Leaves without entries that are not the first page of a tree. -/
  empty : Nat := 0
  /-- Pages with values. -/
  outside : Nat := 0

abbrev Checking (m : Type → Type) := StateT Check m

section
variable {m : Type → Type} [Monad m] [Memory m]

def fault (message : String) : Checking m Unit := modify fun c => { c with errors := c.errors.push message }

def see (page : Nat) (what : String) : Checking m Unit := do
  if page == 0 then fault s!"page 0 as {what}"
  if let some other := (← get).seen[page]? then fault s!"page {page} is both {other} and {what}"
  modify fun c => { c with seen := c.seen.insert page what }

/-- A chain of `n` pages, whose last one must be `last`, if that is known. -/
def seeChain (first n : Nat) (last? : Option Nat) (what : String) : Checking m Unit := do
  let mut page := first
  let mut last := 0
  for _ in [0:n] do
    see page what
    last := page
    page ← Memory.word (m := m) (← Memory.locate (m := m) page) 0
  if let some should := last? then if last != should then fault s!"the last page of {what} is {last}, and not {should}"
  if what == "free" && page != 0 then fault s!"the list of free pages goes on behind its end"

/-- Checks the pages of a tree, and gives its entries. Trees that are taken apart have lost cells at the end. -/
partial def checkPage (page level : Nat) (low? high? : Option ByteArray) (isRoot dropped : Bool) : Checking m (Array (ByteArray × ByteArray)) := do
  see page (if dropped then "part of a dropped tree" else s!"part of a tree, level {level}")
  let size := Memory.pageSize m
  let p ← Memory.locate (m := m) page
  let short (offset : Nat) : Checking m Nat := Memory.short (m := m) p offset
  if (← short 0) != level then fault s!"page {page} has level {← short 0}, and not {level}"
  let count ← short 2
  let used ← short 4
  let garbage ← short 6
  if 16 + 2 * count + used > size then fault s!"page {page} is too full"
  let slots ← (Array.range count).mapM fun i => short (16 + 2 * i)
  let sizes ← slots.mapM fun cell => (sizeAt p cell : m Nat)
  if !dropped then
    if used != garbage + sizes.sum then fault s!"page {page}: its cells take {sizes.sum}, and not {used} - {garbage}"
    if !isRoot && level != 0 && count == 0 then fault s!"page {page} is empty"
  modify fun c => if level == 0 then { c with leaves := c.leaves + 1, fill := c.fill + sizes.sum + 2 * count, empty := c.empty + if count == 0 && !isRoot then 1 else 0 }
    else { c with inner := c.inner + 1 }
  -- The cells do not overlap.
  let mut free := size - used
  for (start, size) in (slots.zip sizes).qsort (·.1 < ·.1) do
    if start < free then fault s!"page {page}: cells overlap at {start}"
    free := start + size
  if free > size then fault s!"page {page}: a cell goes beyond the end"
  -- Whatever has come and gone, two leaves side by side have more than two thirds of a page together.
  if level == 1 && !dropped then
    let fills ← (Array.range count).mapM fun i => (do fill (← Memory.locate (← childAt p i)) : m Nat)
    for (left, right) in fills.zip (fills.extract 1) do
      if 3 * (left + right) ≤ 2 * capacity m then fault s!"page {page}: two leaves side by side have only {left} and {right} bytes"
  let keys ← (Array.range count).mapM fun i => (keyAt p i : m ByteArray)
  let mut entries := #[]
  for i in [0:count] do
    let key := keys[i]!
    -- The first key of a page above the leaves does not matter.
    let ignored := level != 0 && i == 0
    if !ignored then
      if let some low := low? then if compare key low == .lt then fault s!"page {page}: key {i} is too low"
      if let some high := high? then if compare key high != .lt then fault s!"page {page}: key {i} is too high"
    if i > (if level == 0 then 0 else 1) && compare keys[i - 1]! key != .lt then fault s!"page {page}: keys {i - 1} and {i} are not in order"
    if key.size > maxKeySize m then fault s!"page {page}: key {i} is too large"
    if level != 0 then
      if sizes[i]! != 12 + key.size then fault s!"page {page}: cell {i} has {sizes[i]!} bytes"
      let next := if i + 1 < count then some keys[i + 1]! else high?
      entries := entries ++ (← checkPage (← childAt (m := m) p i) (level - 1) (if ignored then low? else some key) next false dropped)
    else
      let cell := slots[i]!
      let value ← short (cell + 2)
      if 2 * (sizes[i]! + 2) > size - 16 then fault s!"page {page}: cell {i} takes more than half of it"
      if value == 65535 then
        let at_ := cell + 4 + key.size
        let word (offset : Nat) : Checking m Nat := Memory.word (m := m) p offset
        seeChain (← word at_) (piecesOf m (← word (at_ + 16))) (some (← word (at_ + 8))) "a value"
        modify fun c => { c with outside := c.outside + piecesOf m 1 }
      entries := entries.push (key, ← valueAt (m := m) p cell)
  return entries

def checkTree (root : Nat) : Checking m (Array (ByteArray × ByteArray)) := do
  let p ← Memory.locate (m := m) root
  let entries ← checkPage root (← Memory.short (m := m) p 0) none none true false
  if entries.size != (← StableTree.size (m := m) root) then fault s!"tree {root} says {← StableTree.size (m := m) root} entries, and has {entries.size}"
  return entries

/-- Checks that each page of the store is in exactly one place, and that there is one for `clear`. The trees must be all that there are.
The answer has their entries. -/
def checkStore (trees : Array Nat) : Checking m (Array (Array (ByteArray × ByteArray))) := do
  let store ← Memory.locate (m := m) 0
  let word (offset : Nat) : Checking m Nat := Memory.word (m := m) store offset
  let entries ← trees.mapM fun tree => checkTree tree
  seeChain (← word 16) (← word 24) none "free"
  let mut dropped ← word 32
  while dropped != 0 do
    let p ← Memory.locate (m := m) dropped
    discard <| checkPage dropped (← Memory.short (m := m) p 0) none none true true
    dropped ← Memory.word (m := m) p 8
  let next ← word 8
  let seen := (← get).seen
  for page in [1:next] do unless seen.contains page do fault s!"page {page} is lost"
  if let some last := seen.maxKey? then if last ≥ next then fault s!"page {last} has not been taken yet"
  if next > (← Memory.size (m := m)) then fault "there are more pages than memory"
  if (← available (m := m)) == 0 then fault "there is no page for `clear`"
  return entries

end

/-! ## Random things -/

/-- What the last random number leaves for the next one. -/
abbrev Random := StateM UInt64

def bits64 : Random UInt64 := modifyGet fun (s : UInt64) =>
  let s : UInt64 := s ^^^ s <<< 13
  let s : UInt64 := s ^^^ s >>> 7
  let s : UInt64 := s ^^^ s <<< 17
  (s * 0x2545F4914F6CDD1D, s)

def below (n : Nat) : Random Nat := return (← bits64).toNat % (max n 1)

def bytes (size letters : Nat) : Random ByteArray := do
  let mut b := .emptyWithCapacity size
  for _ in [0:size] do
    let x ← below letters
    b := b.push (if letters == 256 then x.toUInt8 else #[0, 1, 255, 97, 98].getD x 7)
  return b

/-- A number with its highest byte first. -/
def bigEndian (n size : Nat) : ByteArray := size.fold (fun i _ b => b.push (n >>> (8 * (size - 1 - i))).toUInt8) .empty

/-- Keys of all sizes up to the largest one, many of which have the same beginning, and many of which come again. -/
def randomKey (most : Nat) : Random ByteArray := do
  match ← below 15 with
  -- Many are prefixes of each other, or differ only in zeros at the end.
  | 10 => return (← bytes (← below 13) 3).extract 0 most
  | 11 => return ((← bytes (← below 3) 3) ++ ⟨.replicate (← below 40) 0⟩).extract 0 most
  -- The largest sizes, and the same beginning but for the last bytes.
  | 12 =>
    let tail ← bytes (← below 6) 5
    return ⟨.replicate (most - (← below 10) - tail.size) 200⟩ ++ tail
  -- A difference at any place of a long key.
  | 13 =>
    let k : ByteArray := ⟨.replicate (1 + (← below most)) 128⟩
    return k.set! (← below k.size) (← below 256).toUInt8
  | 14 => return ⟨.replicate (← below (most + 1)) (if (← below 2) == 0 then 0 else 255)⟩
  | 0 => bytes (← below 4) 5
  | 1 | 2 => bytes (← below 14) 2
  | 3 | 4 => return pushShort (← bytes 11 1) (← below 700)
  | 5 | 6 => return ByteArray.empty |>.push (← below 256).toUInt8 |>.push (← below 8).toUInt8
  | 7 => return (← bytes 29 1).set! (← below 29) (← below 256).toUInt8
  | 8 => bytes 8 256
  | _ => return (← bytes (← below (most + 1)) 1) ++ (← bytes (← below 2) 3) |>.extract 0 most

def randomValue (page : Nat) (large : Bool) : Random ByteArray := do
  let size ← match ← below 24 with
    -- Where a value leaves the tree, and other parts of a page.
    | 20 => pure ((page - 16) / 2 - 6 - (← below 40))
    | 21 => pure ((page - 16) / (3 + (← below 4)) - (← below 20))
    | 22 => below (page / 2)
    | 0 => below (page / 2 + 200)
    | 1 => if large then below (3 * page) else below 100
    | 2 => if large then pure ((page - 8) * (1 + (← below 2)) + (← below 3) - 1) else pure 0
    | 3 | 4 | 5 => below 300
    | 6 => pure 0
    | _ => below 30
  -- Random bytes for all of it would take most of the time.
  let start ← bytes (min size 8) 256
  return start ++ ⟨.replicate (size - start.size) (← below 256).toUInt8⟩

abbrev Model := Std.TreeMap ByteArray ByteArray

/-! ## The same changes in a canister and in a native program -/

/-- What a loop finds from a key on, in either direction, against the map. -/
def someSteps {m : Type → Type} [Monad m] [Memory m] (tree : Nat) (model : Model) (key : ByteArray) (down : Bool) : m Bool := do
  let r : Range := if down then { root := tree, stop := some key, down } else { root := tree, start := key }
  let mut cursor ← r.begin
  let mut next := if down then model.getEntryLT? key else model.getEntryGE? key
  for _ in [0:4] do
    cursor ← r.next cursor
    if next != (if cursor.isEntry then some (cursor.key, cursor.value) else none) then return false
    let some (key, _) := next | return true
    next := if down then model.getEntryLT? key else model.getEntryGT? key
  return true

/-- Changes trees at random, and maps in the heap in the same way. The answer has the number of insertions that were refused, as there was not
enough memory, the maps, and what the next random numbers are made from. Or it says what is wrong. `growing` of 100 changes are insertions. -/
def changes {m : Type → Type} [Monad m] [Memory m] (rounds growing : Nat) (large : Bool) (trees : Array Nat) (models : Array Model)
    (random : UInt64) : m (Except String (Nat × Array Model × UInt64)) := do
  let mut random := random
  let mut models := models
  let mut refused := 0
  for round in [0:rounds] do
    let ((i, choice, key, again, other), s) :=
      (do return (← below trees.size, ← below 100, ← randomKey (maxKeySize m), ← below 3, ← below 100) : Random _).run random
    random := s
    let tree := trees[i]!
    let mut model := models[i]!
    models := models.set! i {}
    -- Often a key that is there.
    let key := if again == 0 && !model.isEmpty then ((model.getEntryGE? key).getD model.minEntry!).1 else key
    if choice < growing then
      let (value, s) := (randomValue (Memory.pageSize m) large).run random
      random := s
      match ← insert tree key value with
      | .keyTooLarge => return .error s!"round {round}: a key of {key.size} bytes was refused"
      | .noMemory => refused := refused + 1
      | .new =>
        if model.contains key then return .error s!"round {round}: a key was new, and was there"
        model := model.insert key value
      | .replaced =>
        if !model.contains key then return .error s!"round {round}: a key was replaced, and was not there"
        model := model.insert key value
    else if choice < 88 then
      if (← erase tree key) != model.contains key then return .error s!"round {round}: erase"
      model := model.erase key
    else if choice < 99 then
      if (← get? tree key) != model[key]? then return .error s!"round {round}: get?"
      if (← size tree) != model.size then return .error s!"round {round}: size"
      if !(← someSteps tree model key (other % 2 == 0)) then return .error s!"round {round}: a loop"
    else if other < 20 then
      clear tree
      model := {}
    models := models.set! i model
  return .ok (refused, models, random)

/-- A number for the contents of the pages that have been used, but for the first page of the directory. -/
def digest {m : Type → Type} [Monad m] [Memory m] : m UInt64 := do
  let mut all : UInt64 := 7
  for page in [0:← Memory.word (← Memory.locate (m := m) 0) 8] do
    if page != directory then all := mixHash all (hash (← Memory.read (← Memory.locate (m := m) page) 0 (Memory.pageSize m)))
  return all

end Shared.StableTrees

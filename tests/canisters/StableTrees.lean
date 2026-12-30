import IC
import Proofs.Model
import Shared.StableTrees
open IC IC.Stable Shared.StableTrees

/-! Trees and structures in stable memory that change at random in many messages, next to maps in the heap that should have the same entries. -/

stable state names : StableMap Nat String
stable state log : StableArray Nat
stable state follows : StableSet (String × Nat)

/-- The first pages of trees that are not in the directory. -/
state roots : Array Nat := #[]
state models : Array Model := #[]
state namesModel : Std.TreeMap Nat String := {}
state logModel : Array Nat := #[]
attribute [local instance] lexOrd in
state followsModel : Std.TreeSet (String × Nat) := {}

@[update] def setUp (count : Nat) : Update Unit := do
  for _ in [0:count] do
    let some tree ← treeCreate | fail "no tree"
    roots.modify (·.push tree)
    models.modify (·.push {})

/-- Changes the structures. -/
def changeStructures (choice n : Nat) : Update Unit := do
  match choice with
  | 0 | 1 =>
    -- Some are so large that they have pages of their own, for which there may be no memory.
    let text := if n % 8 == 0 then "".pushn '0' (64 * n) else toString (n * n)
    names.insert n text
    namesModel.modify (·.insert n text)
  | 2 =>
    names.erase n
    namesModel.modify (·.erase n)
  | 3 =>
    names.modify n (· ++ "!")
    namesModel.modify (·.modify n (· ++ "!"))
  | 4 =>
    log.push n
    logModel.modify (·.push n)
  | 5 =>
    if n % 3 == 0 then
      log.pop
      logModel.modify (·.pop)
    else
      let size ← log.size
      if 0 < size then
        log.set (n % size) n
        logModel.modify (·.set! (n % size) n)
  | 6 =>
    follows.insert (s!"user {n % 10}", n)
    followsModel.modify (·.insert (s!"user {n % 10}", n))
  | _ =>
    let user := s!"user {n % 10}"
    let (part, model) ← match n % 7 with
      | 0 => pure (follows.under user, ← followsModel.get)
      | 1 => pure (follows[(user, n)...(user, n + 500)], (← followsModel.get).filter fun k => n ≤ k.2 && k.2 < n + 500)
      | _ => pure (follows[(user, n)...=(user, n)], (← followsModel.get).filter (·.2 == n))
    let found := model.toArray.filter (·.1 == user)
    unless (← part.toArray) == found && (← part.count) == found.size && (← part.reverse.first?) == found.back? do trap "a part of the set"
    if n % 7 != 0 || n < 500 then
      part.clear
      followsModel.modify fun all => found.foldl (·.erase ·) all

/-- Random operations. Then the message ends as `ending` says: 0 as usual, 1 by a trap, 2 by `fail`, 3 by `reject`. The answer is how many
insertions were refused, since there is not enough memory. -/
@[update] def mixed (seed rounds : Nat) (large structures : Bool) (growing ending : Nat) : Update Nat := do
  let trees ← roots.get
  let mut random := seed.toUInt64
  let mut refused := 0
  -- The structures change in between.
  let parts := if structures then rounds / 10 else 1
  for _ in [0:parts] do
    let before ← models.modifyGet fun m => (m, #[])
    match ← (changes (rounds / parts) growing large trees before random : BaseIO _) with
    | .error why => trap why
    | .ok (n, after, next) =>
      models.set after
      refused := refused + n
      random := next
    if structures then
      let ((choice, n), next) := (do return (← below 8, ← below 2000) : Random _).run random
      random := next
      try changeStructures choice n catch e =>
        unless (toString e).contains "there is not enough stable memory" do throw e
        refused := refused + 1
  if ending == 1 then trap "in vain"
  if ending == 2 then fail "failed"
  if ending == 3 then reject "refused, and kept"
  return refused

/-- What is wrong, or nothing. -/
@[query] def verify : Query String := do
  let own ← roots.get
  let mut trees := own.push StableTree.directory
  for name in ["names", "log", "follows"] do
    let some bytes ← treeGet? StableTree.directory name.toUTF8 | return s!"`{name}` is not in the directory"
    match decodeCandid Entry bytes with
    | .ok entry => trees := trees.push entry.root
    | .error e => return s!"{e}"
  let (entries, c) ← (checkStore (m := BaseIO) trees).run {}
  let mut wrong := c.errors.toList.take 5
  for i in [0:own.size] do
    if entries[i]! != (← models.get)[i]!.toArray then wrong := s!"tree {i} has {entries[i]!.size} entries, and not {(← models.get)[i]!.size}" :: wrong
  if (← names.toArray) != (← namesModel.get).toArray || (← names.size) != (← namesModel.get).size then wrong := "the map" :: wrong
  if (← log.toArray) != (← logModel.get) || (← log.size) != (← logModel.get).size then wrong := "the array" :: wrong
  if (← follows.toArray) != (← followsModel.get).toArray then wrong := "the set" :: wrong
  return "\n".intercalate wrong

@[query] def digestOfPages : Query Nat := return (← (digest : BaseIO _)).toNat

/-- Entries of the trees, pages that were ever used, free ones, and all pages of the region. -/
@[query] def shape : Query (Args (Array Nat × Nat × Nat × Nat)) := do
  let store ← StableTree.Memory.locate (m := BaseIO) 0
  return args((← models.get).map (·.size), ← StableTree.Memory.word (m := BaseIO) store 8, ← StableTree.Memory.word (m := BaseIO) store 24,
    ← StableTree.Memory.size (m := BaseIO))

open StableTree in
/-- What is wrong with the functions that read and change the bytes of a page, or nothing: they have to do what the model does that the proofs are
about (tests/Proofs/Model.lean). This is the last page of stable memory, where reading a byte too many is an error. -/
def wrongInPage : BaseIO (Array String) := do
  let page ← Memory.locate ((← Memory.size) - 1)
  let wrong ← IO.mkRef (if page.toNat + 65536 == (← System.stableSize).toNat * 65536 then #[] else #["this is not the last page"])
  -- Runs something in the page, and in the model, whose page 0 has the same bytes. The answers and the bytes afterwards have to be the same.
  let both {α : Type} [BEq α] (what : String) (run : {m : Type → Type} → [Monad m] → [Memory m] → Page → m α) : BaseIO Unit := do
    let before ← Memory.read page 0 65536
    let answer ← run page
    let after ← Memory.read page 0 65536
    let model := (run 0 : StableTree.Model 65536 α) { size := 1, limit := 1, limit_le := by decide, page := fun _ i => before[i]!, moves := fun _ => 0 }
    unless model.any fun (a, s) => a == answer && Nat.all 65536 fun i _ => s.page 0 i == after[i]! do wrong.modify (·.push what)
  Memory.write page 0 ((bytes 65536 256).run 1).1 0 65536
  for i in [0:12] do
    both s!"a number of eight bytes, and {i} behind it" fun page => do
      Memory.setWord page (65528 - i) (2 ^ 64 / (i + 2))
      Memory.word page (65528 - i)
    both s!"a number of two bytes, and {i} behind it" fun page => do
      Memory.setShort page (65534 - i) (4321 * (i + 1))
      Memory.short page (65534 - i)
  both "a part of an array" fun page => do
    Memory.write page 65036 (← Memory.read page 7 600) 100 500
    Memory.read page 65035 501
  -- An empty value can be behind the last cell, which ends where stable memory does.
  both "no bytes at the end" fun page => Memory.read page 65536 0
  -- For each byte behind `target` the model goes through all that it has copied. So these places are near the end of the page.
  for (source, target, size) in [(64000, 64002, 1534), (64002, 64000, 1534), (63000, 64000, 1536), (64000, 63000, 1536), (64511, 64512, 1024),
      (64511, 64510, 1025), (9, 5000, 0)] do
    both s!"{size} bytes from {source} to {target}" (Memory.move · source target size)
  -- Two keys that begin with the same bytes. One of them is at the end of the page.
  for size in [0, 1, 19, 20, 21, 84, 85, 300, 8192] do
    let key ← Memory.read page 0 size
    let cell := entryCell key .empty false
    Memory.write page (65536 - cell.size) cell 0 cell.size
    Memory.setShort page 16 (65536 - cell.size)
    let changed (i : Nat) := if h : i < key.size then [key.set i (key[i] + 1), key.set i (key[i] - 1)] else []
    for other in [key, key.push 0, key.extract 0 (size - 1)] ++ changed (size - 1) ++ changed (size / 2) do
      both s!"a key of {size} bytes and one of {other.size}" (Memory.compareKey · 16 other)
  -- A loop has to notice that its tree has changed, whatever the number of that is.
  for root in [0, 63, 64, 199] do
    both s!"changes of the tree {root}" fun _ => do
      let before ← (List.range 200).mapM Memory.moves
      Memory.moved root
      return (← (List.range 200).mapM Memory.moves).zipWith (· - ·) before
  wrong.get

/-- This is a query, so what it writes is gone afterwards. -/
@[query] def pageFunctions : Query (Array String) := do wrongInPage

open StableTree in
/-- The pages that are not where the region has them, also if it had 1000 more. This is a query, too. -/
@[query] def misplaced : Query (Array Nat) := do
  let writeNumbers : BaseIO Nat := do
    discard <| Memory.grow 1000
    let size ← Memory.size
    for n in [0:size] do Memory.setWord (← Memory.locate n) 0 (n + 1)
    return size
  let size ← writeNumbers
  let mut wrong := #[]
  for n in [0:size] do
    if (← storeRegion.read (n * 65536) 8) != pushWord .empty (n + 1) then wrong := wrong.push n
  return wrong

/-- Another region takes parts of stable memory between those of the store, or all that are left. It is the last one that a canister has for
itself. -/
@[update] def take (pages : Nat) : Update Bool := do
  unless ← (region 252).grow pages do return false
  (region 252).write 0 "no page of the store".toUTF8
  return true

/-- Goes through the map, and waits at each entry, while others change it. Each step has to give what is next at that time. -/
@[update] def slowLoop (down : Bool) : Update Nat := do
  let next (last : Option Nat) : Read (Option (Nat × String)) := do
    let model ← namesModel.get
    return match last with
      | none => if down then model.maxEntry? else model.minEntry?
      | some last => if down then model.getEntryLT? last else model.getEntryGT? last
  let mut last := none
  let mut steps := 0
  for (k, v) in (if down then names.reverse else names.reverse.reverse) do
    if (← next last) != some (k, v) then fail s!"{k} came after {last}"
    last := some k
    steps := steps + 1
    discard <| await Management.rawRand
  if (← next last).isSome then fail s!"the loop ended at {last}"
  return steps

/-- A few changes of the map while a loop waits. -/
@[update] def nudge (seed count : Nat) : Update Unit := do
  for i in [0:count] do
    let x := (mixHash seed.toUInt64 i.toUInt64).toNat
    changeStructures (x % 4) (x / 4 % 200)

/-- The pages of the store that are not free. -/
def pagesInUse : BaseIO Nat := do
  let store ← StableTree.Memory.locate 0
  return (← StableTree.Memory.word store 8) - (← StableTree.Memory.word store 24)

/-- Names of the same length in ascending order, until they fill a page, and then `count` others. Each of these is behind all names in that page,
and before the one that has come last. The answer is how many pages they take. -/
@[update] def nearerAndNearer (count : Nat) : Update Nat := do
  let add (number i : Nat) : Update Unit := do
    let name := toString number ++ "".pushn 'a' i ++ "".pushn 'b' (count - i)
    follows.insert (name, 0)
    followsModel.modify (·.insert (name, 0))
  let empty ← pagesInUse
  let mut number := 1000
  while (← pagesInUse) == empty do
    number := number + 1
    add number count
  -- The last one has a page of its own then.
  let full ← pagesInUse
  for i in [0:count] do add (number - 1) i
  return (← pagesInUse) - full

/-- Pushes numbers until they need another page. Then the last one is popped and pushed again, `rounds` times. The answer is how many instructions
each time takes. -/
@[update] def lastComesAndGoes (rounds : Nat) : Update Nat := do
  let pages ← pagesInUse
  let mut last := 0
  while (← pagesInUse) == pages do
    last := last + 1
    log.push last
    logModel.modify (·.push last)
  let before ← instructionCounter
  for _ in [0:rounds] do
    log.pop
    log.push last
  return ((← instructionCounter) - before) / rounds

/-- A key that is too large is an error, and changes nothing, also if the error is caught. -/
@[update] def tooLarge (size : Nat) : Update String := do
  try
    follows.insert ("".pushn 'x' size, 0)
    return "accepted"
  catch e => return toString e

export_canister

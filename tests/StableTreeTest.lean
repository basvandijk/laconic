/-
Trees in pages (IC/StableTree), compared with `Std.TreeMap` by long random sequences of all operations. Pages of 256 bytes give
trees of six levels, and those of a canister have 65536. In the folder `tests`:

    lake exe stable-tree-test PAGE-SIZE SEED ROUNDS

Then 25 * ROUNDS entries come and go in orders that matter in canisters, and the test says how full the pages are. At the end they come in
orders that are as bad for a tree as possible.

    lake exe stable-tree-test digest SEED MESSAGES ROUNDS

does what the canister `StableTrees` does in so many messages, and prints a number for the contents of all pages. `Tests/PocketIC/StableTrees.lean` compares
the two.
-/
import Shared.StableTrees

open IC IC.StableTree
open Shared.StableTrees

/-! ## Memory for a test -/

/-- Pages, and a limit for their number. -/
structure World where
  pages : IO.Ref (Array ByteArray)
  limit : IO.Ref Nat
  moves : IO.Ref (Array Nat)
  random : IO.Ref UInt64
  /-- How many bytes have been written. -/
  written : IO.Ref Nat
  /-- What is in a new page. The system gives pages with zeros, but nothing must depend on that. -/
  fresh : UInt8 := 7

/-- What runs with pages of `size` bytes. -/
def Test (_size : Nat) (α : Type) := ReaderT World BaseIO α

variable {S : Nat}

instance : Monad (Test S) := inferInstanceAs (Monad (ReaderT World BaseIO))
instance : MonadReaderOf World (Test S) := inferInstanceAs (MonadReaderOf World (ReaderT World BaseIO))
instance : MonadLift BaseIO (Test S) := inferInstanceAs (MonadLift BaseIO (ReaderT World BaseIO))
instance [Inhabited α] : Inhabited (Test S α) := ⟨pure default⟩
instance : MonadLift Random (Test S) := ⟨fun x => do (← read).random.modifyGet x.run⟩
def Test.run (x : Test S α) (w : World) : BaseIO α := ReaderT.run x w

/-- Ends the test. -/
def die [Inhabited α] (message : String) : BaseIO α := do
  let _ ← (IO.eprintln s!"FAILED: {message.take 3000}").toBaseIO
  match ← (IO.Process.exit 1 : IO α).toBaseIO with
  | .ok a => return a
  | .error _ => return default

def say (message : String) : BaseIO Unit := discard <| (IO.println message).toBaseIO

/-- The number of a page. Only what `locate` says is one, and `n` bytes have to be in it. -/
def numberOf (pageSize : Nat) (page : Page) (offset n : Nat) : Test pageSize Nat := do
  let page := page.toNat
  if page % 3 != 1 || page / 3 ≥ (← (← read).pages.get).size then die s!"{page} is no page"
  if offset + n > pageSize then die s!"{n} bytes at {offset} go beyond the page {page / 3}"
  return page / 3

instance (pageSize : Nat) : Memory (Test pageSize) where
  pageSize := pageSize
  size := do return (← (← read).pages.get).size
  grow n := do
    let w ← read
    if (← w.pages.get).size + n > (← w.limit.get) then return false
    for _ in [0:n] do w.pages.modify (·.push ⟨.replicate pageSize w.fresh⟩)
    return true
  locate number := do
    if number ≥ (← (← read).pages.get).size then die s!"there is no page {number}"
    return (3 * number + 1).toUInt64
  short page offset := do
    let bytes := (← (← read).pages.get)[← numberOf pageSize page offset 2]!
    return bytes[offset]!.toNat + 256 * bytes[offset + 1]!.toNat
  setShort page offset n := do
    if n ≥ 65536 then die s!"{n} has more than two bytes"
    let number ← numberOf pageSize page offset 2
    (← read).pages.modify (·.modify number fun bytes => (bytes.set! offset n.toUInt8).set! (offset + 1) (n / 256).toUInt8)
  word page offset := do
    let bytes := (← (← read).pages.get)[← numberOf pageSize page offset 8]!
    return (List.range 8).foldl (fun n i => n + bytes[offset + i]!.toNat * 256 ^ i) 0
  setWord page offset n := do
    if n ≥ 2 ^ 64 then die s!"{n} has more than eight bytes"
    let number ← numberOf pageSize page offset 8
    (← read).pages.modify (·.modify number fun bytes => (List.range 8).foldl (fun bytes i => bytes.set! (offset + i) (n / 256 ^ i).toUInt8) bytes)
  read page offset n := do
    let number ← numberOf pageSize page offset n
    return (← (← read).pages.get)[number]!.extract offset (offset + n)
  write page offset data start n := do
    if start + n > data.size then die "there are not so many bytes to write"
    let number ← numberOf pageSize page offset n
    (← read).written.modify (· + n)
    (← read).pages.modify (·.modify number (data.copySlice start · offset n))
  move page source target n := do
    let _ ← numberOf pageSize page source n
    let number ← numberOf pageSize page target n
    (← read).pages.modify (·.modify number fun bytes => (bytes.extract source (source + n)).copySlice 0 bytes target n)
  compareKey page slot key := do
    let bytes := (← (← read).pages.get)[← numberOf pageSize page slot 2]!
    let cell := bytes[slot]!.toNat + 256 * bytes[slot + 1]!.toNat
    let _ ← numberOf pageSize page cell 4
    let size := bytes[cell]!.toNat + 256 * bytes[cell + 1]!.toNat
    let _ ← numberOf pageSize page cell (4 + size)
    return compare (bytes.extract (cell + 4) (cell + 4 + size)) key
  moves root := return (← (← read).moves.get)[root % 256]!
  moved root := do (← read).moves.modify (·.modify (root % 256) (· + 1))

/-! ## Comparisons with `Std.TreeMap` -/

/-- How many pages can still be taken, if those of dropped trees do not count. -/
def left : Test S Nat := do
  let w ← read
  return (← available) + (max (← w.limit.get) (← w.pages.get).size - (← w.pages.get).size)

/-- May an insertion be refused because there is not enough memory? -/
def mayRefuse (root : Nat) (key value : ByteArray) : Test S Bool := do
  let level ← Memory.short (← Memory.locate root) 0
  return (← left) ≤ level + 2 + if isTooLarge (Test S) key.size value.size then piecesOf (Test S) value.size else 0

def expect [BEq α] [ToString α] (what : String) (is should : α) : Test S Unit := do
  if is != should then die s!"{what}: {is} instead of {should}"

def same (a b : Array (ByteArray × ByteArray)) : Bool := a.size == b.size && (a.zip b).all fun (x, y) => x.1 == y.1 && x.2 == y.2

/-- What a range has, in its order. -/
partial def entriesOf (r : Range) (limit : Nat) : Test S (Array (ByteArray × ByteArray)) := do go (← r.begin) #[]
where
  go (c : Cursor) (out : Array (ByteArray × ByteArray)) : Test S (Array (ByteArray × ByteArray)) := do
    if out.size ≥ limit then return out
    let c ← r.next c
    if c.isEntry then go c (out.push (c.key, c.value)) else return out

def randomStart : Test S ByteArray := do if (← below 4) == 0 then return .empty else randomKey (maxKeySize (Test S))
def randomStop : Test S (Option ByteArray) := do if (← below 4) == 0 then return none else some <$> randomKey (maxKeySize (Test S))

def Within (start : ByteArray) (stop : Option ByteArray) (key : ByteArray) : Bool := compare key start != .lt && stop.all (compare key · == .lt)

/-- A loop whose body changes the tree, compared with what is said about it. -/
partial def changingLoop (root : Nat) (model : Model) (down : Bool) : Test S Model := do
  let r : Range := { root, start := ← randomStart, stop := ← randomStop, down }
  let rec go (c : Cursor) (last? : Option ByteArray) (model : Model) (steps : Nat) : Test S Model := do
    if steps == 0 then return model
    -- The first one behind the last key, of those that there are now.
    let isAhead (key : ByteArray) : Bool := Within r.start r.stop key && last?.all fun last => compare key last == if down then .lt else .gt
    let next? := if down then model.toArray.findRev? (isAhead ·.1) else model.toArray.find? (isAhead ·.1)
    let c ← r.next c
    match (if c.isEntry then some (c.key, c.value) else none), next? with
    | none, none => return model
    | some (k, v), some (k', v') =>
      expect "a step of a loop" (k, v) (k', v')
      let mut model := model
      for _ in [0:← below 3] do
        let key ← match ← below 4 with
          | 0 | 1 => pure k
          | 2 => pure ((k.push 0).extract 0 (maxKeySize (Test S)))
          | _ => randomKey (maxKeySize (Test S))
        if (← below 3) == 0 then
          discard <| erase root key
          model := model.erase key
        else
          let value ← if (← below 2) == 0 && model.contains key then pure ⟨.replicate model[key]!.size 77⟩ else randomValue S false
          match ← insert root key value with
          | .noMemory => pure ()
          | .keyTooLarge => die "a key was refused"
          | _ => model := model.insert key value
      go c (some k) model (steps - 1)
    | is, should => die s!"a loop: {is.map (·.1)} instead of {should.map (·.1)}"
  go (← r.begin) none model 60

/-! ## The test -/

/-- The first entry of a range. -/
def firstOf (r : Range) : Test S (Option (ByteArray × ByteArray)) := return (← entriesOf r 1)[0]?

def rounds (count checkEvery : Nat) (trees : Array Nat) (models : Array Model) : Test S (Array Nat × Array Model) := do
  let mut trees := trees
  let mut models := models
  let world ← read
  let mut refused := 0
  let mut most := 0
  for round in [0:count] do
    -- Times in which the trees grow, and times in which they shrink.
    let growing := (round / 4000) % 5 < 3
    let i := 1 + (← below (trees.size - 1))
    let root := trees[i]!
    let model := models[i]!
    models := models.set! i {}
    let key ← randomKey (maxKeySize (Test S))
    let mut model := model
    match ← below 100 with
    | 0 =>
      expect "first" (← firstOf { root }) model.minEntry?
      expect "last" (← firstOf { root, down := true }) model.maxEntry?
    | 1 => expect "GE" (← firstOf { root, start := key }) (model.getEntryGE? key)
    | 2 => expect "GT" (← firstOf { root, start := key.push 0 }) (model.getEntryGT? key)
    | 3 => expect "LT" (← firstOf { root, stop := some key, down := true }) (model.getEntryLT? key)
    | 4 => expect "LE" (← firstOf { root, stop := some (key.push 0), down := true }) (model.getEntryLE? key)
    | 5 =>
      if (← below 10) == 0 then
        let start ← randomStart
        let stop ← randomStop
        let should := model.toArray.filter fun (k, _) => Within start stop k
        expect "a range" (same (← entriesOf { root, start, stop } 1000000) should) true
        expect "a range down" (same (← entriesOf { root, start, stop, down := true } 1000000) should.reverse) true
    | 6 => if (← below 20) == 0 then model ← changingLoop root model ((← below 2) == 0)
    | 7 =>
      if (← below 60) == 0 then
        match ← below 4 with
        | 0 | 1 =>
          clear root
          model := {}
        | 2 =>
          -- Another tree takes its place.
          drop root
          model := {}
          -- `drop` has made pages free, so there is one now.
          world.limit.modify (· + 200)
          let some new ← create | die "no page for a tree"
          trees := trees.set! i new
        | _ => pure ()
    | 8 | 9 | 10 | 11 | 12 | 13 | 14 =>
      expect "get" (← get? root key) model[key]?
      expect "contains" (← contains root key) (model.contains key)
      expect "size" (← size root) model.size
    | 15 =>
      -- Memory becomes scarce, or plentiful.
      let size := (← world.pages.get).size
      world.limit.set (if (← below 3) == 0 then size else size + 500)
    | p =>
      -- One of many lists gets entries at its end, or a few entries change.
      let list := (← bytes 3 4) ++ (← bytes 1 2)
      let isList := p < 30
      let lots ← below (if growing then 40 else 10)
      for _ in [0:lots] do
        let isInsertion := (← below 100) < (if growing then 80 else 30)
        let key ←
          if isList && isInsertion then
            let next := match model.getEntryLT? (list.push 255) with
              | some (k, _) => if k.size == 8 && k.extract 0 4 == list then (k.extract 4 8).foldl (fun n b => 256 * n + b.toNat) 0 + 1 else 0
              | none => 0
            pure (list ++ bigEndian next 4)
          else if isList then pure ((model.getEntryGE? list).getD (list, list)).1
          -- Often a key that is there.
          else if (← below 4) == 0 && !model.isEmpty then pure ((model.getEntryGE? (← randomKey (maxKeySize (Test S)))).getD model.minEntry!).1
          else randomKey (maxKeySize (Test S))
        if isInsertion then
          let value ← randomValue S (!isList)
          let may ← mayRefuse root key value
          match ← insert root key value with
          | .keyTooLarge => die s!"a key of {key.size} bytes was refused"
          | .noMemory =>
            refused := refused + 1
            unless may do die s!"round {round}: a value of {value.size} bytes was refused, and there are {← left} pages"
            expect "the entry that was refused" (← get? root key) model[key]?
          | .new =>
            expect "insert said new" (model.contains key) false
            model := model.insert key value
          | .replaced =>
            expect "insert said replaced" (model.contains key) true
            model := model.insert key value
        else
          expect "erase" (← erase root key) (model.contains key)
          model := model.erase key
    most := max most model.size
    models := models.set! i model
    if round % checkEvery == 0 || round + 1 == count then
      let (entries, c) ← (checkStore trees).run {}
      unless c.errors.isEmpty do die s!"after round {round}: {c.errors}"
      for k in [0:trees.size] do expect s!"tree {k} after round {round}" (same entries[k]! models[k]!.toArray) true
      if round % (checkEvery * 20) == 0 || round + 1 == count then
        say s!"round {round}: {models.map (·.size)} entries, {c.leaves} leaves {c.fill * 100 / (max 1 c.leaves * (S - 16))} % full, {c.empty} of them empty, {c.inner} inner, {c.seen.size} pages of {(← world.pages.get).size}, {refused} refused"
  say s!"done: at most {most} entries in a tree"
  return (trees, models)

/-- The trees of a new store. The first one is its directory. -/
def newTrees (n : Nat) : Test S (Array Nat) := do
  let .ok _ ← openStore | die "no store"
  let mut trees := #[directory]
  for _ in [0:n] do
    let some tree ← create | die "no tree"
    trees := trees.push tree
  return trees

/-- When memory is full, an insertion changes nothing, and all that takes entries away still works: also one tree after
another. Then there is as much room as before. -/
def fullMemory : Test S Unit := do
  (← read).limit.set 128
  let trees ← newTrees 5
  let check (what : String) : Test S (Array Nat) := do
    let (entries, c) ← (checkStore trees).run {}
    unless c.errors.isEmpty do die s!"{what}: {c.errors}"
    return entries.map (·.size)
  let mixed (i : Nat) := bigEndian (mixHash 7 i.toUInt64).toNat 4
  let value (i : Nat) : ByteArray := ⟨.replicate (if i % 50 == 0 then 3 * S else i * 37 % (S / 3)) i.toUInt8⟩
  let mut counts := #[]
  for round in [0:4] do
    let mut n := 0
    repeat
      match ← insert trees[1 + n % 5]! (mixed n) (value n) with
      | .new => n := n + 1
      | _ => break
    counts := counts.push n
    if (← contains trees[1 + n % 5]! (mixed n)) then die "an insertion was refused, and its key is there"
    -- An entry can go, and another value of the same size can come, also when nothing else has room.
    for i in [0:n] do
      if i % 7 == round then
        let tree := trees[1 + i % 5]!
        if (value i).size < S / 3 then
          let .replaced ← insert tree (mixed i) ⟨.replicate (value i).size 9⟩ | die s!"entry {i} cannot get another value of this size"
          let .replaced ← insert tree (mixed i) (value i) | die s!"entry {i} cannot get its value again"
        unless (← get? tree (mixed i)) == some (value i) do die s!"entry {i} of full memory is lost"
    let sizes ← check "full memory"
    if sizes.sum != n then die s!"{sizes} entries in full memory, and not {n}"
    if round % 2 == 0 then
      for tree in trees do clear tree
    else
      for i in [0:n] do unless (← erase trees[1 + i % 5]! (mixed i)) do die s!"entry {i} of full memory is lost"
    if (← check "full memory, and then nothing") != #[0, 0, 0, 0, 0, 0] then die "entries that should be gone"
  if counts.any (· * 50 < counts[0]! * 49) then die s!"less and less fits into memory: {counts}"
  say s!"full memory: {counts} entries"

/-- What `openStore` says to memory that it cannot use, and that it leaves this alone. -/
def otherContents : Test S Unit := do
  let isError (what : String) : Test S Unit := do
    let before ← (← read).pages.get
    match ← openStore with
    | .ok _ => die s!"a store was opened in {what}"
    | .error _ => unless (← (← read).pages.get) == before do die s!"{what} was changed"
  let .ok _ ← openStore | die "no store"
  let .ok _ ← openStore | die "the store cannot be opened again"
  let store ← Memory.locate 0
  let w ← Memory.word store 0
  Memory.setWord store 0 (w + 0x100000000)
  isError "a later version"
  Memory.setWord store 0 (w + 0x10000000000)
  isError "a store with other pages"
  Memory.setWord store 0 1
  isError "something else"

/-- Keys that are too large. -/
def largeKeys : Test S Unit := do
  let trees ← newTrees 1
  let most := maxKeySize (Test S)
  for size in [most + 1, 2 * most, 70000] do
    let key : ByteArray := ⟨.replicate size 120⟩
    let .keyTooLarge ← insert trees[1]! key .empty | die s!"a key of {size} bytes was accepted"
    if (← contains trees[1]! key) || (← erase trees[1]! key) then die "there is a key that is too large"

/-- Keys in groups that differ at their beginning, and within a group only at their end. So the keys above the leaves are short and long
in turn, which matters when pages above the leaves are divided and joined. -/
def groups (count : Nat) : Test S Unit := do
  (← read).limit.set 1000000
  let trees ← newTrees 1
  let root := trees[1]!
  let mut model : Model := {}
  for round in [0:count] do
    let group ← below 600
    let size ← below 4
    let key := bigEndian group 2 ++ ⟨.replicate (maxKeySize (Test S) - 3 - size) 7⟩ ++ (← bytes 1 256)
    -- First they become more, and then fewer.
    if (← below 100) < (if 8 * round < 5 * count then 75 else 30) then
      let .new ← insert root key .empty | if model.contains key then continue else die "an insertion"
      model := model.insert key .empty
    else
      let key := ((model.getEntryGE? key).getD (key, .empty)).1
      expect "erase" (← erase root key) (model.contains key)
      model := model.erase key
    if round % (1 + count / 50) == 0 || round + 1 == count then
      let (entries, c) ← (checkStore trees).run {}
      unless c.errors.isEmpty do die s!"groups, round {round}: {c.errors.toList.take 5}"
      if entries[1]! != model.toArray then die s!"groups, round {round}: other entries"
  say s!"groups: {model.size} entries"

/-- Orders in which entries come and go in canisters, and how full the leaves are then, in percent. -/
def orders (n : Nat) : Test S Unit := do
  (← read).limit.set 1000000
  let trees ← newTrees 1
  let root := trees[1]!
  let put (key : ByteArray) (size := 8) : Test S Unit := discard <| insert root key ⟨.replicate size 1⟩
  let gone (key : ByteArray) : Test S Unit := discard <| erase root key
  let measured (what : String) (least : Nat) (stays := false) : Test S Unit := do
    let (entries, c) ← (checkStore trees).run {}
    unless c.errors.isEmpty do die s!"{what}: {c.errors}"
    let (_, c) ← (checkTree root).run {}
    let percent (leaves : Nat) := c.fill * 100 / (max 1 leaves * (S - 16))
    say s!"{what}: {entries[1]!.size} entries, {c.leaves} leaves {percent c.leaves} % full, {c.empty} empty, {c.inner} inner"
    -- With few entries in a page this says little. The leaves at both ends can have less than the others.
    if S ≥ 4096 && c.leaves > 2 && percent (c.leaves - 2) < least then die s!"{what}: the leaves are only {percent c.leaves} % full"
    unless stays do clear root
  for i in [0:n] do put (bigEndian i 8)
  measured "ascending" 90
  put ⟨.replicate 9 255⟩
  for i in [0:n] do put (bigEndian i 8)
  measured "ascending, and one entry behind them" 45
  put .empty
  for i in [0:n] do put (bigEndian (n - i) 8)
  measured "descending, and one entry before them" 45
  for lists in [10, 100, 1000] do
    for i in [0:n] do put (bigEndian (i % lists) 4 ++ bigEndian (i / lists) 4)
    measured s!"{lists} lists that grow in turn" 45
    for i in [0:n] do put (bigEndian (i % lists) 4 ++ bigEndian (n - i / lists) 4)
    measured s!"{lists} lists that grow in turn, the newest first" 45
  -- Lists that take six pages each.
  let size := max 16 (S / 400) - 14
  for lists in [2, 3, 10] do
    for down in [false, true] do
      let each := 6 * (S - 16) / (size + 14)
      for i in [0:lists * each] do put (bigEndian (i % lists) 4 ++ bigEndian (if down then each - i / lists else i / lists) 4) size
      measured s!"{lists} lists of six pages{if down then ", the newest first" else ""}" 85
  -- A queue, and windows.
  for i in [0:3 * n] do
    put (bigEndian i 8)
    if i ≥ n then gone (bigEndian (i - n) 8)
  measured "a queue" 90
  for i in [0:3 * n] do
    put (bigEndian (i % 100) 4 ++ bigEndian (i / 100) 4)
    if i ≥ n then gone (bigEndian ((i - n) % 100) 4 ++ bigEndian ((i - n) / 100) 4)
  measured "100 queues" 40
  let key (i : Nat) := bigEndian (mixHash 7 i.toUInt64).toNat 8
  -- Full pages in which entries come and go, or their values get larger and smaller. A page must not be made anew each time for a few bytes.
  for (what, changesKeys) in [("entries come and go", true), ("values larger and smaller", false)] do
    for i in [0:n] do put (bigEndian (4 * i) 8)
    (← read).written.set 0
    let mut turns := Array.replicate n 0
    for i in [0:2 * n] do
      let j := (mixHash 9 i.toUInt64).toNat % n
      let turn := turns[j]!
      turns := turns.set! j (turn + 1)
      if changesKeys then
        gone (bigEndian (4 * j + turn % 4) 8)
        put (bigEndian (4 * j + (turn + 1) % 4) 8)
      else put (bigEndian (4 * j) 8) (if turn % 2 = 0 then 9 else 8)
    let mean := (← (← read).written.get) / (2 * n)
    say s!"{what}: {mean} bytes written each time"
    if S ≥ 1024 && mean > S / 16 + 200 then die s!"{what}: too many bytes are written"
    measured what 40
  -- Random keys, of which some go, and values that get smaller. The pages that are side by side are checked.
  for i in [0:n] do put (key i)
  measured "random" 45 true
  for part in [1:10] do
    for i in [n * (part - 1) / 10:n * part / 10] do gone (key i)
    measured s!"{part}0 % of them erased" 32 true
  clear root
  for i in [0:n / 4] do put (key i) 100
  measured "random with values of 100 bytes" 45 true
  for size in [60, 30, 10, 0] do
    for i in [0:n / 4] do put (key i) size
    measured s!"each value has {size} bytes now" 32 true
  clear root
  measured "nothing" 0

/-- What somebody could do who chooses the keys and the sizes of the values: fill the memory with leaves that have little in them, or have whole pages
written for each small change. -/
def badOrders : Test S Unit := do
  (← read).limit.set 1000000
  let trees ← newTrees 1
  let root := trees[1]!
  let room := S - 16
  let small := max 16 (S / 400)
  -- So many small entries fill a leaf.
  let many := room / small
  -- An entry gets a value so that it takes so many bytes of its leaf, or at least what it has to.
  let put (key : ByteArray) (bytes := small) : Test S Unit := do
    if let .noMemory ← insert root key ⟨.replicate (bytes - 6 - key.size) 1⟩ then die "no memory"
  let gone (key : ByteArray) : Test S Unit := do unless ← erase root key do die "an entry is lost"
  -- There may be three times as many leaves as the entries fill, and one more below each page. The worst that is known is six times as many pages in all.
  let fewLeaves (what : String) : Test S Unit := do
    let (_, c) ← (checkStore trees).run {}
    unless c.errors.isEmpty do die s!"{what}: {c.errors.toList.take 3}"
    let (_, c) ← (checkTree root).run {}
    say s!"{what}: {c.leaves} leaves for what fills {(c.fill + room - 1) / room}, {c.inner} inner"
    if room * c.leaves > 3 * c.fill + room * (c.inner + 1) then die s!"{what}: too many leaves"
    if room * (c.leaves + c.inner) > 6 * c.fill + 2 * room then die s!"{what}: too many pages"
    clear root
  let written (changes : Test S Unit) : Test S Nat := do
    (← read).written.set 0
    changes
    return (← (← read).written.get) / S
  -- With few entries in a page this says little.
  let fewWritten (what : String) (pages most : Nat) : Test S Unit := do
    if S ≥ 4096 then
      say s!"{what}: {pages} pages written"
      if pages > most then die s!"{what}: too many bytes are written"
  let what := "nearer and nearer to the last key of a full leaf"
  for i in [0:many] do put (bigEndian i 4)
  fewWritten what (← written do for i in [0:200] do put ((bigEndian (many - 1) 4).push (200 - i).toUInt8)) 5
  fewLeaves what
  let what := "nearer and nearer to the first key of a full leaf"
  let first : ByteArray := ⟨.replicate (min 200 (maxKeySize (Test S))) 2⟩
  put first
  for i in [0:many] do put (bigEndian (3 * 256 ^ 3 + i) 4)
  for i in [0:first.size] do put ((first.extract 0 i).push 1)
  fewLeaves what
  for i in [0:40] do put (bigEndian i 4) (room * 2 / 5)
  for i in [0:40] do put (bigEndian i 4) (2 * room)
  fewLeaves "values that get too large for a leaf"
  -- Two pages above the leaves are joined, for which five cells with these long keys are few enough. The last leaf of one and the first one of the other
  -- have little in them then, and the entry that goes last is far away from them.
  let long (i : Nat) : ByteArray := ⟨.replicate ((3 * room / 4 - S / 8 - 14) / 5 - 18) 7⟩ ++ bigEndian i 4
  for i in [0:40] do put (long i) (room * 45 / 100)
  for i in [6, 7, 8, 9, 0, 1, 2, 14, 15, 12, 10, 3] do gone (long i)
  fewLeaves "leaves that come together"
  -- The last entry takes half a page, and those before it nearly as much. New ones come near the first one of their leaf.
  let what := "small entries before a large one"
  for i in [0:many / 2] do put (bigEndian (4096 * i) 4)
  put (bigEndian (4096 * many) 4) (room / 2)
  let pages ← written do
    put (bigEndian 1 4)
    for i in [1:many / 4] do
      put (bigEndian (4096 + 2 * i + 1) 4)
      put (bigEndian (4096 + 2 * i) 4)
  fewWritten what pages 5
  fewLeaves what
  -- With leaves of all sizes, and with less and less free room in one piece.
  let mut most := 0
  for n in [many * 7 / 8:many + 2] do
    for i in [0:n] do put (bigEndian i 4)
    let turns : Test S Unit := do
      for _ in [0:many / 4] do
        gone (bigEndian (n - 1) 4)
        put (bigEndian (n - 1) 4)
    turns
    most := max most (← written turns)
    clear root
  fewWritten "the last entry of a leaf that is nearly full comes and goes" most 5
  -- They come into the first leaf, where there is only room for one of them.
  for i in [1:many] do put (bigEndian (4096 * i) 4)
  let what := "two entries before the last one of a leaf, again and again"
  let pages ← written do
    let mut last := 0
    let mut next := 0
    for _ in [0:many / 2] do
      let mut p ← Memory.locate root
      for _ in [0:← Memory.short p 0] do p ← Memory.locate (← childAt p 0)
      let key := (← keyAt p ((← Memory.short p 2) - 1)).foldl (fun n b => 256 * n + b.toNat) 0
      if key != last then next := key
      last := key
      put (bigEndian (next - 2) 4)
      put (bigEndian (next - 1) 4)
      next := next - 2
  fewWritten what pages 20
  fewLeaves what
  -- Of the longest keys few fit into a page above the leaves. In each group three entries stay, which take three quarters of a page together, and two go, in
  -- every other group first. The leaves between them stay empty.
  if S = 65536 then
    let key (group i : Nat) := bigEndian group 2 ++ ⟨.replicate (maxKeySize (Test S) - 5) 7⟩ ++ bigEndian i 1
    for group in [0:60] do
      for (i, size) in [(5, 24565), (6, 18544), (23, 20911), (0, 0), (5, 16945), (16, 3679)] do
        let key := key group i
        put key (6 + key.size + size)
    for i in [0:60] do
      let group := if i < 30 then 2 * i else 2 * i - 59
      gone (key group 5)
      gone (key group 6)
    fewLeaves "groups of entries with the longest keys"

/-- The canister has three structures in its directory before the trees. -/
def digestAfter (seed messages count : Nat) : Test 65536 UInt64 := do
  let trees := (← newTrees 6).toSubarray 4 |>.toArray
  let mut models : Array Model := trees.map fun _ => {}
  for i in [0:messages] do
    match ← changes count (if i % 20 < 12 then 60 else 35) true trees models (seed * 100000 + i).toUInt64 with
    | .error why => die s!"message {i}: {why}"
    | .ok (_, after, _) => models := after
  digest

def main (args : List String) : IO UInt32 := do
  if let ["digest", seed, messages, count] := args then
    let world : World := {
      pages := ← IO.mkRef #[], limit := ← IO.mkRef 1000000, moves := ← IO.mkRef (.replicate 256 0), random := ← IO.mkRef 1, written := ← IO.mkRef 0
      fresh := 0 }
    IO.println (← (digestAfter seed.toNat! messages.toNat! count.toNat!).run world)
    return 0
  let size :: seed :: count :: rest := args.map (·.toNat!) | throw <| .userError "PAGE-SIZE SEED ROUNDS [CHECK-EVERY]"
  let start := seed.toUInt64 * 0x9E3779B97F4A7C15 + 1
  let new (limit : Nat) : IO World :=
    return { pages := ← IO.mkRef #[], limit := ← IO.mkRef limit, moves := ← IO.mkRef (.replicate 256 0), random := ← IO.mkRef start, written := ← IO.mkRef 0 }
  (otherContents : Test size Unit).run (← new 1000)
  (fullMemory : Test size Unit).run (← new 1000)
  (largeKeys : Test size Unit).run (← new 1000)
  -- Without any memory there is no store.
  if let .ok _ ← (openStore : Test size _).run (← new 0) then throw <| .userError "a store without memory"
  (groups (4 * count) : Test size Unit).run (← new 1000)
  let test : Test size Unit := do
    let trees ← newTrees 4
    discard <| rounds count (rest.headD (min 500 (1 + count / 30))) trees (trees.map fun _ => {})
  test.run (← new 1000)
  (orders (25 * count) : Test size Unit).run (← new 1000)
  (badOrders : Test size Unit).run (← new 1000)
  return 0

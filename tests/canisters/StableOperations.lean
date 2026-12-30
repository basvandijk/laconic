import IC
open IC

/-! Every operation of maps, sets and arrays in stable memory, against the same ones of the standard library. -/

attribute [local instance] lexOrd

/-- A user and a number: `under` finds the entries of one user. -/
abbrev Key := String × Nat
abbrev Model := Std.TreeMap Key Nat

stable state map : StableMap Key Nat
stable state texts : StableMap String (Array Nat)
stable state set : StableSet Key
stable state words : StableSet String
stable state array : StableArray String
/-- A message, and the answers to it. -/
structure Message where
  text : String
  answers : Array Message
  deriving CandidType
stable state threads : StableMap String Message
stable state drafts : StableArray Message
/-- No version of this canister has had it. -/
former stable state gone : StableMap Nat Nat

def check (what : String) (is should : α) [BEq α] [Repr α] : Update Unit := do
  if is != should then fail s!"{what}: {repr is} instead of {repr should}"

/-- The entries that satisfy a condition, in both directions, and what is made of them. -/
def checkPart (what : String) (s : StableMap.Slice Key Nat) (model : Model) (isIn : Key → Bool) : Update Unit := do
  let should := model.toArray.filter (isIn ·.1)
  check what (← s.toArray) should
  check s!"{what}, reversed" (← s.reverse.toArray) should.reverse
  check s!"{what}, reversed twice" (← s.reverse.reverse.toArray) should
  check s!"{what}, keys" (← s.keys.toArray) (should.map (·.1))
  check s!"{what}, keys from the last" (← s.keys.reverse.toArray) (should.map (·.1)).reverse
  check s!"{what}, count" (← s.count, ← s.keys.count) (should.size, should.size)
  check s!"{what}, isEmpty" (← s.isEmpty, ← s.keys.isEmpty) (should.isEmpty, should.isEmpty)
  check s!"{what}, first" (← s.first?, ← s.keys.first?) (should[0]?, should[0]?.map (·.1))
  check s!"{what}, last" (← s.reverse.first?) should.back?
  for n in [0, 1, 3, 1000] do
    check s!"{what}, take {n}" (← s.take n) (should.extract 0 n)
    check s!"{what}, take {n} keys" (← s.keys.take n) ((should.extract 0 n).map (·.1))

/-- All kinds of ranges of keys. -/
@[update] def ranges (seed : Nat) : Update Unit := do
  map.clear
  let mut model : Model := {}
  let users := #["", "a", "ab", "b", "bob"]
  let at_ (i : Nat) : Nat := (mixHash seed.toUInt64 i.toUInt64).toNat
  for i in [0:60] do
    let k := (users[at_ i % 5]!, at_ (i + 1000) % 12)
    map.insert k i
    model := model.insert k i
  check "size" (← map.size) model.size
  check "all" (← map.toArray) model.toArray
  check "the first" (← map.minEntry?) model.minEntry?
  check "the last" (← map.maxEntry?) model.maxEntry?
  let le (a b : Key) : Bool := (compare a b).isLE
  let lt (a b : Key) : Bool := compare a b == .lt
  for i in [0:6] do
    let a := (users[at_ (i + 2000) % 5]!, at_ (i + 3000) % 13)
    let b := (users[at_ (i + 4000) % 5]!, at_ (i + 5000) % 13)
    checkPart s!"{a}...={b}" map[a...=b] model fun k => le a k && le k b
    checkPart s!"{a}...{b}" map[a...b] model fun k => le a k && lt k b
    checkPart s!"{a}...*" map[a...*] model (le a)
    checkPart s!"{a}<...={b}" map[a<...=b] model fun k => lt a k && le k b
    checkPart s!"{a}<...{b}" map[a<...b] model fun k => lt a k && lt k b
    checkPart s!"{a}<...*" map[a<...*] model (lt a)
    checkPart s!"*...={b}" map[*...=b] model (le · b)
    checkPart s!"*...{b}" map[*...b] model (lt · b)
    checkPart s!"under {a.1}" (map.under a.1) model (·.1 == a.1)
    checkPart s!"under {a.1}, behind {a}" (map.under a.1)[a<...*] model fun k => k.1 == a.1 && lt a k
    checkPart s!"{a}...* up to {b}" map[a...*][*...=b] model fun k => le a k && le k b
    checkPart s!"up to {b}, in the other order" map.reverse[*...b].reverse model (lt · b)
    -- A range of a part, of whatever kind, has nothing from outside of the part.
    let part := map.under a.1
    let isIn (k : Key) (inRange : Bool) : Bool := k.1 == a.1 && inRange
    checkPart s!"under {a.1}, {a}...={b}" part[a...=b] model fun k => isIn k (le a k && le k b)
    checkPart s!"under {a.1}, {a}...{b}" part[a...b] model fun k => isIn k (le a k && lt k b)
    checkPart s!"under {a.1}, {a}...*" part[a...*] model fun k => isIn k (le a k)
    checkPart s!"under {a.1}, {a}<...={b}" part[a<...=b] model fun k => isIn k (lt a k && le k b)
    checkPart s!"under {a.1}, {a}<...{b}" part[a<...b] model fun k => isIn k (lt a k && lt k b)
    checkPart s!"under {a.1}, *...={b}" part[*...=b] model fun k => isIn k (le k b)
    checkPart s!"under {a.1}, *...{b}" part[*...b] model fun k => isIn k (lt k b)
    checkPart s!"under {a.1}, *...*" part[*...*] model (isIn · true)
  checkPart "*...*" map[*...*] model fun _ => true
  -- A part is removed, and nothing else.
  let a := (users[at_ 6000 % 5]!, at_ 6001 % 13)
  map[a...*].clear
  check "a part is gone" (← map.toArray) (model.toArray.filter (lt ·.1 a))
  map.clear
  check "all is gone" (← map.toArray, ← map.isEmpty, ← map.minEntry?) (#[], true, none)

/-- One entry after the other. -/
@[update] def entries (seed rounds : Nat) : Update Unit := do
  map.clear
  let mut model : Model := {}
  for i in [0:rounds] do
    let x := (mixHash seed.toUInt64 i.toUInt64).toNat
    let k := (s!"user {x % 3}", x / 3 % 7)
    match x / 21 % 7 with
    | 0 | 1 => map.insert k i; model := model.insert k i
    | 2 => map.erase k; model := model.erase k
    | 3 => map.modify k (· * 2); model := model.modify k (· * 2)
    | 4 =>
      let change : Option Nat → Option Nat
        | none => if i % 2 == 0 then some i else none
        | some n => if n % 3 == 0 then none else some (n + 1)
      map.alter k change
      model := model.alter k change
    | 5 => check "getD" (← map.getD k 5) (model.getD k 5)
    | _ => check "contains" (← map.contains k) (model.contains k)
    check "get?" (← map.get? k) model[k]?
    check "size" (← map.size) model.size
  check "the map" (← map.toArray) model.toArray

/-- Loops that end early, that are in others, that change what they go through, and in other monads. -/
@[update] def loops : Update Unit := do
  map.clear
  for i in [0:10] do for user in ["a", "b", "c"] do map.insert (user, i) (10 * i)
  let mut sum := 0
  for ((user, i), n) in map do
    if user == "b" then continue
    if user == "c" && i == 5 then break
    sum := sum + n
  check "a loop with continue and break" sum (450 + 100)
  let mut last := none
  for k in map.keys do
    last := some k
    if k.2 == 5 then break
  check "a loop over keys with break" last (some ("a", 5))
  let mut pairs := 0
  for (_, i) in map.keys do
    for (_, n) in map.under "a" do if n == 10 * i then pairs := pairs + 1
  check "a loop in a loop" pairs 30
  let first : ExceptT String Update Nat := do
    for ((_, i), n) in map do if n > 60 then throw s!"number {i}"
    return 0
  check "a loop that throws" (← first.run) (.error "number 7")
  let found : OptionT Read Nat := do
    for ((user, i), n) in map do if user == "b" && n == 20 then return i
    failure
  check "a loop that returns" (← found.run) (some 2)
  -- Entries before and behind the loop change.
  let mut seen := #[]
  for (user, i) in (map.under "a").keys do
    seen := seen.push i
    map.erase (user, i)
    map.erase (user, i + 1)
    if i < 20 then map.insert (user, i + 11) 0
  check "a loop that changes the map" seen #[0, 2, 4, 6, 8, 11, 13, 15, 17, 19, 22, 24, 26, 28, 30]
  check "and what is left" (← (map.under "a").count) 0

/-! Loops that wait for other canisters, while other messages change what they go through. -/

/-- What is in `map`, whose keys are those of `set`, and what is in `array`. -/
transient state model : Model := {}
transient state elements : Array String := #[]
transient state changes : Nat := 0

/-- Another number below `n` each time. -/
def random (n : Nat) : Update Nat := do
  changes.modify (· + 1)
  return (mixHash 7 (← changes.get).toUInt64).toNat % n

/-- What happens while a loop waits. -/
@[update] def changeSome : Update Unit := do
  for _ in [0:← random 6] do
    let k := (s!"{← random 3}", ← random 30)
    let n ← changes.get
    match ← random 5 with
    | 0 | 1 =>
      map.insert k n
      set.insert k
      model.modify (·.insert k n)
    | 2 =>
      map.erase k
      set.erase k
      model.modify (·.erase k)
    | 3 =>
      array.push s!"{n}"
      elements.modify (·.push s!"{n}")
    | _ =>
      array.pop
      elements.modify (·.pop)
  if (← random 200) = 0 then
    map.clear
    set.clear
    model.set {}

/-- Each step takes the next entry that there is at that moment. -/
@[update] def loopsThatWait (seed : Nat) : Update Unit := do
  changes.set (1000000 * seed)
  map.clear
  set.clear
  array.clear
  model.set {}
  elements.set #[]
  for _ in [0:30] do changeSome
  let wait : Update Unit := do await (remote (← canisterSelf) "changeSome" : Call Unit)
  -- What comes after the key `last`, among all entries or among those of one user.
  let next (user : Option String) (down : Bool) (last : Option Key) : Update (Option (Key × Nat)) := do
    let rest := (← model.get).toArray.filter fun (k, _) => user.all (· == k.1) && last.all (compare · k == if down then .gt else .lt)
    return if down then rest.back? else rest[0]?
  for (part, user, down) in [(map[*...*], none, false), (map.reverse, none, true), (map.under "1", some "1", false), ((map.under "1").reverse, some "1", true)] do
    let mut last := none
    for entry in part do
      check s!"a loop that waits, after {last}" (some entry) (← next user down last)
      last := some entry.1
      wait
    check s!"its end, after {last}" none (← next user down last)
    last := none
    for k in part.keys do
      check s!"a loop over keys that waits, after {last}" (some k) ((← next user down last).map (·.1))
      last := some k
      wait
    check s!"its end, after {last}" none (← next user down last)
  let mut last := none
  for k in set do
    check s!"a loop over a set that waits, after {last}" (some k) ((← next none false last).map (·.1))
    last := some k
    wait
  check s!"its end, after {last}" none (← next none false last)
  let mut i := 0
  for x in array do
    check s!"a loop over an array that waits, element {i}" (some x) (← elements.get)[i]?
    i := i + 1
    wait
  check s!"its end, after {i} elements" (← elements.get)[i]? none
  i := (← elements.get).size
  for x in array.reverse do
    -- The array may have become shorter than that.
    i := min i (← elements.get).size - 1
    check s!"a loop from its end that waits, element {i}" (some x) (← elements.get)[i]?
    wait
  check "its end" (min i (← elements.get).size) 0

/-- Texts, by their beginning. -/
@[update] def beginnings : Update Unit := do
  texts.clear
  for text in ["", "a", "abc", "abd", "ab", "ac", "b", "é", "éa", "z"] do texts.insert text #[text.length]
  check "startingWith" (← (texts.startingWith "ab").keys.toArray) #["ab", "abc", "abd"]
  check "startingWith, further" (← (texts.startingWith "a")["ab"<...*].keys.toArray) #["abc", "abd", "ac"]
  check "startingWith é" (← (texts.startingWith "é").toArray) #[("é", #[1]), ("éa", #[2])]
  check "startingWith nothing" (← (texts.startingWith "").count) 10
  -- The key "" has no bytes. It stays when an empty part is cleared.
  (texts.startingWith "x").clear
  check "clear of an empty part" (← texts.size, ← texts.contains "") (10, true)
  texts.modify "a" (·.push 7)
  check "an array in a map" (← texts.get? "a") (some #[1, 7])
  words.clear
  for text in ["b", "ac", "ab", "abc", "a"] do words.insert text
  check "startingWith in a set" (← (words.startingWith "ab").toArray, ← (words.startingWith "c").isEmpty) (#["ab", "abc"], true)

/-- Keys of so many bytes, which no map can have. But a caller can look for them, and then neither the stack nor the instructions may run out. -/
@[update] def longKeys (size : Nat) : Update Unit := do
  texts.clear
  texts.insert "x" #[1]
  map.clear
  map.insert ("x", 1) 5
  let text := "".pushn 'x' size
  let number := 1 <<< (8 * size) - 1
  check "get?" (← texts.get? text, ← map.get? ("x", number)) (none, none)
  check "contains" (← texts.contains text, ← map.contains (text, 1)) (false, false)
  check "startingWith" (← (texts.startingWith text).toArray) #[]
  check "under" (← (map.under text).toArray) #[]
  check "a range" (← map[("x", 1)...("x", number)].toArray) #[(("x", 1), 5)]
  texts.erase text
  map.erase ("x", number)
  check "nothing is gone" (← texts.size, ← map.size) (1, 1)

@[update] def sets : Update Unit := do
  set.clear
  for i in [0:20] do set.insert (s!"{i % 3}", i)
  set.insert ("0", 3)
  check "size" (← set.size) 20
  check "contains" (← set.contains ("1", 4), ← set.contains ("1", 5)) (true, false)
  check "under" (← (set.under "1").toArray) #[("1", 1), ("1", 4), ("1", 7), ("1", 10), ("1", 13), ("1", 16), ("1", 19)]
  check "a range" (← (set.under "1")[("1", 5)...=("1", 13)].toArray) #[("1", 7), ("1", 10), ("1", 13)]
  let (part, a, b) := (set.under "1", ("0", 5), ("2", 5))
  for larger in [part[a...=b], part[a...b], part[a...*], part[a<...=b], part[a<...b], part[a<...*], part[*...=b], part[*...b], part[*...*]] do
    check "a range of a part has nothing from outside of the part" (← larger.count) 7
  check "ranges" (← set[("2", 0)...*].count, ← set[*...("1", 0)].count, ← set[("0", 0)<...("0", 9)].count, ← set[*...*].count, ← set[*...=("0", 0)].count,
    ← set[("2", 17)<...*].isEmpty, ← set[("0", 0)<...=("0", 9)].count) (6, 7, 2, 20, 1, true, 3)
  check "first and last" (← set.min?, ← set.max?, ← set.reverse.take 2) (some ("0", 0), some ("2", 17), #[("2", 17), ("2", 14)])
  let mut sum := 0
  for (_, i) in set do sum := sum + i
  check "a loop" sum 190
  let mut found := #[]
  for (_, i) in part.reverse do found := found.push i
  check "a loop over a part" found #[19, 16, 13, 10, 7, 4, 1]
  (set.under "1").clear
  set.erase ("0", 0)
  set.erase ("0", 1)
  check "erase" (← set.size, ← (set.under "1").isEmpty, ← set.take 1) (12, true, #[("0", 3)])

/-- An error that is caught has changed nothing. -/
def errorOf (x : Update Unit) : Update String := do
  try x; return "?" catch e => return toString e

/-- The elements of a part of an array, and what is made of them. -/
def checkElements (what : String) (s : StableArray.Slice String) (should : Array String) : Update Unit := do
  check what (← s.toArray) should
  check s!"{what}, reversed" (← s.reverse.toArray) should.reverse
  check s!"{what}, reversed twice" (← s.reverse.reverse.toArray) should
  check s!"{what}, count" (← s.count, ← s.isEmpty) (should.size, should.isEmpty)
  check s!"{what}, first and last" (← s.first?, ← s.reverse.first?) (should[0]?, should.back?)
  for n in [0, 1, 3, 1000] do check s!"{what}, take {n}" (← s.take n) (should.extract 0 n)

@[update] def arrays : Update Unit := do
  array.clear
  check "nothing" (← array.back?, ← array.get? 0, ← array.isEmpty, ← array.toArray) (none, none, true, #[])
  array.pop
  for i in [0:300] do array.push s!"{i}"
  let model := (Array.range 300).map toString
  check "all" (← array.toArray) model
  check "one" (← array.get? 299, ← array.get? 300, ← array.get? (2 ^ 64), ← array.getD (2 ^ 64 + 5) "none", ← array.back?) (some "299", none, none, "none", some "299")
  -- A range has the same elements as that of an array in the heap, wherever it begins and ends.
  for i in [0, 5, 299, 300, 2 ^ 64 - 1, 2 ^ 70] do
    checkElements s!"{i}...*" array[i...*] model[i...*].toArray
    checkElements s!"{i}<...*" array[i<...*] model[i<...*].toArray
    checkElements s!"*...={i}" array[*...=i] model[*...=i].toArray
    checkElements s!"*...{i}" array[*...i] model[*...i].toArray
    for j in [3, 299, 300, 2 ^ 70] do
      checkElements s!"{i}...={j}" array[i...=j] model[i...=j].toArray
      checkElements s!"{i}...{j}" array[i...j] model[i...j].toArray
      checkElements s!"{i}<...={j}" array[i<...=j] model[i<...=j].toArray
      checkElements s!"{i}<...{j}" array[i<...j] model[i<...j].toArray
  checkElements "*...*" array[*...*] model
  checkElements "reverse" array.reverse model.reverse
  check "the newest" (← array.reverse.take 3, ← array.take 2) (#["299", "298", "297"], #["0", "1"])
  array.set 7 "seven"
  array.modify 8 (· ++ "!")
  array.modify 1000 (· ++ "!")
  array.pop
  check "changes" (← array[6...10].toArray, ← array.size, ← array.back?) (#["6", "seven", "8!", "9"], 299, some "298")
  check "no element" (← errorOf (array.set 299 "x")) "there is no element 299 in an array of 299"
  check "no change" (← array.size) 299
  let mut n := 0
  for x in array do if x.length == 1 then n := n + 1
  check "a loop" n 8
  let mut found := #[]
  for x in array[5...10].reverse do found := found.push x
  check "a loop over a part" found #["9", "8!", "seven", "6", "5"]

def Message.answered (m : Message) : Message := { text := "No", answers := #[m] }
/-- So many messages in one another. -/
def thread (messages : Nat) : Message := (messages - 1).fold (fun _ _ => .answered) { text := "", answers := #[] }
partial def Message.count (m : Message) : Nat := m.answers.foldl (fun n answer => n + answer.count) 1

/-- A value with too many levels, for which nothing that reads it might have the stack. It is refused by all that write one. -/
@[update] def deepValues : Update Unit := do
  threads.clear
  drafts.clear
  threads.insert "ann" (thread 500)
  drafts.push (thread 500)
  let writes : List (String × Write Unit) := [("insert of another key", threads.insert "bob" (thread 501)), ("insert", threads.insert "ann" (thread 501)),
    ("modify", threads.modify "ann" .answered), ("alter", threads.alter "ann" (·.map .answered)), ("push", drafts.push (thread 501)),
    ("set", drafts.set 0 (thread 501)), ("modify of an element", drafts.modify 0 .answered)]
  for (what, write) in writes do
    check what (((← errorOf write).splitOn ":").take 1) ["this value is nested too deeply"]
    check s!"{what}, no change" ((← threads.toArray).map (·.2.count), (← drafts.toArray).map (·.count)) (#[500], #[500])

/-- What the clause `from state` makes of each collection that can be in the heap. -/
@[update] def moves : Update Unit := do
  let entries := (Array.range 100).map fun i => ((s!"{i % 7}", i), 2 * i)
  let model : Model := .ofArray entries
  let toMap : List (Write Unit) := [Stable.MovesInto.move entries map, Stable.MovesInto.move entries.toList map, Stable.MovesInto.move model map,
    Stable.MovesInto.move (Std.HashMap.ofArray entries) map]
  for move in toMap, i in [0:4] do
    map.clear
    move
    check s!"to a map, {i}" (← map.toArray) model.toArray
  let keys := entries.map (·.1)
  let toSet : List (Write Unit) := [Stable.MovesInto.move keys set, Stable.MovesInto.move keys.toList set, Stable.MovesInto.move (Std.TreeSet.ofArray keys) set,
    Stable.MovesInto.move (Std.HashSet.ofArray keys) set]
  for move in toSet, i in [0:4] do
    set.clear
    move
    check s!"to a set, {i}" (← set.toArray) model.keysArray
  let texts := keys.map (·.1)
  for move in [Stable.MovesInto.move texts array, Stable.MovesInto.move texts.toList array] do
    array.clear
    move
    check "to an array" (← array.toArray) texts

/-- How many instructions an entry takes when only the keys are needed, in several ways, and when its value is needed as well. The values are large. -/
@[update] def costs : Update (Array Nat × Nat) := do
  let entries := 50
  threads.clear
  for i in [0:entries] do threads.insert (toString i) { text := "".pushn 'x' 200_000, answers := #[] }
  let cost (count : Update Nat) : Update Nat := do
    let before ← instructionCounter
    let n ← count
    let after ← instructionCounter
    check "entries" n entries
    return (after - before) / entries
  let loop : Update Nat := do
    let mut n := 0
    for _ in threads.keys do n := n + 1
    return n
  let keys ← #[loop, threads.keys.count, threads[*...*].count, return (← threads.keys.toArray).size, return (← threads.keys.take entries).size].mapM cost
  return (keys, ← cost do return (← threads.toArray).size)

/-- What goes through a whole structure. In an instance with arguments that are instances, Lean's compiler makes no copy of the code for
the ones that it gets. -/
class Whole (τ : Type) (κ : outParam Type) where
  sizes : τ → κ → Read (Array Nat)
  lastIsLast : τ → Read Bool
  clearFrom : τ → κ → Write Unit
instance [StableKey κ] [CandidType α] [BEq κ] [BEq α] : Whole (StableMap κ α) κ where
  sizes m k := return #[(← m.toArray).size, (← m.keys.toArray).size, (← m.take 60000).size, (← m.keys.take 60000).size, ← m[*...*].count, ← m[k...*].count,
    ← m.keys.count]
  lastIsLast m := do
    let some last := (← m.toArray).back? | return false
    return (← m.maxEntry?).any (· == last) && (← m.keys.reverse.take 60000)[0]? == some last.1
  clearFrom m k := m[k...*].clear
instance [StableKey κ] [BEq κ] : Whole (StableSet κ) κ where
  sizes s k := return #[(← s.toArray).size, (← s.take 60000).size, ← s[*...*].count, ← s[k...*].count]
  lastIsLast s := return (← s.toArray).back? == (← s.max?)
  clearFrom s k := s[k...*].clear
instance [CandidType α] [BEq α] : Whole (StableArray α) Nat where
  sizes a i := return #[(← a.toArray).size, (← a.take 60000).size, (← a[i...*].toArray).size, ← a[i...*].count]
  lastIsLast a := return (← a.toArray).back? == (← a.back?)
  clearFrom a _ := a.clear

@[nospecialize] def sizes [Whole τ κ] (x : τ) (k : κ) : Read (Array Nat × Bool) := return (← Whole.sizes x k, ← Whole.lastIsLast x)
@[nospecialize] def clearFrom [Whole τ κ] (x : τ) (k : κ) : Write Unit := Whole.clearFrom x k
@[nospecialize] def sizesOfMap [StableKey κ] [CandidType α] [BEq κ] [BEq α] (m : StableMap κ α) (k : κ) : Read (Array Nat × Bool) := sizes m k
@[nospecialize] def clearMapFrom [StableKey κ] [CandidType α] [BEq κ] [BEq α] (m : StableMap κ α) (k : κ) : Write Unit := clearFrom m k
@[nospecialize] def sizesOfSet [StableKey κ] [BEq κ] (s : StableSet κ) (k : κ) : Read (Array Nat × Bool) := sizes s k
@[nospecialize] def clearSetFrom [StableKey κ] [BEq κ] (s : StableSet κ) (k : κ) : Write Unit := clearFrom s k
@[nospecialize] def sizesOfArray [CandidType α] [BEq α] (a : StableArray α) (i : Nat) : Read (Array Nat × Bool) := sizes a i
@[nospecialize] def clearArrayFrom [CandidType α] [BEq α] (a : StableArray α) (i : Nat) : Write Unit := clearFrom a i

/-- Many entries, and functions that go through all of them. -/
@[update] def fill (first count : Nat) : Update Unit := do
  for i in [first:first + count] do
    map.insert ("a", i) i
    set.insert ("a", i)
    array.push ""
@[update] def large (count : Nat) : Update Unit := do
  check "a map" (← sizesOfMap map ("a", 10)) (#[count, count, 60000, 60000, count, count - 10, count], true)
  check "a set" (← sizesOfSet set ("a", 10)) (#[count, 60000, count, count - 10], true)
  check "an array" (← sizesOfArray array 5) (#[count, 60000, count - 5, count - 5], true)
  check "with known instances" ((← map.toArray).size, ← map[*...*].count) (count, count)
@[update] def clearLarge : Update Unit := do
  clearMapFrom map ("a", 10)
  clearSetFrom set ("a", 3)
  clearArrayFrom array 7
  check "what is left" (← map.size, ← set.size, ← array.size) (10, 3, 0)

/-- Queries read. -/
@[query] def lookUp (user : String) : Query (Args (Array Nat × Nat)) := do
  let mut found := #[]
  for (_, n) in map.under user do found := found.push n
  return args(found, ← map.size)

@[update] def put (user : String) (i n : Nat) : Update Unit := map.insert (user, i) n
@[update] def putToGone : Update Nat := do
  gone.erase 1
  gone.clear
  gone.modify 1 (· + 1)
  gone.insert (← gone.size) 1
  gone.size

export_canister

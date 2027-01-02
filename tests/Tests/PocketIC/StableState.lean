/-
`stable state` in upgrades: what stays, what moves, what is read with other types, and which versions are refused.
-/
import IC.Test
import Tests.Upgrading
open IC IC.Test

import_canister First from Stable1
import_canister Second from Stable2
import_canister Missing from StableMissing
import_canister None from OwnMemory
import_canister Versions from StableVersions

/-! ## Two versions of a program -/

def ann := user "ann"
def bob := user "bob"
def eve := user "eve"
def suspended := First.Status.suspended "spam"

def unlimited : Management.CanisterSettings := { wasm_memory_limit := some 0 }

/-- The first version, with some contents. -/
def make : TestM First := do
  let c ← deploy First (settings := unlimited)
  as ann (c.register { name := "ann", status := .active, email := some "ann@example.org" })
  as bob (c.register { name := "bob", status := suspended, email := none })
  for text in ["one", "two", "three"] do as ann (c.note text)
  as bob (c.note "four")
  c.deposit bob 7
  return c

/-- The users of the second version, in the order of their names. -/
def Second.users (c : Second) : TestM (Array (Principal × Second.User)) :=
  return (← c.allUsers).qsort fun (_, a) (_, b) => a.name.toLower < b.name.toLower

test "an upgrade to the same version leaves everything where it is" do
  let c ← make
  let contents : TestM (Array (Principal × First.User) × Array String × Array First.Event × Array Nat) :=
    return (← c.allUsers, ← c.notesOf ann, ← c.page 0 10, ← c.sizes)
  let before ← contents
  let (users, notes, events, _) := before
  check users.size == 2
  check notes == #["one", "two", "three"]
  check events.map (·.what) == #["installed", "registered ann", "registered bob"]
  for _ in [0:2] do
    upgrade c
    let after ← contents
    check after == before

test "the next version reads the entries with its types, under its names, and gets what was in the heap" do
  let c ← upgradeTo Second (← make)
  check (← c.sizes) == #[2, 4, 1, 3, 2, 3, 2, 2, 0]
  -- Its hooks find all of that.
  let args(_, _, moved) ← c.counts
  check moved == 2
  let annNow : Second.User := { age := none, name := "ann", level := 1, email := some "ann@example.org", status := .active }
  let bobNow : Second.User := { age := none, name := "bob", level := 1, email := none, status := .suspended "spam" }
  check (← c.users) == #[(ann, annNow), (bob, bobNow)]
  check (← c.notesOf ann) == #["one", "two", "three"]
  check (← c.page 1 10) == #[{ who := some ann, kind := .registration, text := "registered ann" },
    { who := some bob, kind := .registration, text := "registered bob" }]
  check (← c.balance ann) == some 0
  check (← c.balance bob) == some 7
  check (← c.balance eve) == none
  let args(history, fees, byAge) ← c.rest
  check history == #[(6, "nobody"), (0, "ann"), (1, "bob")]
  check fees == #[("ann", 3), ("bob", 3)]
  check byAge == #[(30, "ann"), (30, "bob")]
  check (← c.heapIsFree)
  -- New values and old ones that have been written again are among the others.
  let eveNow : Second.User := { age := some 30, name := "eve", level := 5, email := none, status := .banned 9 }
  as eve (c.register eveNow)
  as bob (c.rename "Bob")
  -- Nothing moves or is copied twice.
  for _ in [0:2] do
    check (← c.users) == #[(ann, annNow), (bob, { bobNow with name := "Bob" }), (eve, eveNow)]
    let args(copies, _, _) ← c.counts
    check copies == 1
    upgrade c
  check (← c.sizes) == #[3, 4, 1, 4, 2, 3, 2, 2, 0]
  -- The former structure was there until the end of the first upgrade.
  expectReject "this `stable state` is not there, so nothing can be written to it: a `former stable state` is there only during the upgrade from a \
    version that had it" c.addAge

test "a former structure that still has entries" do
  let c ← make
  -- If there is a user with this name, the hook of the second version does not clear `ages`.
  as eve (c.register { name := "left behind", status := .active, email := none })
  -- In the program it is `agesOfNames`.
  expectReject "the `former stable state` `ages` still has entries at the end of the upgrade. When they have been copied, call its `clear`" do
    upgradeTo Second c
  check (← c.sizes)[4]! == 3

test "a new canister whose program has clauses and former structures" do
  let c ← deploy Second
  as ann (c.register { age := some 30, name := "ann", level := 5, email := none, status := .active })
  check (← c.sizes)[0]! == 1
  -- The former structures are not there.
  expectReject "this `stable state` is not there, so nothing can be written to it" c.addAge

test "many entries move from the heap in one upgrade" do
  let c ← make
  let count := 200_000
  for i in [0:4] do c.many (i * 50_000) 50_000
  let c ← upgradeTo Second c
  check (← c.sizes)[4]! == count + 2
  check (← c.isKept count)
  let args(_, instructions, _) ← c.counts
  IO.println s!"moving {count} entries took {instructions / 10 ^ 6} million instructions"
  upgrade c
  let args(_, instructions, _) ← c.counts
  IO.println s!"the next upgrade took {instructions / 10 ^ 6} million"
  check instructions < 20_000_000

test "versions that do not know what there is" do
  let c ← make
  let before ← c.sizes
  expectReject "`balances` was a `state`, and is a `stable state` now. The clause `from state (old : T)` after its declaration" do upgradeTo Missing c
  expectReject "the old version has a variable" do upgradeTo None c
  check (← c.sizes) == before
  -- There is no way back once the entries have moved.
  let c ← upgradeTo Second c
  expectReject "the old version has a variable `copies`, and the new one does not" do upgradeTo First c
  expectReject "the old version has a variable `copies`, and the new one does not" do upgradeTo Missing c
  check (← c.sizes)[4]! == 2

test "a canister without a structure takes no memory for them" do
  let c ← deploy None
  upgrade c
  check (← stableMemory c).size == 0
  -- A version that has some finds none.
  let c ← upgradeTo First c
  as ann (c.note "one")
  upgrade c
  check (← c.notesOf ann) == #["one"]

/-! ## The versions of `StableVersions` -/

/-- They are here in the order in which that program has them. The last ones are those that it puts together from the digits of a number. -/
inductive Version where
  | users | withDefaults | cardsOfUsers | cards | nameless | named | pairs | set | names | dropped | copied | notCleared | nothing
  | bytes | cleared | withNames | lists | setLeft | arrayLeft | noLists | arrayAsMap | small | smaller
  | chains | loose | reduced | likes | likedBy | likeNumbers | namesInstead | many | wide
  | parts (digits : Nat)
  deriving Repr

def Version.number : Version → Nat
  | .parts digits => 0x1000 + digits
  | version => version.ctorIdx

/-- A canister of which this is the first version. -/
def start (version : Version := .users) (settings : Management.CanisterSettings := {}) (cycles := 10 ^ 15) : TestM Versions :=
  deploy Versions version.number (settings := settings) (cycles := cycles)

/-- Upgrades a canister to one of the versions. -/
def to (version : Version) (c : Principal) : TestM Unit := do discard <| upgradeTo Versions c (arguments := some version.number)

/-- This version is refused for this reason, and everything stays as it was. -/
def Versions.refuses (c : Versions) (version : Version) (why : String) : TestM Unit := do
  let contents : TestM (Array String × Args (Nat × Array Bool)) := return (← c.all, ← c.directory)
  let before ← contents
  expectReject why (to version c)
  let after ← contents
  check after == before

/-- The number of the structures in the directory is this, and of each type that the values of `users` have had it says whether there are none. -/
def Versions.has (c : Versions) (structures : Nat) (isEmpty : Array Bool) : TestM Unit := do
  check (← c.directory) == args(structures, isEmpty)

test "versions that could not read all entries" do
  let c ← start
  c.put 1 "ann" (some "a@b")
  c.refuses .cards "the `stable state` `users` has values of an earlier version that this one cannot read: `title` is a new field…\
    `name` of the type text is not there any more…A clause `from (old : T) => …`"
  c.refuses .nameless "`name` of the type text is not there any more. If it is not needed, give it the type `Reserved`"
  c.refuses .named "the value has to satisfy a condition now that the values which are there were not checked for: name ≠ \"\""
  c.refuses .pairs "the `stable state` `users` has keys of an earlier version: …Give the new `stable state` another name, \
    declare `former stable \"users\" state old : T`"
  c.refuses .set "the `stable state` `users` was a map, and is a set now"
  c.refuses .names "the old version has a `stable state` `users`, and the new one does not. …declare it as `stable \"users\" state newName : T`"
  c.refuses .names "If it has other keys, declare `former stable \"users\" state old : T`"
  c.refuses .nothing "the old version has a `stable state`, and the new one has none"
  c.refuses .notCleared "the `former stable state` `users` still has entries at the end of the upgrade"
  check (← c.all) == #["(1, { name := \"ann\", email := some \"a@b\" })"]
  -- The same with an empty map. Whatever values it had, there are none.
  c.erase 1
  c.refuses .pairs "has keys of an earlier version"
  to .nameless c
  c.has 1 #[true, true]

test "values of several generations" do
  let c ← start
  c.put 1 "ann" none
  c.put 2 "bob" (some "b")
  to .withDefaults c
  c.put 3 "eve" none
  check (← c.all) == #["(1, { name := \"ann\", email := none, age := 18, friend := none })",
    "(2, { name := \"bob\", email := some \"b\", age := 18, friend := none })", "(3, { name := \"eve\", email := none, age := 18, friend := some 4 })"]
  -- There is a clause for the values of the first version, but none for those of the second.
  c.refuses .cardsOfUsers "`age` of the type nat is not there any more"
  c.refuses .users "`age` of the type nat is not there any more…`friend` of the type opt nat is not there any more"
  c.erase 3
  to .cardsOfUsers c
  check (← c.all) == #["(1, { title := \"ann, none\" })", "(2, { title := \"bob, (some b)\" })"]
  c.has 1 #[false, true, true]
  -- The clause is needed for as long as there are such values.
  c.refuses .cards "an earlier version had a clause `from (old : …) => …` for them, which is needed for as long as they are there"
  for (n, name) in [(1, "Ann"), (2, "Bob")] do c.put n name none
  to .cards c
  check (← c.all) == #["(1, { title := \"Ann\" })", "(2, { title := \"Bob\" })"]
  c.has 1 #[true, true, false]

test "a clause is needed for a single old value among new ones" do
  -- It is the first one, one in the middle, or the last one.
  for old in [1, 2, 3] do
    let c ← start
    for n in [1, 2, 3] do c.put n "ann" none
    to .cardsOfUsers c
    for n in [1, 2, 3] do if n != old then c.put n "bob" none
    c.refuses .cards "an earlier version had a clause `from (old : …) => …` for them, which is needed for as long as they are there"
    c.put old "bob" none
    to .cards c

test "a single value is found whatever the number of its type is" do
  let c ← start .many
  let written := #[0, 64, 128]
  to .withDefaults c
  check (← c.all) == written.map fun n => s!"({n}, \{ name := \"{n}\", email := none, age := {n}, friend := none })"
  -- The next version has no `age`. The last one of these numbers takes two bytes in front of its value.
  for n in written do
    c.refuses .users "`age` of the type nat is not there any more"
    c.erase n
  to .users c

test "the directory knows of each type whether there are values" do
  let c ← start
  c.has 1 #[true]
  to .users c
  c.has 1 #[true]
  -- Only the first value is noted there. That writes one page more, for over 500,000 cycles.
  let costs ← #["ann", "bob", "cid"].mapIdxM fun i name => do
    let before ← cycles c
    c.put (i + 1) name none
    return before - (← cycles c)
  check costs[0]! > costs[1]! + 300_000
  check max costs[1]! costs[2]! - min costs[1]! costs[2]! < 100_000
  c.has 1 #[false]
  -- Only a look at all entries would show that there are none any more.
  for id in [1, 2, 3] do c.erase id
  to .users c
  c.has 1 #[false]
  to .withDefaults c
  c.has 1 #[false, true]
  -- A trap undoes this together with the value.
  expectReject "in vain" (c.putInVain 1)
  c.has 1 #[false, true]
  c.put 1 "ann" none
  c.has 1 #[false, false]
  to .withDefaults c
  c.has 1 #[false, false]
  -- This version needs a look, and finds that there are no values of either type.
  c.erase 1
  to .nameless c
  c.has 1 #[true, true, true]

/-- Upgrades with so many values of this size. `most` is how many instructions a look at one of them may take. -/
def looks (count size most : Nat) : TestM Unit := do
  let c ← start
  c.putMany count size
  to .cardsOfUsers c
  let quick ← c.took
  let looksAtAll (version : Version) : TestM Unit := do
    to version c
    let took ← c.took
    let each := (took - quick) / count
    IO.println s!"looking at values of {size} bytes took {each} instructions for each"
    -- If it is less, this upgrade has not looked, or the first one has looked as well.
    check each > 100
    check each < most
  let looksAtNone (version : Version) : TestM Unit := do
    to version c
    let took ← c.took
    check took < 2 * quick
  -- Back to the version before. Nothing was written by the last one, and that is known.
  looksAtNone .users
  looksAtNone .cardsOfUsers
  -- The clause has to stay, though there was a value of the new type for a moment. For the way back a look has to show that there is none.
  c.put count "x" none
  c.erase count
  looksAtNone .cardsOfUsers
  looksAtAll .users
  looksAtNone .cardsOfUsers
  c.putMany count size
  -- Without the clause it has to look whether there are values left that need it. After that it knows that there are none.
  looksAtAll .cards
  looksAtNone .cards

test "an upgrade looks at the values only if it has to" do looks 20_000 5 (most := 5000)
-- A whole value of this size would take more than 300,000 instructions.
test "an upgrade looks only at the first bytes of the values" do looks 500 200_000 (most := 150_000)

test "back to the types of an earlier version" do
  let c ← start
  c.put 1 "ann" none
  let before ← c.all
  to .withDefaults c
  to .users c
  check (← c.all) == before
  c.put 2 "bob" none
  check (← c.all) == before.push "(2, { name := \"bob\", email := none })"
  to .withDefaults c
  check (← c.all).size == 2

test "back to an earlier version after a clause that was a mistake" do
  let c ← start
  c.put 1 "ann" (some "a@b")
  let before ← c.all
  to .cardsOfUsers c
  check (← c.all) == #["(1, { title := \"ann, (some a@b)\" })"]
  to .users c
  check (← c.all) == before
  check (← logs c).any (mentions · "the values of the `stable state` `users` have a type again that they had before, and nothing is left of what was \
    written since then. So they are as they were")
  -- If the mistaken version has written something, there is no way back without a clause.
  to .cardsOfUsers c
  c.put 2 "bob" none
  c.refuses .users "`title` of the type text is not there any more"

test "back to an earlier version after one that did not need a field any more" do
  let c ← start
  c.put 1 "ann" (some "a@b")
  c.put 2 "bob" (some "b@c")
  let before ← c.all
  to .reduced c
  check mentions (← c.all)[0]! "name := \"ann\", email := …mk"
  to .users c
  check (← c.all) == before
  -- If something has been written since, the other values would lose what they have there.
  to .reduced c
  c.put 2 "Bob" none
  c.refuses .users "a version since then has given up `email` (`Reserved`), and now values have their type again"
  -- If all have been written, there is nothing that could get lost.
  c.put 1 "Ann" none
  to .users c
  check (← c.all) == #["(1, { name := \"Ann\", email := none })", "(2, { name := \"Bob\", email := none })"]
  check mentions ((← logs c).back?.getD "") "the values of the `stable state` `users` have a type again that they had before: \
    record { name : text; email : opt text }. It has to mean the same as it did then"

test "ids that change places in a key" do
  let c ← start .likes
  c.refuses .likedBy "the `stable state` `likes` has keys of an earlier version: the key: the type `UserId` was part 1 and is part 2 now"
  -- Numbers without names are as good as ids, and then these have no names any more that could show anything.
  to .likeNumbers c
  check (← c.all) == #["(1, 2)"]

test "values that are nested deeply" do
  let c ← start .chains
  let tooDeep (n links : Nat) : TestM Unit := do check mentions (← c.putChain n links) "this value is nested too deeply: no more than 1000 "
  -- Each link is one level, but not the end.
  check (← c.putChain 1 1000) == ""
  for n in [1, 2] do tooDeep n 1001
  tooDeep 1 5000
  check (← c.all) == #["(1, 1000)"]
  -- In the next version there is an option around each link. That is no level: whatever could be written before can be written again.
  to .loose c
  check (← c.all) == #["(1, 1000)"]
  check (← c.putChain 2 1000) == ""
  tooDeep 2 1001
  check (← c.all) == #["(1, 1000)", "(2, 1000)"]

test "keys of another type with the same bytes" do
  let c ← start .names
  c.put 1 "ann" none
  -- The bytes of a text are a `ByteArray` as well, but not the other way round.
  to .bytes c
  check (← c.all) == #["([97, 110, 110], 1)"]
  c.refuses .names "the `stable state` `names` has keys of an earlier version: the key was blob and is text now"

test "a clause that no value needs is mentioned in the log" do
  let c ← start .cards
  c.put 1 "x" none
  to .cardsOfUsers c
  check (← c.all) == #["(1, { title := \"x\" })"]
  check (← logs c).any (mentions · "as far as is known, the values of the `stable state` `users` never had the type of one of its clauses \
    `from (old : …)`: record { name : text; email : opt text }")
  -- An upgrade says nothing of a structure that is new. (An installation prints no such lines at all.)
  let d ← start .nothing
  to .cardsOfUsers d
  check (← logs d) == #[]

test "a clause that does not fit is mentioned in the error" do
  let c ← start .withDefaults
  c.put 1 "ann" none
  c.refuses .cardsOfUsers "`age` of the type nat is not there any more…A clause …Those that there are have other types: \
    record { name : text; email : opt text }"

test "sets and arrays that a version drops" do
  let c ← start .lists
  check (← c.all) == #["3", "5"]
  c.refuses .arrayAsMap "the `stable state` `log` was an array, and is a map now"
  c.refuses .setLeft "the `former stable state` `members` still has entries"
  c.refuses .arrayLeft "the `former stable state` `log` still has entries"
  to .noLists c
  -- They gave their pages back. So nothing is read there any more, and no page is lost.
  check (← c.all) == #["0", "0"]
  check (← c.pages) == #[]

test "an old value that does not satisfy its condition any more is an error, and not missing" do
  let c ← start .small
  to .smaller c
  expectReject "the `stable state` `numbers` has a value that cannot be read: …50 is not small" c.all

test "nothing can be written to a structure that is not there" do
  -- `put` writes to the cards, which this version does not have.
  let c ← start .lists
  expectReject "this `stable state` is not there, so nothing can be written to it" (c.put 1 "ann" none)

test "structures that a version copies" do
  let c ← start
  for (n, name) in [(1, "ann"), (2, "bob")] do c.put n name none
  to .copied c
  check (← c.all) == #["(ann, 1)", "(bob, 2)"]
  c.has 1 #[]
  -- The same version again finds nothing to copy, and the one after it does not mention the old structure.
  to .copied c
  to .names c
  check (← c.all) == #["(ann, 1)", "(bob, 2)"]
  check (← c.pages) == #[]

test "structures that a version drops" do
  let c ← start
  c.put 1 "ann" none
  to .dropped c
  c.has 0 #[]
  check (← c.pages) == #[]
  -- Without a structure left, there can also be a version without any.
  to .dropped c
  to .nothing c
  to .users c
  check (← c.all) == #[]

test "versions without a structure, or with former ones only" do
  let c ← start .nothing
  let hasStructures (c : Versions) : TestM Bool := do
    let args(structures, _) ← c.marks
    return structures
  check !(← hasStructures c)
  to .users c
  check (← hasStructures c)
  -- A structure without entries counts as well.
  expectReject "the old version has a `stable state`, and the new one has none. Declare `former stable \"name\" state old : T` for each" do to .nothing c
  -- At the end of this upgrade there are none any more, and the same version again finds none.
  c.put 1 "ann" none
  for _ in [0:3] do
    to .cleared c
    check !(← hasStructures c)
  to .nothing c
  to .users c
  c.put 1 "ann" none
  to .copied c
  check (← c.all) == #["(ann, 1)"]
  -- This version may also be the first one.
  let d ← start .cleared
  for _ in [0:2] do to .cleared d
  to .nothing d
  to .users d
  check (← d.all) == #[]
  -- An installation takes no pages for what only an earlier version can have: `former stable state a`.
  check (← stableMemory (← start (.parts 8))).size == 0

/-! ## Stable memory with other contents -/

test "a region of the library that an earlier version has used for something else" do
  let c ← start
  c.put 1 "ann" none
  c.overwrite false "something else"
  expectReject "region 253 of stable memory (`IC.Stable.storeRegion`), …the `MemoryId` 253 in Rust. It has other contents." do to .users c
  -- A version without a `stable state` leaves them alone.
  to .nothing c
  expectReject "It has other contents." do to .users c
  -- That version says that it does not need this any more.
  c.overwrite false "unused"
  for i in [0:2] do
    to .users c
    check (← c.all) == #[]
    check (← c.pages) == #[]
    c.put i "bob" none
    to .users c
    check (← c.all) == #[s!"({i}, \{ name := \"bob\", email := none })"]
    c.erase i

test "a region of the `state` that an earlier version has used for something else" do
  -- In a canister that has no variable.
  let c ← start (.parts 0)
  let refused (contents why : String) (versions : List Version := [.users]) : TestM Unit := do
    c.overwrite true contents
    for version in versions do expectReject why do to version c
  refused "something else" (versions := [.parts 0, .users])
    "Laconic keeps the `state` in region 254 of stable memory (`IC.Stable.stateRegion`), …. It has other contents."
  -- Older versions of the library had another mark there, from which one cannot tell what is missing.
  refused ("icstate\x00\x01" ++ "".pushn '\x00' 7)
    "the old version did not save its state, so its `pre_upgrade` hook must have been skipped. Upgrade without skipping it"
  refused "icstate\x03" "the old version saved its state in a way that this version of Laconic cannot read"
  c.overwrite true "unused"
  to .users c
  c.load 100
  to .users c
  check (← c.loaded) == 100

test "a directory that cannot be read" do
  let reasons := ["the region of the `stable state` cannot be used: the pages have the layout 2",
    "the directory of the `stable state` cannot be read: a name is not text",
    "the directory of the `stable state` cannot be read, where it is about `users`: ",
    "the `stable state` `users` has values of an earlier version that this one cannot read: "]
  for h : i in [0:reasons.length] do
    let c ← start
    c.put 1 "ann" none
    c.damage i
    expectReject reasons[i] do to .users c

/-! ## Full stable memory -/

def noReservedLimit : Management.CanisterSettings := { reserved_cycles_limit := some (10 ^ 30) }

/-- What is left for `fill`: there are 32,768 parts of 8 MiB, the structures have one, and 512 are only for the `state`, whether it has some of them
already or not. -/
def partsLeft := 32768 - 512 - 1

test "all of stable memory is used" do
  let c ← start (settings := noReservedLimit)
  c.putMany 10 30_000
  let before ← c.all
  check (← c.fill) == partsLeft
  to .users c
  check (← c.fill) == partsLeft
  let response ← expectReject "there is not enough stable memory" do to .withNames c
  -- It is the new structure that gets none. If the `state` could not be saved, the text would go on with `for region 254`.
  check !mentions response.rejectMessage "there is not enough stable memory for"
  -- The `state` can still grow, and be saved.
  c.load 20_000_000
  for _ in [0:2] do
    to .users c
    check (← c.loaded) == 20_000_000
    check (← c.fill) == partsLeft
  check (← c.all) == before
  -- What a version drops makes room for what it has instead.
  to .namesInstead c
  check (← c.all) == #[]

test "all of stable memory is used, and the `state` has some of its parts already" do
  let c ← start (settings := noReservedLimit) (cycles := 10 ^ 18)
  c.load 20_000_000
  to .users c
  -- That many fewer are kept for it.
  check (← c.fill) == partsLeft

/-- The same with parts of so many pages. In Rust a program can choose how large they are. -/
def fillIn (pages : Nat) : TestM Unit := do
  let before ← deploy None (settings := noReservedLimit) (cycles := 10 ^ 18)
  before.put (pageOfRegions pages [0, 5, 0])
  to .users before
  let c : Versions := ⟨before⟩
  c.put 1 "ann" none
  -- There are at most 32,768 parts, and the system has 500 GiB, of which one page says whose each part is. Room for the `state` is kept in both
  -- cases: 4 GiB, or a quarter of all. Of the others `pageOfRegions` has three, and the structures have asked for 128 pages, in as many parts as that
  -- takes.
  let parts := min 32768 ((500 * 16384 - 1) / pages)
  let kept := min (parts / 4) ((65536 + pages - 1) / pages)
  check (← c.fill) == (parts - kept - 3 - (128 + pages - 1) / pages) * pages / 128
  c.load 20_000_000
  for _ in [0:2] do to .users c
  check (← c.loaded) == 20_000_000
  check (← c.all) == #["(1, { name := \"ann\", email := none })"]

test "all of stable memory is used, in parts of 1 page" do fillIn 1
test "all of stable memory is used, in parts of 1000 pages" do fillIn 1000

test "a first value that nobody can note" do
  let before ← deploy None (settings := noReservedLimit) (cycles := 10 ^ 18)
  before.put (pageOfRegions 1 [0])
  to .wide before
  let c : Versions := ⟨before⟩
  discard c.fill
  -- The directory would need another page to say that there are values of this type. For the value itself there would be room.
  check mentions (← c.tryToPut 1 "ann") "there is not enough stable memory"
  check (← c.all) == #[]
  c.has 1 #[true]

test "a region that has the last part of stable memory" do
  -- Another library may have given all parts to one region, with nothing kept for the `state`. The last page of the last part is not used yet.
  let before ← deploy None
  before.put (withPiece (pageOfRegions 2 (.replicate 32768 6)) (40 + 8 * 6) (littleEndian 8 65535))
  expectReject "there is not enough stable memory for region 254" do to .users before
  to (.parts 0) before
  let c : Versions := ⟨before⟩
  check (← c.tryToGrow 2) == "as before"
  check (← c.tryToGrow 1) == "larger"
  check (← c.tryToGrow 1) == "as before"

test "stable memory for which the cycles do not suffice" do
  -- With this threshold 100 MiB more cost over a trillion cycles.
  let c ← start (cycles := 3 * 10 ^ 12) (settings := { freezing_threshold := some 100_000_000 })
  check (← c.tryToGrow 128) == "larger"
  -- The canister gets neither the answer `false` nor an error that it could catch: the message traps, and all that it did is undone.
  expectReject "InsufficientCyclesInMemoryGrow" (c.tryToGrow 12_800)
  check (← c.loaded) == 1
  check (← c.tryToGrow (2 ^ 40)) == "as before"
  check (← c.loaded) == 2

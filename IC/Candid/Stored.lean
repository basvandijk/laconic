import IC.Candid.History
import IC.Candid.Schema

/-!
Values that stay where they are when the canister is upgraded, also if their type changes.

Each time that the type of the values of a structure changes, a new generation of values begins. The structure keeps the schemas of
all generations, and each value has the number of its own in front. So a value takes no more than a byte beside its Candid form, and
reading it does not begin with a type table: that is read once, when the program starts.

An upgrade does not go through the values, so there can be any number of them. An old value is read as if each upgrade had
converted all values. What leads from one generation to the next is a `Schema.Step`, or a clause `from (old : T) => …` of the
program. Which of them, and when an old value cannot be read, is decided in `IC.Candid.History`. When a value is written again, it
becomes one of the last generation.

The structures also keep of each generation whether it may have values. Only if that is not enough, an upgrade has to look at all entries.
-/

namespace IC.Candid

open _root_.Candid (FieldId Slot)

/-- The values that were written while they had the same type. -/
structure Generation where
  schema : Schema
  /-- The types of all clauses `from (old : …)` that versions with this type had. -/
  clauses : List Schema := []
  /-- Is it known that there are none? It is until the first one is written, and again when an upgrade has looked for them and has found none. -/
  empty : Bool := true
  deriving BEq, Inhabited, CandidType

/-- Reads the value whose bytes are those from `start` on. -/
abbrev Reader (α : Type) := (bytes : ByteArray) → (start : Nat) → Except Unreadable α

namespace Reader

/-- Reads values that have a type of the program, which its schema is made from. -/
def ofType (known : Schema.Known) (decode : Decoder α) : Reader α :=
  -- Nobody but the canister itself has written these values, so nothing has to be charged for.
  let common : Common := { memory := .new [], dear := 0, strict := true }
  let { table, type, .. } := known
  fun bytes start =>
    let size := bytes.size
    match decode { bytes, table, common, room := size - start } type 0 start storedFuel with
    | .ok a pos _ => if pos = size then .ok a else .error (.malformed (Schema.Step.bytesAfterValue pos size))
    | .mismatch why _ _ => .error (.mismatch why table)
    | .error e => .error (.malformed e)

/-- Reads values of the generation before that of `next`. -/
def before (step : Schema.Step) (next : Reader α) : Reader α :=
  if step.isNone then next else fun bytes start => match step.run bytes start with
    | .ok new => next new 0
    | .error e => .error (.malformed e)

@[noinline] def fail (message : String) : Except Unreadable α :=
  .error (.malformed { position := 0, rejection := .unreachable, message })

end Reader

/-! ## Values that are nested deeply

To read a value takes stack for each structure, array, option and case of an inductive type that lies in another one, and more of it than to write one.
So a program could write a value that it cannot read again, and every loop that comes to it would trap. If callers can add levels, as with answers to
answers, one of them could do that to all others. So there is a limit.

A value from before a change of its type has to have room afterwards, too, or it could not be written again. So what a change can add is no level: an
option, an array without elements, the arguments of a case, a case if there is no level or other case in it, and anything whose type does not contain itself.
(Two changes can still add some: a new field with a default value, if a type in that contains itself, and one after which a type in the value does.) -/

/-- No value has more levels than this. There is stack for more than 8,000 things that lie in one another. A level can be three of them, an option, a case
and its arguments, and the function of the program that reads the value needs some stack, too. -/
def maxLevels : Nat := 1000

/-- For each entry of a table, whether there is a type in it that contains itself. A value of another one is no deeper than its type. -/
partial def unbounded (table : Table) : Array Bool :=
  (((List.range table.size).forM fun i => discard (visit (.ref i))).run (.replicate table.size none)).2.map (·.getD false)
where
  visit : Slot → StateM (Array (Option Bool)) Bool
    | .primitive _ => return false
    | .ref i => do
      if let some known := (← get)[i]! then return known
      -- Whatever comes back to this entry, while its parts are looked at, contains itself.
      modify (·.set! i (some true))
      let parts : Array Slot := match table[i]! with
        | .opt t | .vec t => #[t]
        | .record fields | .variant fields => fields.map (·.2)
        | _ => #[]
      let found := (← parts.mapM visit).contains true
      modify (·.set! i (some found))
      return found

mutual

/-- Where the value at `pos` ends, or `none` if it has more levels than there is `room` for. This is one more than the levels that it can have: a case needs
that one, and it is all that it needs if there is nothing of this kind in it. So each of the others leaves it. -/
partial def endWithin (room : Nat) (input : Input) (unbounded : Array Bool) (t : Slot) (pos : Nat) : Option Nat :=
  let bounded (t : Slot) (pos : Nat) := match skip input t 0 pos storedFuel with
    | .ok pos _ => some pos
    | .error _ => none
  match t with
  | .primitive _ => bounded t pos
  | .ref i => if !unbounded[i]! then bounded t pos else match input.table[i]! with
    | .opt t => match readByte input.bytes pos with
      | .ok 1 pos => endWithin room input unbounded t pos
      | .ok _ pos => some pos
      | .error _ => none
    | .vec t => match readCount input.bytes pos with
      | .ok 0 pos => some pos
      | .ok n pos => if room ≤ 1 then none else elementsWithin (room - 1) input unbounded t n pos
      | .error _ => none
    | .record fields => if room ≤ 1 then none else fields.foldlM (init := pos) fun pos (_, t) => endWithin (room - 1) input unbounded t pos
    | .variant alternatives => if room = 0 then none else match readNat input.bytes pos with
      | .ok index pos => alternatives[index]?.bind fun (_, t) => caseWithin (room - 1) input unbounded t pos
      | .error _ => none
    | _ => bounded t pos

/-- The same for what a case has. Its arguments are a record, which belongs to it, also if that is an option now. -/
partial def caseWithin (room : Nat) (input : Input) (unbounded : Array Bool) (t : Slot) (pos : Nat) : Option Nat := match t with
  | .primitive _ => endWithin room input unbounded t pos
  | .ref i => match input.table[i]! with
    | .record fields => fields.foldlM (init := pos) fun pos (_, t) => endWithin room input unbounded t pos
    | .opt t => match readByte input.bytes pos with
      | .ok 1 pos => caseWithin room input unbounded t pos
      | .ok _ pos => some pos
      | .error _ => none
    | _ => endWithin room input unbounded t pos

partial def elementsWithin (room : Nat) (input : Input) (unbounded : Array Bool) (t : Slot) (n pos : Nat) : Option Nat :=
  if n = 0 then some pos else match endWithin room input unbounded t pos with
    | some pos => elementsWithin room input unbounded t (n - 1) pos
    | none => none

end

/-- An earlier type of the values, and what becomes of a value that has it: a clause `from (old : Old) => convert old`. -/
structure Former (α : Type) where
  {Old : Type}
  [type : CandidType Old]
  convert : Old → α

/-- How a structure in stable memory reads and writes its values. -/
structure Stored (α : Type) where
  /-- The name of the structure, for errors. -/
  name : String := ""
  /-- The number of the last generation, as the bytes that begin a value. -/
  number : ByteArray
  /-- Has this generation no values yet? Then the first one has to be noted. -/
  isFirst : Bool := false
  /-- A reader for each generation. -/
  readers : Array (Reader α)
  /-- If the type contains itself, a test whether the bytes of a value have more than `maxLevels`. -/
  isTooDeep? : Option (ByteArray → Bool) := none
  deriving Inhabited

namespace Stored

/-! ## At the start of the program -/

/-- Does a program bring a type back that values had before the last one? -/
inductive Again where
  | no
  /-- It is an earlier version, which reads the values as they were. Those since then are forgotten. -/
  | back
  /-- It is a new version with this type. -/
  | new (type : String)
  deriving BEq

/-- What a program makes of the generations that it finds. -/
structure Opened (α : Type) where
  stored : Stored α
  /-- What is to be kept of the generations. The last one has the type that values have now. -/
  generations : Array Generation
  /-- The types of the clauses that are for no generation. -/
  unused : List String
  again : Again := .no

/-- A clause of the program. -/
private structure Clause (α : Type) where
  known : Schema.Known
  reader : Reader α

/-- A type for a message, with so much of it that it does not look like one of `others` or of `more`. If one of `others` has the same fields, it also says
what is different: a default value or a condition. -/
private def shownType (type : Schema.Known) (others more : List Schema.Known := []) : String :=
  let depth := (others ++ more).foldl (init := 3) fun depth other => max depth (type.depthApart type.type other other.type)
  let difference? := others.findSome? fun other => (other.differences? type).bind (·[0]?)
  type.shown type.type depth ++ difference?.elim "" (s!", {·}")

/-- What helps if values cannot be read. -/
private inductive Help where
  /-- Nothing but what the message says already. -/
  | none
  /-- The message tells of the clauses for other values, unless it has named one already. -/
  | clause (others : Bool := true)
  /-- There cannot be a clause for them alone. The version before this one can read them, and if it writes them again, it says what they are. -/
  | rewrite
  /-- Values have the type of these again, so there cannot be a clause for them at all, unless the type becomes another one. -/
  | rewriteOrOtherType
  /-- The same, but what the version before this one would write lacks something. -/
  | otherType

/-- Why the values of a generation cannot be read. -/
private structure Obstacle where
  /-- The generation at which it comes up: theirs, or a later one, whose values they count as since an upgrade. -/
  generation : Nat
  why : String
  help : Help

/-- What a program would make of generations. The last one has the type that values have now. -/
private structure Plan (α : Type) where
  generations : Array Generation
  types : Array Schema.Known
  readers : List (Except Obstacle (Reader α))
  /-- The clauses of the program, each with whether there is a generation that it is for. -/
  clauses : List (Clause α × Bool)

/-- What a program says about its values. In `version` its types are numbers, and `clauses` has each clause with the number of its type. -/
private structure Program (α : Type) where
  now : Schema.Known
  own : Reader α
  clauses : List (Nat × Clause α)
  version : History.Version
  /-- `Schema.Known.lost?`, for three types with these numbers. -/
  loses : Nat → Nat → Nat → Bool

/-- What the program makes of the generations that it finds, or of the first of them. These are what `past` is about. -/
private def Program.plan (program : Program α) (generations : Array Generation) (types : Array Schema.Known) (past : List History.Version) : Plan α :=
  let { now, own, clauses, version, loses } := program
  let history := History.add version past
  let last := history.length - 1
  let types := (types.extract 0 last).push now
  let isUnused (type : Nat) : Bool := !history.any (·.type == type)
  -- From the last generation to the first. The first of the `readers` is that of the one after `i`.
  let rec back (i : Nat) (readers : List (Except Obstacle (Reader α))) : List (History.Version × History.Way) → List (Except Obstacle (Reader α))
    | [] => readers
    | ({ type, clauses := earlier }, way) :: before =>
      let known := types[i]!
      let stop (help : Help) (why : String) : Except Obstacle (Reader α) := .error { generation := i, why, help }
      -- Clauses can be for other values than the author thinks. If a program with the type of these had the same one, it is for values that were older then.
      -- It is also clear if there is one for these, or if values have their type now, so that there cannot be one.
      let others := if type == version.type || version.clauses.contains type then [] else clauses.filter (!earlier.contains ·.1)
      -- One that is almost right is a mistake, also if these could stay without it. Nobody would see that it is for none. If it is for others that there are,
      -- it counts only if these are the last ones: what was before that has become another type since then.
      let mistake? := (others.filter fun (type, _) => i + 1 == last || isUnused type).findSome? fun (_, c) => (known.differences? c.known).bind (·[0]?)
      -- One can be for a version that would come between this one and the next one, and that this canister did not have there. These would be such values then.
      let next := types[i + 1]?.getD now
      let skipped? := others.find? fun (type, c) =>
        -- There can have been several versions before that one. What is `Reserved` in the next version can have been so in others before it, and then it can
        -- have been left out. And a field can have come with a default value that it does not have any more. (If this canister had the type of the clause, a
        -- field that only that type has is rather one that has been given up since.)
        let canCome := known.changeTo c.known next.reserved (hadDefaults := isUnused type) matches .ok _
        -- If this canister had a next version, the type has to fit between the two. If it differs from that one only in default values or conditions, the clause
        -- is about these, which no value here has ever had.
        canCome && (i + 1 == last || isUnused type && (c.known.differences? next).isNone && (c.known.changeTo next matches .ok _))
      let reader := match way, mistake? with
        | .own, _ => .ok own
        | .clause, _ => match clauses.lookup type with
          | some c => .ok c.reader
          | none => stop .none "unreachable: there is a clause for them"
        | _, some difference => stop .none s!"a clause `from (old : …)` has a type with the same fields, but {difference}. It has to be the type that they \
            had. If it is for the values of another version, add one for these{if known.schema.conditions.all (·.2.isOfContainer) then "" else
            ". If the proofs of that type cannot be written any more, upgrade to a version without them first"}"
        | .needsClause, _ => stop .clause "an earlier version had a clause `from (old : …) => …` for them, which is needed for as long as they are there"
        | .unclear, _ => stop .rewriteOrOtherType "by a clause `from (old : …) => …` they have become others since then, and now values have their type \
            again. So it is not clear what they are"
        | .older, _ => stop .rewrite "by a clause `from (old : …) => …` they have become others since then, which had their type again. So it is not clear \
            for which of the two a clause for this type is"
        | .dropped, _ =>
          let part := ((types.extract (i + 1) last).findSome? (known.lost? · now)).getD []
          let why := s!"a version since then has given up {part.shown} (`Reserved`), and now"
          if type == version.type then stop .otherType s!"{why} values have their type again. So it is not clear whether they are as they were"
          else stop .clause s!"{why} there is a place for it again. So it is not clear whether that is for the same"
        | way, _ => match known.changeTo types[i + 1]! with
          | .error losses => stop .clause ("; ".intercalate losses)
          | .ok step =>
            if !(way matches .next) then
              stop .clause "because of a clause `from (old : …) => …` of an earlier version they can mean something else than the values of this one. So \
                they need a clause as well"
            else match skipped? with
              | some (_, c) => stop (.clause false) s!"a clause `from (old : …) => …` is for values of the type {shownType c.known [known]}. They would have \
                  had it if a version with that type had been in between. So it is not clear whether they need a clause as well"
              | none => (readers.headD (.ok own)).map (.before step)
      back (i - 1) (reader :: readers) before
  -- The last generation is a new one, or it gets those of the clauses that it did not have.
  let isNew := past.length < history.length
  let noted := if isNew then [] else past.head?.elim [] (·.clauses)
  let new := (clauses.filter fun (type, _) => !noted.contains type).map (·.2.known.schema)
  let generations := generations.extract 0 past.length
  let generations := if isNew then generations.push { schema := now.schema } else generations
  { generations := generations.modify last fun g => { g with clauses := g.clauses ++ new }
    types, clauses := clauses.map fun (type, c) => (c, !isUnused type)
    readers := back last [] (history.zip (History.ways loses version [] history)) }

namespace Plan
variable (plan : Plan α)

/-- The types of the clauses that are for no generation. -/
private def unused : List String := plan.clauses.filterMap fun (c, isUsed) => if isUsed then none else some (shownType c.known plan.types.toList)

/-- What helps with the last values that cannot be read, if there are some, and at which generation that comes up. -/
private def help? (hasValues : Nat → Bool) : Option (Nat × Help) :=
  plan.readers.zipIdx.reverse.findSome? fun (reader, i) => match reader with
    | .ok _ => none
    | .error { generation, help, .. } => if hasValues i then some (generation, help) else none

/-- What to say if there are values that cannot be read. If it would ask for a clause: are clauses `enough`? -/
private def obstacle? (hasValues : Nat → Bool) (enough : Unit → Bool) : Option String :=
  plan.readers.zipIdx.reverse.findSome? fun (reader, i) => match reader with
    | .ok _ => none
    | .error { generation, why, help } =>
      if !hasValues i then none else
      let (type, wanted) := (plan.types[i]!, plan.types[generation]!)
      let own := plan.clauses.map (·.1.known)
      let since := if generation = i then "" else s!", and since an upgrade they count as values of the type {shownType wanted [type] own}"
      let another := "the type another one, with one more field, which can be a `Reserved` one, or with a structure around it"
      let undone := if ((List.range plan.types.size).drop (generation + 1)).any hasValues then "" else
        ". Or, if this version is one of that time again, leave out the clauses for types since then: nothing is left of what was written since, so they \
          are what they were"
      let writeAgain := ". If the old version reads all values as they should be, let it write all of them again first: what it has no place for is lost then."
      let help : String := match help with
        | .none => if generation = i then "" else ". The type of the clause has to be the second one of these"
        | .clause others => if !enough () then s!". Other values have the type that values have now, or count as values of it. So make {another}. Then a \
            clause `from (old : T) => …` for {if generation = i then "each of the two types" else "the second one of these types, and one for the type that \
            values have now,"} says how to make a new value of such a one" else
          -- One for the type that they had would not do if values have it again, or if there is one already. And if there is one that seems to be for the
          -- right type, it has to be said what is wrong with it.
          let mentioned := plan.clauses.filter fun (c, isUsed) => others && !isUsed || (wanted.differences? c.known).isSome
          s!". A clause `from (old : T) => …` after the declaration, where T is {if generation = i then "the type that they had" else
            "the second one of these types"}, says how to make a new value of such a one" ++
            if mentioned.isEmpty then "" else
              s!". Those that there are have other types: {"; ".intercalate (mentioned.map (shownType ·.1.known [wanted] [type]))}"
        -- Nothing tells a program which type a value was written with. So it can only write all of them, and not just these.
        | .rewrite => s!"{writeAgain} Otherwise let a version in between do so, one that reads all of them as they should be and has no clause for this type"
        | .rewriteOrOtherType => s!"{writeAgain} Otherwise, for instance if it was a mistake, make {another}. Then a clause can say what they are{undone}"
        | .otherType => s!". Make {another}. Then a clause can say what they are{undone}"
      some s!"{why}. They have the type {shownType type [] (wanted :: own)}{since}{help}"

private def opened (hasValues : Nat → Bool) : Opened α :=
  let { table, type, .. } := plan.types.back!
  let common : Common := { memory := .new [], dear := 0, strict := true }
  -- There is room for the values that follow the number, or it would have to grow many times.
  let number := pushNat (plan.generations.size - 1) (.emptyWithCapacity 64)
  { generations := plan.generations.mapIdx fun i g => { g with empty := !hasValues i }
    stored := {
      number
      isFirst := !hasValues (plan.generations.size - 1)
      readers := (plan.readers.map fun
        | .ok reader => reader
        | .error { why, .. } => fun _ _ => Reader.fail why).toArray
      isTooDeep? :=
        let unbounded := unbounded table
        let isUnbounded := match type with
          | .ref i => unbounded[i]!
          | .primitive _ => false
        if !isUnbounded then none else some fun bytes => (endWithin (maxLevels + 1) { bytes, table, common, room := 0 } unbounded type number.size).isNone }
    unused := plan.unused }

end Plan

/-- Looks at the generations of a structure. `used` says which of them still have values. That takes a look at every entry, so it can be left out. Then a
generation counts as one with values, unless the directory says that it is empty. If the program could not read all of these, the answer is `none`, and
the caller has to look at the entries. With `used` this is an error, which says why.

This runs once for each structure. So a canister does not need a copy of it for each type of values. -/
@[nospecialize] def «open» [CandidType α] (generations : Array Generation) (former : List (Former α) := []) (used : Option (Array Bool) := none) :
    Except String (Option (Opened α)) := do
  let now ← (Schema.of (CandidType.type α)).read
  let clauses : List (Clause α) ← former.mapM fun f => do
    let known ← (Schema.of f.type.type).read
    return { known, reader := .ofType known (f.type.decode.map f.convert) }
  let types ← generations.mapM (·.schema.read)
  let noted ← generations.mapM (·.clauses.mapM (·.read))
  -- Two types that are the same have the same number: the place of the first one.
  let all := types ++ (noted.toList.flatten ++ clauses.map (·.known)).toArray |>.push now
  let number (type : Schema.Known) : Nat := (all.findIdx? type.same).getD all.size
  let past : List History.Version := (types.zip noted).foldl (init := []) fun past (type, clauses) =>
    { type := number type, clauses := clauses.map number } :: past
  let version : History.Version := { type := number now, clauses := clauses.map (number ·.known) }
  let program : Program α := {
    now, own := .ofType now CandidType.decode, version, clauses := version.clauses.zip clauses, loses := fun s t u => (all[s]!.lost? all[t]! all[u]!).isSome }
  let attempt (hasValues : Nat → Bool) : Except String (Opened α) := do
    -- If one adds each clause that an error asks for, one after the other, is that enough in the end? Not if there are values with the type of the program
    -- in the way, for which there cannot be a clause: they are `Way.unclear` or `Way.dropped`, or would be with the others.
    let rec enough (program : Program α) : (steps : Nat) → Bool
      | 0 => true
      | steps + 1 => match (program.plan generations types (History.goBack hasValues program.version past)).help? hasValues with
        | some (i, .clause _) =>
          let clause : Nat × Clause α := (number types[i]!, { known := types[i]!, reader := fun _ _ => Reader.fail "" })
          enough { program with clauses := clause :: program.clauses, version.clauses := clause.1 :: program.version.clauses } steps
        | some (_, .rewriteOrOtherType) | some (_, .otherType) => false
        | _ => true
    let kept := History.goBack hasValues version past
    let plan := program.plan generations types kept
    if let some why := plan.obstacle? hasValues fun _ => enough program generations.size then throw why
    let isNew := kept.head?.any (·.type != version.type)
    let again : Again := if kept.length < past.length then .back
      else if isNew && past.any (·.type == version.type) then .new (shownType now) else .no
    return { plan.opened hasValues with again }
  match used with
  | some used => return some (← attempt fun i => used[i]?.getD false)
  | none => return (attempt fun i => generations[i]?.any (!·.empty)).toOption

/-- What is wrong with the types of a declaration, whatever values there are. With the number of the clause, if it is about one. -/
def problem? [CandidType α] (former : List (Former α)) : Option (Option Nat × String) :=
  let find : Except (Option Nat × String) (Option (Option Nat × String)) := do
    let now ← (Schema.of (CandidType.type α)).read.mapError (none, ·)
    let clauses ← former.zipIdx.mapM fun (f, i) => (Schema.of f.type.type).read.mapError (some i, ·)
    if let some (_, condition) := now.schema.conditions.find? fun (_, condition) => condition.key.contains Derive.unknown then
      return some (none, s!"Nobody could see in a later version whether this condition on the values is still the same, since something in it has no \
        text: {condition.shown}. A value has a text if its type has a `CandidType` instance")
    return clauses.zipIdx.findSome? fun (clause, i) =>
      if clause.same now then
        some (some i, "The old values have the type that values have now. The type is all that tells the ones from the others. If a field means \
          something else now, give it another name")
      else if (clauses.take i).any clause.same then some (some i, "There is a clause for this type already")
      else none
  match find with
  | .ok problem? => problem?
  | .error (clause?, why) => some (clause?, s!"Candid has no such type: {why}. Is there a reference to a `oneway` method in it? Such a method has no \
      result, as in `MethodRef .oneway (Nat → Unit)`")

/-! ## Values -/

/-- The bytes of a value. -/
@[inline] def write [CandidType α] (stored : Stored α) (a : α) : ByteArray := CandidType.encode a stored.number

/-- Do the bytes that `write` has made have too many levels for `read`? -/
def isTooDeep (stored : Stored α) (bytes : ByteArray) : Bool := stored.isTooDeep?.any (· bytes)

/-- The value that has these bytes. -/
def read (stored : Stored α) (bytes : ByteArray) : Except Unreadable α :=
  -- The number is one byte, unless there are more than 128 generations.
  let first := if h : 0 < bytes.size then bytes[0] else 128
  if h : first.toNat < stored.readers.size ∧ first < 128 then stored.readers[first.toNat] bytes 1
  else match readNat bytes 0 with
    | .error e => .error (.malformed e)
    | .ok number pos => match stored.readers[number]? with
      | some reader => reader bytes pos
      | none => Reader.fail s!"there is no generation {shown number}"

/-- No generation has a number that takes more bytes. -/
def maxNumberSize : Nat := 10

/-- The number of a value's generation. The first `maxNumberSize` bytes are enough for it. -/
def generationOf (bytes : ByteArray) : Option Nat := match readNat bytes 0 with
  | .ok number _ => some number
  | .error _ => none

end Stored
end IC.Candid

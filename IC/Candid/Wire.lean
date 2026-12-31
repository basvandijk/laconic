import Std.Data.HashMap.Basic
import IC.Principal
import IC.Candid.Ty

/-!
The sender's side of a Candid message: its type table, and its values at the types that
table gives them.

A message says what its values are, and a receiver reads them at the types it expects.
This file is what does not depend on the receiver: numbers and texts as bytes, the header
(`readHeader`), and passing over a value that the receiver does not want (`skip`).
`IC.Candid.Decode` reads values into Lean types.

The rules are those of dfinity's reference implementation, `Candid.Wire`, whose errors
these functions give: the same one, at the same byte. Some of the code is from there too,
with changes, above all what reads the type table. The differences are of cost. The
reference defines what a message means, on lists. This has to answer anybody's message
within the instructions a canister has for one, so nothing here takes more than about
linear time, whatever the bytes are.
-/

namespace IC.Candid

open _root_.Candid (Primitive Annotation Slot FieldId DecodeError Rejection)

/-! ## Numbers, texts and identities -/

/-- What was read, and where the next item starts. -/
inductive Read (α : Type) where
  | ok (value : α) (next : Nat)
  | error (e : DecodeError)
  deriving Inhabited

@[inline] def Read.map (f : α → β) : Read α → Read β
  | .ok a pos => .ok (f a) pos
  | .error e => .error e

@[noinline] def Read.fail (position : Nat) (rejection : Rejection) (message : String) : Read α :=
  .error { position, rejection, message }

/-- A number in an explanation. One of a million digits is not written out, which would take long. -/
def shown (n : Int) : String :=
  let bits := n.natAbs.log2
  if bits < 256 then toString n else s!"about {if n < 0 then "-" else ""}2^{bits}"

@[inline] def readByte (bs : ByteArray) (pos : Nat) : Read UInt8 :=
  if h : pos < bs.size then .ok bs[pos] (pos + 1)
  else .fail pos .endOfInput "unexpected end of input"

/-- Where the last byte of the LEB128 number at `pos` is, if it is there. -/
def lebEnd (bs : ByteArray) (pos : Nat) : Option Nat :=
  if h : pos < bs.size then if bs[pos] < 128 then some pos else lebEnd bs (pos + 1) else none
termination_by bs.size - pos

/-- The number whose LEB128 digits are the bytes `from ≤ i < to`. It is put together from
halves, because adding digit after digit to a long number takes quadratic time. -/
def lebDigits (bs : ByteArray) (start stop : Nat) : Nat :=
  if h : stop - start ≤ 8 then (small start 0 0).toNat
  else
    let middle := (start + stop) / 2
    lebDigits bs start middle + lebDigits bs middle stop <<< (7 * (middle - start))
termination_by stop - start
where
  small (i : Nat) (shift acc : UInt64) : UInt64 :=
    if h : i < stop ∧ i < bs.size then small (i + 1) (shift + 7) (acc ||| ((bs[i].toUInt64 &&& 127) <<< shift))
    else acc
  termination_by stop - i

/-- Reads a LEB128 number. If its digits have at most 63 bits, `short` gets them, their bits and where they end. If
they have more, or if the input ends, it is `long`. -/
@[inline] def readShort (bs : ByteArray) (pos : Nat) (short : (digits bits : UInt64) → (next : Nat) → Read α)
    (long : Unit → Read α) : Read α :=
  if pos < bs.size then go pos.toUSize 0 0 else long ()
where
  @[specialize] go (i : USize) (digits bits : UInt64) : Read α :=
    if h : i < bs.usize then
      let b := bs.uget i (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.1 h) (by simp [ByteArray.usize, Nat.mod_le]))
      let digits := digits ||| ((b &&& 127).toUInt64 <<< bits)
      if b < 128 then short digits (bits + 7) (i + 1).toNat
      else if bits < 56 then go (i + 1) digits (bits + 7)
      else long ()
    else long ()
  termination_by 64 - bits.toNat
  decreasing_by simp_all [UInt64.lt_iff_toNat_lt]; omega

/-- An unsigned LEB128 number of any size. -/
def readNat (bs : ByteArray) (pos : Nat) : Read Nat :=
  readShort bs pos (fun digits _ next => .ok digits.toNat next) fun _ =>
    match lebEnd bs pos with
    | some last => .ok (lebDigits bs pos (last + 1)) (last + 1)
    | none => .fail pos .endOfInput "LEB128 runs past the end of the input"

/-- How many items follow. Nobody can read 2^63 of them, so a larger number means the same. It could have a million
digits, and to count down from it would take long. -/
def readCount (bs : ByteArray) (pos : Nat) : Read Nat :=
  readShort bs pos (fun digits _ next => .ok digits.toNat next) fun _ => (readNat bs pos).map (min (2 ^ 63 - 1))

/-- A signed LEB128 number of any size: its digits, with bit 6 of the last as the sign. -/
def readInt (bs : ByteArray) (pos : Nat) : Read Int :=
  readShort bs pos
    (fun digits bits next =>
      -- The sign is moved to the highest bit and back.
      let unused := 64 - bits
      .ok ((digits <<< unused).toInt64 >>> unused.toInt64).toInt next) fun _ =>
    match lebEnd bs pos with
    | some last =>
      let digits := lebDigits bs pos (last + 1)
      .ok (if bs.get! last < 64 then digits else (digits : Int) - (1 <<< (7 * (last + 1 - pos)) : Nat)) (last + 1)
    | none => .fail pos .endOfInput "SLEB128 runs past the end of the input"

@[noinline] def Read.short (pos size : Nat) : Read α := .fail pos .endOfInput s!"{shown size} bytes run past the end of the input"

@[inline] def readUInt8 (bs : ByteArray) (pos : Nat) : Read UInt8 :=
  if h : pos < bs.size then .ok bs[pos] (pos + 1) else .short pos 1

@[inline] def readUInt16 (bs : ByteArray) (pos : Nat) : Read UInt16 :=
  if h : pos + 2 ≤ bs.size then .ok (bs[pos].toUInt16 ||| (bs[pos + 1].toUInt16 <<< 8)) (pos + 2)
  else .short pos 2

@[inline] def readUInt32 (bs : ByteArray) (pos : Nat) : Read UInt32 :=
  if h : pos + 4 ≤ bs.size then
    .ok (bs[pos].toUInt32 ||| (bs[pos + 1].toUInt32 <<< 8) ||| (bs[pos + 2].toUInt32 <<< 16) ||| (bs[pos + 3].toUInt32 <<< 24)) (pos + 4)
  else .short pos 4

@[inline] def readUInt64 (bs : ByteArray) (pos : Nat) : Read UInt64 :=
  if h : pos + 8 ≤ bs.size then
    .ok (bs[pos].toUInt64 ||| (bs[pos + 1].toUInt64 <<< 8) ||| (bs[pos + 2].toUInt64 <<< 16) ||| (bs[pos + 3].toUInt64 <<< 24)
      ||| (bs[pos + 4].toUInt64 <<< 32) ||| (bs[pos + 5].toUInt64 <<< 40) ||| (bs[pos + 6].toUInt64 <<< 48)
      ||| (bs[pos + 7].toUInt64 <<< 56)) (pos + 8)
  else .short pos 8

def readBool (bs : ByteArray) (pos : Nat) : Read Bool :=
  match readByte bs pos with
  | .ok 0 next => .ok false next
  | .ok 1 next => .ok true next
  | .ok b _ => .fail pos .notABool s!"bool {b}, neither 0 nor 1"
  | .error e => .error e

/-- A length, then that many bytes. -/
def readBlob (bs : ByteArray) (pos : Nat) : Read ByteArray :=
  match readNat bs pos with
  | .ok size start => if start + size ≤ bs.size then .ok (bs.extract start (start + size)) (start + size) else .short start size
  | .error e => .error e

def readText (bs : ByteArray) (pos : Nat) : Read String :=
  match readBlob bs pos with
  | .ok bytes next => match String.fromUTF8? bytes with
    | some text => .ok text next
    | none => .fail pos .textNotUtf8 "text is not UTF-8"
  | .error e => .error e

/-- A flag that says that a reference follows. The other flag, for a reference that is sent
beside the message, is not in use on the Internet Computer. -/
@[inline] def readFlag (bs : ByteArray) (pos : Nat) (next : Nat → Read α) : Read α :=
  match readByte bs pos with
  | .ok 1 start => next start
  | .ok 0 _ => .fail pos .opaqueReference "opaque reference"
  | .ok flag _ => .fail pos .notAReferenceFlag s!"reference flag {flag}, neither 0 nor 1"
  | .error e => .error e

/-- A principal, or a reference to a service, which is its principal. -/
def readPrincipal (bs : ByteArray) (pos : Nat) : Read Principal :=
  readFlag bs pos fun pos => match readNat bs pos with
    | .ok size start =>
      if h : size ≤ _root_.Candid.maxPrincipalLength then
        if start + size ≤ bs.size then
          .ok ⟨bs.extract start (start + size), by simp only [ByteArray.size_extract]; omega⟩ (start + size)
        else .short start size
      else .fail pos .principalTooLong s!"a principal of {shown size} bytes, more than {_root_.Candid.maxPrincipalLength}"
    | .error e => .error e

/-- A reference to a method: its canister and its name. -/
def readMethod (bs : ByteArray) (pos : Nat) : Read (Principal × String) :=
  readFlag bs pos fun pos => match readPrincipal bs pos with
    | .ok canister pos => (readText bs pos).map (canister, ·)
    | .error e => .error e

/-! ## The type table -/

/-- An entry of a message's type table. -/
inductive Entry where
  | opt (t : Slot)
  | vec (t : Slot)
  /-- Fields in ascending order. -/
  | record (fields : Array (FieldId × Slot))
  /-- Alternatives in ascending order. A value has its alternative's place among them. -/
  | variant (alternatives : Array (FieldId × Slot))
  | func (arguments results : Array Slot) (annotations : Array Annotation)
  /-- Methods in ascending order of their names. -/
  | service (methods : Array (String × Slot))
  /-- A type of a later version of Candid: its opcode, and the bytes that came with it. -/
  | future (opcode : Int) (data : ByteArray)
  deriving Inhabited

abbrev Table := Array Entry

/-- A message's header: its type table, the types of its values, and where they start. -/
structure Header where
  table : Table
  types : Array Slot
  start : Nat
  deriving Inhabited

/-- A reader of the header. Its state is the position. -/
abbrev HeaderM := ReaderT ByteArray (StateT Nat (Except DecodeError))

namespace HeaderM

@[inline] def read (f : ByteArray → Nat → Read α) : HeaderM α := fun bs pos =>
  match f bs pos with
  | .ok a next => .ok (a, next)
  | .error e => .error e

def fail (position : Nat) (rejection : Rejection) (message : String) : HeaderM α :=
  throw { position, rejection, message }

/-- A count, then that many items, each at least a byte: a count that is too large fails
when the input ends. The array gets its room at once. If it grew, it could get twice as much. -/
@[specialize] partial def array [Inhabited α] (item : HeaderM α) : HeaderM (Array α) := do
  let rec go (n : Nat) (items : Array α) : HeaderM (Array α) := do
    if n = 0 then return items else go (n - 1) (items.push (← item))
  let n ← read readCount
  go n (.emptyWithCapacity (min n ((← readThe ByteArray).size - (← get))))

/-- The type of a value: a primitive one's opcode, or the index of a table entry, which has
yet to be checked. -/
def slot : HeaderM Slot := do
  let start ← get
  let op ← read readInt
  if 0 ≤ op then return .ref op.toNat
  match Primitive.ofOpcode? op with
  | some p => return .primitive p
  | none => fail start .notATypeReference s!"opcode {shown op} where a primitive type or a table index belongs"

/-- Fields in strictly ascending order. -/
def fields : HeaderM (Array (FieldId × Slot)) := do
  let start ← get
  let fields ← array do
    let start ← get
    let id ← read readNat
    -- Not `id < UInt32.size`: Lean's compiler makes a number as large as that from a text, each time it is needed.
    unless id.toUInt32.toNat = id do fail start .fieldIdTooLarge s!"field id {shown id} does not fit in 32 bits"
    return (id.toUInt32, ← slot)
  unless ascending (·.1 < ·.1) fields 1 do
    fail start .fieldsOutOfOrder "fields not in strictly ascending id order"
  return fields
where
  @[specialize] ascending {α : Type} [Inhabited α] (lt : α → α → Bool) (xs : Array α) (i : Nat) : Bool :=
    if h : i < xs.size then lt xs[i - 1] xs[i] && ascending lt xs (i + 1) else true
  termination_by xs.size - i

def entry : HeaderM Entry := do
  let start ← get
  let op ← read readInt
  match (-op).toNat with
  | 18 => return .opt (← slot)
  | 19 => return .vec (← slot)
  | 20 => return .record (← fields)
  | 21 => return .variant (← fields)
  | 22 =>
    let arguments ← array slot
    let results ← array slot
    have : Inhabited Annotation := ⟨.query⟩
    let annotations ← array do
      let start ← get
      let code ← read readByte
      match Annotation.ofCode? code with
      | some annotation => return annotation
      | none => fail start .unknownAnnotation s!"unknown function annotation {code}"
    return .func arguments results annotations
  | 23 =>
    let start ← get
    let methods ← array do return (← read readText, ← slot)
    unless fields.ascending (·.1 < ·.1) methods 1 do
      fail start .methodsOutOfOrder "methods not in strictly ascending name order"
    return .service methods
  | _ =>
    if (Primitive.ofOpcode? op).isSome then fail start .primitiveInTable s!"primitive type {op} in the type table"
    else if op < -24 then return .future op (← read readBlob)
    else fail start .notAType s!"opcode {shown op} is not a type"

end HeaderM

/-- Is the entry a type, in a table of `table`'s size? Its references have to be entries of
the table, a method has to be a function, and a function has at most one annotation (each
says how it is called), which allows no results if it is `oneway`. -/
def Entry.wellFormed (table : Table) : Entry → Bool
  | .opt t | .vec t => isType t
  | .record fs | .variant fs => fs.all fun (_, t) => isType t
  | .func arguments results annotations => arguments.all isType && results.all isType
    && annotations.size ≤ 1 && (annotations[0]? != some .oneway || results.isEmpty)
  | .service ms => ms.all fun (_, t) => match t with
    | .ref i => match table[i]? with
      | some (.func ..) => true
      | _ => false
    | _ => false
  | .future .. => true
where
  isType : Slot → Bool
    | .primitive _ => true
    | .ref i => i < table.size

/-- Reads and checks the header of a message. -/
def readHeader (bs : ByteArray) : Except DecodeError Header := do
  let ((entries, types), start) ← ((do
    for b in _root_.Candid.magic do
      let start ← get
      unless (← HeaderM.read readByte) == b do
        HeaderM.fail start .missingMagicNumber "not a Candid message: the magic number is not DIDL"
    let entries ← HeaderM.array (do return (← HeaderM.entry, ← get))
    let types ← HeaderM.array HeaderM.slot
    return (entries, types) : HeaderM (Array (Entry × Nat) × Array Slot)).run bs).run 0
  let table := entries.map (·.1)
  if let some i := table.findIdx? (!·.wellFormed table) then
    -- An entry is kept with where it ends, which is where the next one starts.
    let position := if i = 0 then firstEntry else (entries[i - 1]?.map (·.2)).getD 0
    throw { position, rejection := .malformedTable, message := s!"the type table is not well formed at entry {i}" }
  if let some i := types.findIdx? (!Entry.wellFormed.isType table ·) then
    throw { position := argumentPosition ((entries.back?.map (·.2)).getD firstEntry) i, rejection := .unresolvedArgument,
            message := s!"the type of argument {i} does not resolve" }
  return { table, types, start }
where
  after (pos : Nat) : Nat := match readNat bs pos with | .ok _ next => next | .error _ => pos
  firstEntry : Nat := after 4
  /-- Where the type of argument `i` is, given where the table ends. -/
  argumentPosition (tableEnd : Nat) (i : Nat) : Nat :=
    i.repeat (fun pos => match readInt bs pos with | .ok _ next => next | .error _ => pos) (after tableEnd)

/-! ## What values are read from -/

/-- A type, and the table it refers to. -/
structure ClosedType where
  table : Table
  type : Slot
  deriving Inhabited

/-- What is known of questions whether an entry of one table is a subtype of an entry of another (`answer`). 0 is no.
`place + 1` says that the question was put at this place among the open ones. If it is not there any more, the answer is
yes. -/
abbrev Answers := Std.HashMap Nat Nat

/-- A type that references are expected to have, and what is known of the message's types and those in this one. -/
structure Expected where
  type : Ty
  closed : ClosedType
  answers : IO.Ref Answers

/-- What has been found out about the types of a message, for its references. The types that they are expected to have
are few. -/
abbrev Memory := IO.Ref (List Expected)

/-- This is `unsafeBaseIO (IO.mkRef expected)` without its closure. The attributes keep the compiler from making one memory
for all messages. -/
@[noinline, never_extract] unsafe def Memory.make (expected : List Expected) : Memory := (IO.mkRef expected (unsafeCast ())).val

@[implemented_by Memory.make] opaque Memory.new (expected : List Expected) : Memory

/-- What is the same for all values of a message, and seldom needed. (It is not in `Input`, since that would then have a
size that few other objects have. The heap has blocks for each size, and a message pays for each block that it touches.) -/
structure Common where
  memory : Memory
  /-- When no more values than these may be read, what can take room in the heap without bytes counts for more: a `null`
  that is an element of a vector, and a record without bytes, for 14 more (`charge`); a record for 3 for each field of
  its structure, and the `some` around a value that was sent without an option for 3 (`chargeObject`). -/
  dear : Nat
  /-- Is a value that does not fit in an `opt` an error, and not `none`, and are equal keys in a map an error? It is so for the state
  of a canister, of which nothing may get lost unseen. -/
  strict : Bool

/-- What the values of a message are read from. -/
structure Input where
  bytes : ByteArray
  table : Table
  common : Common
  /-- How many elements a vector may make room for before it has read them. -/
  room : Nat

/-- What is left of `fuel` when `n` `null`s or records without bytes have been charged for, beside what they count for
anyway. (So the byte of an option or a variant is enough for an empty record in it, if its structure has no fields.) -/
@[noinline] def Input.charge (input : Input) (n fuel : Nat) : Nat := fuel - 14 * (n - (fuel - input.common.dear))

/-- What is left of `fuel` when an object has been charged for: a structure, which has room for all its fields, also for
those that the sender leaves out, or the `some` around a value that was sent without an option. `price` is 3 for each
field, less the 1 that a record counts for anyway. (So one byte is enough for five fields at best.) -/
@[noinline] def Input.chargeObject (input : Input) (price fuel : Nat) : Nat := if fuel ≤ input.common.dear then fuel - price else fuel

/-! ## Skipping values -/

/-- Where a value that was passed over ends, and how many more values may be read. -/
inductive Skipped where
  | ok (pos fuel : Nat)
  | error (e : DecodeError)
  deriving Inhabited

/-- Values of some types take no bytes, so a few bytes can claim to be any number of them.
`fuel` is how many values may still be read, wherever they are in the message. -/
@[noinline] def tooManyValues (position : Nat) : DecodeError :=
  { position, rejection := .tooManyValues, message := "more values than the limit" }

@[noinline] def emptyValue (position : Nat) : DecodeError :=
  { position, rejection := .valueOfEmpty, message := "a value of type empty" }

/-- A record type can contain itself at no cost, and then it has no value. The decoder has
come across one when, at one position, more records are open (`stall`) than there are types. -/
@[noinline] def recordWithoutValue (position : Nat) : DecodeError :=
  { position, rejection := .recordWithoutValue, message := "a record type that contains itself at no cost has no value" }

@[noinline] def notAnOptTag (position : Nat) (tag : UInt8) : DecodeError :=
  { position, rejection := .notAnOptTag, message := s!"option tag {tag}, neither 0 nor 1" }

@[noinline] def variantIndexOutOfRange (position index size : Nat) : DecodeError :=
  { position, rejection := .variantIndexOutOfRange, message := s!"variant index {shown index} past the last of {size} alternatives" }

/-- The size of the primitive's values, if all have the same. -/
def fixedSize? : Primitive → Option Nat
  | .nat8 | .int8 => some 1
  | .nat16 | .int16 => some 2
  | .nat32 | .int32 | .float32 => some 4
  | .nat64 | .int64 | .float64 => some 8
  | _ => none

/-- Passes over a primitive value. -/
def skipPrimitive (bs : ByteArray) (pos : Nat) : Primitive → Read Unit
  | .null | .reserved => .ok () pos
  | .empty => .error (emptyValue pos)
  | .bool => (readBool bs pos).map fun _ => ()
  | .nat => match lebEnd bs pos with
    | some last => .ok () (last + 1)
    | none => .fail pos .endOfInput "LEB128 runs past the end of the input"
  | .int => match lebEnd bs pos with
    | some last => .ok () (last + 1)
    | none => .fail pos .endOfInput "SLEB128 runs past the end of the input"
  | .text => (readText bs pos).map fun _ => ()
  | .principal => (readPrincipal bs pos).map fun _ => ()
  | p => match fixedSize? p with
    | some size => if pos + size ≤ bs.size then .ok () (pos + size) else .short pos size
    | none => .ok () pos

/-- A value of a type of a later version of Candid: two sizes, then as many bytes as the
first one says. -/
def skipFuture (bs : ByteArray) (pos : Nat) : Read Unit :=
  match readNat bs pos with
  | .ok size pos => match readNat bs pos with
    | .ok _ pos => if pos + size ≤ bs.size then .ok () (pos + size) else .short pos size
    | .error e => .error e
  | .error e => .error e

mutual

/-- Passes over the value at `pos`, whose type is `t`. It is checked like any other: a
malformed value makes a malformed message, wherever it is. -/
partial def skip (input : Input) (t : Slot) (stall pos fuel : Nat) : Skipped :=
  if fuel = 0 then .error (tooManyValues pos) else
  let fuel := fuel - 1
  let leaf : Read Unit → Skipped
    | .ok _ pos => .ok pos fuel
    | .error e => .error e
  match t with
  | .primitive p => leaf (skipPrimitive input.bytes pos p)
  | .ref i => match input.table[i]! with
    | .opt t => match readByte input.bytes pos with
      | .ok 0 pos => .ok pos fuel
      | .ok 1 pos => skip input t 0 pos fuel
      | .ok tag _ => .error (notAnOptTag pos tag)
      | .error e => .error e
    | .vec t => match readCount input.bytes pos with
      | .ok n pos => skipElements input t n pos fuel
      | .error e => .error e
    | .record fields =>
      if stall < input.table.size then skipFields input fields 0 pos (stall + 1) pos fuel
      else .error (recordWithoutValue pos)
    | .variant alternatives => match readNat input.bytes pos with
      | .ok index next => match alternatives[index]? with
        | some (_, t) => skip input t 0 next fuel
        | none => .error (variantIndexOutOfRange pos index alternatives.size)
      | .error e => .error e
    | .func .. => leaf ((readMethod input.bytes pos).map fun _ => ())
    | .service _ => leaf ((readPrincipal input.bytes pos).map fun _ => ())
    | .future .. => leaf (skipFuture input.bytes pos)

/-- Passes over `n` elements of a vector. It has to be one function that calls itself last, as Lean
makes a loop only of that. Two functions that call each other would take stack for every element. -/
partial def skipElements (input : Input) (t : Slot) (n pos fuel : Nat) : Skipped :=
  if n = 0 then .ok pos fuel else
  let size := match t with
    | .primitive p => (fixedSize? p).getD 0
    | .ref _ => 0
  if size != 0 && n ≤ fuel && pos + n * size ≤ input.bytes.size then .ok (pos + n * size) (fuel - n) else
  match skip input t 0 pos fuel with
  | .ok pos fuel => skipElements input t (n - 1) pos fuel
  | .error e => .error e

/-- Passes over a record's fields from the one at `next`. The record starts at `start`, and
`stall` counts it among those open there. -/
partial def skipFields (input : Input) (fields : Array (FieldId × Slot)) (next start stall pos fuel : Nat) : Skipped :=
  if h : next < fields.size then
    match skip input fields[next].2 (if pos = start then stall else 0) pos fuel with
    | .ok pos fuel => skipFields input fields (next + 1) start stall pos fuel
    | .error e => .error e
  else .ok pos (if pos = start then input.charge 1 fuel else fuel)

end

end IC.Candid

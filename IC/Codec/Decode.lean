import IC.Codec.Wire

/-!
Reading a message's values into Lean types.

A value is read at two types: the sender's, which the message has, and the receiver's,
which a Lean type stands for. They may differ, as far as Candid's coercion allows: a
receiver ignores fields it does not know, takes a missing optional field as `none`, and
so on, which is what lets the two sides of an interface be upgraded separately.

This is a transcription of `Candid.decodeAt`, dfinity's executable specification of
decoding at the receiver's types, with a Lean type in place of the receiver's type table
and a value of it in place of a `Candid.Value`. `tests/Tests/Codec.lean` compares the two.

A value that does not fit the receiver's type is a *mismatch*, which is not an error of
the message: an enclosing `opt` becomes `none`. So after a mismatch reading goes on, over
the rest of the value that has it, at the sender's type. Nothing is read twice.

There is one kind of mismatch that Candid does not know: a value that has the Candid type, but
that the Lean type refuses (`CandidType.via`), such as a subaccount that is too short. An `opt`
must not become `none` for it, since the sender did send a value that the interface allows. In the
state that an upgrade reads (`Common.strict`) this holds for every mismatch, since the value would
get lost.
-/

namespace IC.Codec

open _root_.Candid (Primitive Slot FieldId DecodeError)

/-! ## Results -/

/-- Why a value does not fit the receiver's type. -/
inductive Mismatch where
  /-- The receiver expects `type`. The sender sent a value of type `sent`. -/
  | expected (type : String) (sent : Slot)
  /-- A record without this field, or a message without this argument. -/
  | missing (label : Label)
  /-- An alternative that the receiver's variant does not have. -/
  | alternative (id : FieldId)
  /-- A reference to a function or a service, but not of the type that the receiver expects. -/
  | reference (kind : String)
  /-- A value that the Lean type rules out, though its Candid type has it. -/
  | invalid (message : String)
  /-- In the field, the alternative or the argument of this name, or at this place in a vector. -/
  | at (label : Label) (why : Mismatch)
  deriving Inhabited

/-- Did the Lean type refuse a value that the Candid type has? -/
def Mismatch.isInvalid : Mismatch → Bool
  | .invalid _ => true
  | .at _ why => why.isInvalid
  | _ => false

/-- What reading a value comes to, where reading goes on, and how many more values the
message may have. -/
inductive Result (α : Type) where
  | ok (value : α) (pos fuel : Nat)
  /-- The value was read to its end but does not fit. -/
  | mismatch (why : Mismatch) (pos fuel : Nat)
  /-- The message is malformed. -/
  | error (e : DecodeError)
  deriving Inhabited

/-- Reads the value at `pos`, of the sender's type `wire`, into the receiver's type `α`.
`stall` is the number of records open that started at `pos` (`recordWithoutValue`). -/
def Decoder (α : Type) := (input : Input) → (wire : Slot) → (stall pos fuel : Nat) → Result α

instance : Inhabited (Decoder α) := ⟨fun _ _ _ _ _ => default⟩

@[inline] def Result.map (f : α → β) : Result α → Result β
  | .ok a pos fuel => .ok (f a) pos fuel
  | .mismatch why pos fuel => .mismatch why pos fuel
  | .error e => .error e

/-- Changes the values that a decoder reads. -/
@[inline] def Decoder.map (f : α → β) (d : Decoder α) : Decoder β :=
  fun input wire stall pos fuel => (d input wire stall pos fuel).map f

/-- Changes the values that a decoder reads, or refuses one, for the reason it gives. -/
@[inline] def Decoder.filterMap (f : α → Except String β) (d : Decoder α) : Decoder β :=
  fun input wire stall pos fuel => match d input wire stall pos fuel with
    | .ok a pos fuel => match f a with
      | .ok b => .ok b pos fuel
      | .error why => .mismatch (.invalid why) pos fuel
    | .mismatch why pos fuel => .mismatch why pos fuel
    | .error e => .error e

/-- Says where in a value a mismatch is. -/
@[inline] def Result.within (label : Label) : Result α → Result α
  | .mismatch why pos fuel => .mismatch (.at label why) pos fuel
  | r => r

@[inline] def Decoder.within (label : Label) (d : Decoder α) : Decoder α :=
  fun input wire stall pos fuel => (d input wire stall pos fuel).within label

/-- Passes over a value that does not fit. -/
def refuse (why : Mismatch) : Decoder α := fun input wire stall pos fuel =>
  match skip input wire stall pos fuel with
  | .ok pos fuel => .mismatch why pos fuel
  | .error e => .error e

/-- A value whose Candid type is not a table entry, and is `type` itself. -/
@[inline] def scalar (type : Primitive) (name : String) (read : ByteArray → Nat → Read α) : Decoder α :=
  fun input wire stall pos fuel =>
    let expected := match wire with
      | .primitive p => p == type
      | .ref _ => false
    if expected then
      if fuel = 0 then .error (tooManyValues pos) else match read input.bytes pos with
        | .ok a pos => .ok a pos (fuel - 1)
        | .error e => .error e
    else refuse (.expected name wire) input wire stall pos fuel

/-! ## Primitive types with more than one sender's type -/

/-- Any value at all, which is dropped. -/
def reserved : Decoder Unit := fun input wire stall pos fuel =>
  match skip input wire stall pos fuel with
  | .ok pos fuel => .ok () pos fuel
  | .error e => .error e

/-- An `int`, or a `nat`. -/
def int : Decoder Int := fun input wire stall pos fuel =>
  match wire with
  | .primitive .nat => scalar .nat "int" (fun bs pos => (readNat bs pos).map Int.ofNat) input wire stall pos fuel
  | _ => scalar .int "int" readInt input wire stall pos fuel

/-- A principal, or a reference to a service: its canister. -/
def principal : Decoder Principal := fun input wire stall pos fuel =>
  let expected := match wire with
    | .primitive .principal => true
    | .primitive _ => false
    | .ref i => match input.table[i]! with
      | .service _ => true
      | _ => false
  if expected then
    if fuel = 0 then .error (tooManyValues pos) else match readPrincipal input.bytes pos with
      | .ok p pos => .ok p pos (fuel - 1)
      | .error e => .error e
  else refuse (.expected "principal" wire) input wire stall pos fuel

/-! ## Options, vectors and variants -/

/-- An option accepts every value: one that does not fit is `none`, unless the input is `strict`. -/
@[specialize] def option (inner : Decoder α) : Decoder (Option α) := fun input wire stall pos fuel =>
  let present (stall pos fuel : Nat) (wire : Slot) := match inner input wire stall pos fuel with
    | .ok a pos fuel => .ok (some a) pos fuel
    | .mismatch why pos fuel => if why.isInvalid || input.common.strict then .mismatch why pos fuel else .ok none pos fuel
    | .error e => .error e
  match wire with
  | .primitive .null | .primitive .reserved =>
    match skip input wire stall pos fuel with
    | .ok pos fuel => .ok none pos fuel
    | .error e => .error e
  -- A value of a type without `null`: the option around it is left out, so no byte has paid for the `some`.
  | .primitive _ => present stall pos (input.chargeObject 3 fuel) wire
  | .ref i => match input.table[i]! with
    | .opt wire =>
      if fuel = 0 then .error (tooManyValues pos) else match readByte input.bytes pos with
        | .ok 0 pos => .ok none pos (fuel - 1)
        | .ok 1 pos => present 0 pos (fuel - 1) wire
        | .ok tag _ => .error (notAnOptTag pos tag)
        | .error e => .error e
    | _ => present stall pos (input.chargeObject 3 fuel) wire

/-- Passes over the rest of a vector after an element that does not fit. -/
def refuseRest (why : Mismatch) (input : Input) (wire : Slot) (n pos fuel : Nat) : Result α :=
  match skipElements input wire n pos fuel with
  | .ok pos fuel => .mismatch why pos fuel
  | .error e => .error e

/-- Reads a vector's elements into `f`'s result, starting from `init`. -/
@[specialize] def elements (element : Decoder α) (f : β → α → β) (input : Input) (wire : Slot) :
    (n : Nat) → (init : β) → (pos fuel : Nat) → Result β
  | 0, b, pos, fuel => .ok b pos fuel
  | n + 1, b, pos, fuel => match element input wire 0 pos fuel with
    | .ok a pos fuel => elements element f input wire n (f b a) pos fuel
    | .mismatch why pos fuel => refuseRest (.at (.name "[]") why) input wire n pos fuel
    | .error e => .error e

/-- The type of a vector's elements, and how many the one at `pos` has (`readCount`). -/
@[inline] def vectorHeader (input : Input) (wire : Slot) (stall pos fuel : Nat)
    (k : (element : Slot) → (n pos fuel : Nat) → Result α) : Result α :=
  let other (_ : Unit) := refuse (.expected "vec" wire) input wire stall pos fuel
  match wire with
  | .ref i => match input.table[i]! with
    | .vec element =>
      if fuel = 0 then .error (tooManyValues pos) else match readCount input.bytes pos with
        | .ok n pos => k element n pos (fuel - 1)
        | .error e => .error e
    | _ => other ()
  | _ => other ()

/-- The input for the elements of a vector that has taken so much of the room. A little does not count. (Inlined, this
would take stack at each level of a recursive type.) -/
@[noinline] def Input.without (input : Input) (room : Nat) : Input :=
  if room < 32 then input else { input with room := input.room - room }

/-- A vector, element after element. `withRoom n` is `empty` with room for `n` elements. A sender can claim any number
of them, also in vectors of vectors. So `input.room` is for all vectors together that have been begun and not ended. -/
@[specialize] def vector (element : Decoder α) (f : β → α → β) (empty : β) (withRoom : Nat → β := fun _ => empty) : Decoder β :=
  fun input wire stall pos fuel => vectorHeader input wire stall pos fuel fun wire n pos fuel =>
    if n = 0 then .ok empty pos fuel else
    let room := min n input.room
    -- Records without bytes are charged for one by one, in `skipFields`.
    let fuel := match wire with
      | .primitive .null | .primitive .reserved => input.charge n fuel
      | _ => fuel
    elements element f (input.without room) wire n (withRoom room) pos fuel

/-- A vector of bytes, at once. -/
def blob : Decoder ByteArray := fun input wire stall pos fuel =>
  vectorHeader input wire stall pos fuel fun wire n pos fuel =>
    let isNat8 := match wire with
      | .primitive .nat8 => true
      | _ => false
    if isNat8 && n ≤ fuel && pos + n ≤ input.bytes.size then .ok (input.bytes.extract pos (pos + n)) (pos + n) (fuel - n)
    else elements (scalar .nat8 "nat8" readUInt8) ByteArray.push input wire n .empty pos fuel

/-- A variant. `alternative` reads the value of the alternative with an id. -/
@[inline] def variant (alternative : FieldId → Decoder α) : Decoder α := fun input wire stall pos fuel =>
  let other (_ : Unit) := refuse (.expected "variant" wire) input wire stall pos fuel
  match wire with
  | .ref i => match input.table[i]! with
    | .variant alternatives =>
      if fuel = 0 then .error (tooManyValues pos) else match readNat input.bytes pos with
        | .ok index next => match alternatives[index]? with
          | some (id, wire) => alternative id input wire 0 next (fuel - 1)
          | none => .error (variantIndexOutOfRange pos index alternatives.size)
        | .error e => .error e
    | _ => other ()
  | _ => other ()

/-- An alternative that the receiver's type does not have. -/
@[noinline] def noAlternative (id : FieldId) : Decoder α := refuse (.alternative id)

/-- An alternative with a value, which `d` reads. It is called by its address, since `wasm-opt` puts a function that has
only one caller into that one, and what reads all alternatives of a large variant would be too complex for the replica. -/
@[noinline] def alternativeWith (d : Decoder α) : Decoder α := fun input wire stall pos fuel => d input wire stall pos fuel

/-- An alternative without a value, which is `a`. This is one function for all of them, since an enumeration can have
hundreds. -/
@[noinline] def alternative (label : Label) (a : α) : Decoder α :=
  ((scalar .null "null" fun _ pos => .ok () pos).map fun _ => a).within label

/-! ## Records -/

/-- What reading some of a record's fields comes to. `next` is the first of the sender's
fields that has not been read. After a mismatch, all have. -/
inductive FieldResult (α : Type) where
  | ok (value : α) (next pos fuel : Nat)
  | mismatch (why : Mismatch) (pos fuel : Nat)
  | error (e : DecodeError)
  deriving Inhabited

/-- Reads some of a record's fields, in ascending order of their ids. `sent` are the sender's fields, `start` is where the
record starts, and `stall` how many records are open there with it. The arguments of a message are read the same way, as
fields that are numbered from 0. -/
def FieldDecoder (α : Type) :=
  (input : Input) → (sent : Array (FieldId × Slot)) → (start stall : Nat) → (next pos fuel : Nat) → FieldResult α

instance : Inhabited (FieldDecoder α) := ⟨fun _ _ _ _ _ _ _ => default⟩

namespace FieldDecoder

@[inline] protected def pure (a : α) : FieldDecoder α := fun _ _ _ _ next pos fuel => .ok a next pos fuel

@[inline] protected def bind (d : FieldDecoder α) (f : α → FieldDecoder β) : FieldDecoder β := fun input sent start stall next pos fuel =>
  match d input sent start stall next pos fuel with
  | .ok a next pos fuel => f a input sent start stall next pos fuel
  | .mismatch why pos fuel => .mismatch why pos fuel
  | .error e => .error e

@[always_inline] instance : Monad FieldDecoder where
  pure := FieldDecoder.pure
  bind := FieldDecoder.bind

end FieldDecoder

/-- Passes over the rest of a record that does not fit. -/
def refuseFields (why : Mismatch) (input : @& Input) (sent : @& Array (FieldId × Slot)) (start stall : @& Nat) (next pos fuel : Nat) :
    FieldResult α :=
  match skipFields input sent next start stall pos fuel with
  | .ok pos fuel => .mismatch why pos fuel
  | .error e => .error e

/-- A field that the record lacks. -/
@[inline] def missingField (label : Label) (default? : Option α) : FieldDecoder α := fun input sent start stall next pos fuel =>
  match default? with
  | some a => .ok a next pos fuel
  | none => refuseFields (.missing label) input sent start stall next pos fuel

/-- Reads the field `id`, after passing over the sender's fields before it. `default?` is its
value if there is none, which only a type that accepts `null` has. (What belongs to the record is borrowed, and is not one
object, since that would have to be made for each record.) -/
@[specialize] partial def field (label : Label) (id : FieldId) (default? : Option α) (decoder : Decoder α)
    (input : @& Input) (sent : @& Array (FieldId × Slot)) (start stall : @& Nat) (next pos fuel : Nat) : FieldResult α :=
  if h : next < sent.size then
    let (sentId, wire) := sent[next]
    let stalled := if pos = start then stall else 0
    if sentId < id then match skip input wire stalled pos fuel with
      | .ok pos fuel => field label id default? decoder input sent start stall (next + 1) pos fuel
      | .error e => .error e
    else if sentId == id then match decoder input wire stalled pos fuel with
      | .ok a pos fuel => .ok a (next + 1) pos fuel
      | .mismatch why pos fuel => refuseFields (.at label why) input sent start stall (next + 1) pos fuel
      | .error e => .error e
    else missingField label default? input sent start stall next pos fuel
  else missingField label default? input sent start stall next pos fuel

/-- Passes over the fields that the sender has beside those that have been read. -/
@[inline] def FieldResult.complete (input : Input) (sent : Array (FieldId × Slot)) (start stall : Nat) : FieldResult α → Result α
  | .ok a next pos fuel =>
    -- `skipFields` also charges for a record that took no bytes.
    if next = sent.size && pos != start then .ok a pos fuel
    else match skipFields input sent next start stall pos fuel with
      | .ok pos fuel => .ok a pos fuel
      | .error e => .error e
  | .mismatch why pos fuel => .mismatch why pos fuel
  | .error e => .error e

/-- A record, whose fields `fields` reads. `size` is how many fields the result has in Lean: those of the structure
without its proofs, or two for each pair of a tuple. -/
@[inline] def record (size : Nat) (fields : FieldDecoder α) : Decoder α := fun input wire stall pos fuel =>
  let other (_ : Unit) := refuse (.expected "record" wire) input wire stall pos fuel
  match wire with
  | .ref i => match input.table[i]! with
    | .record sent =>
      if fuel = 0 then .error (tooManyValues pos)
      else if stall < input.table.size then
        let stall := stall + 1
        (fields input sent pos stall 0 pos (input.chargeObject (3 * size - 1) (fuel - 1))).complete input sent pos stall
      else .error (recordWithoutValue pos)
    | _ => other ()
  | _ => other ()

/-! ## Messages -/

/-- Why a message could not be read. -/
inductive Unreadable where
  /-- It is not a Candid message, or it has more values than it may. -/
  | malformed (e : DecodeError)
  /-- Its values do not fit the receiver's types. -/
  | mismatch (why : Mismatch) (table : Table)
  deriving Inhabited

/-- How many values a message of `size` bytes may have. A value that takes no bytes is a
`null`, or a record of such values. A message can have a few for each byte in good faith, but
it can also have a vector of a billion of them, which would cost the receiver dearly. After
the first 10,000 values, those of them that take room in the heap count for more, so that
there can be only about as many as the message has bytes. A record also counts for more, for the
fields of its structure, which take room even if the sender leaves them out (`Input.dear`). -/
def defaultFuel (size : Nat) : Nat := 10000 + 16 * size

/-- The arguments of a message, which are read as the fields 0, 1, … of a record. -/
structure Arguments where
  input : Input
  sent : Array (FieldId × Slot)
  start : Nat

/-- Reads what a message has before its values. -/
@[noinline] def arguments (bytes : ByteArray) (fuel : Nat) (strict := false) : Except Unreadable Arguments :=
  match readHeader bytes with
  | .error e => .error (.malformed e)
  | .ok { table, types, start } =>
    -- An array of values without bytes can have more elements than this. It doubles its room until they fit, which is
    -- four times at most, since a message has no more values than `fuel`.
    let input : Input := { bytes, table, common := { memory := .new [], dear := fuel - 10000, strict }, room := fuel / 16 }
    .ok { input, sent := types.mapIdx fun i t => (i.toUInt32, t), start }

/-- What a message comes to whose arguments have been read. -/
@[noinline] def outcome (r : Arguments) (values : FieldResult α) : Except Unreadable α :=
  match values.complete r.input r.sent r.start 0 with
  | .ok a pos _ => finish pos (.ok a)
  | .mismatch why pos _ => finish pos (.error (.mismatch why r.input.table))
  | .error e => .error (.malformed e)
where
  finish (pos : Nat) (result : Except Unreadable α) : Except Unreadable α :=
    let size := r.input.bytes.size
    if pos = size then result
    else .error (.malformed { position := pos, rejection := .bytesAfterValues, message := s!"{size - pos} bytes after the last value" })

/-- Reads a message whose values `values` reads, as the fields 0, 1, … -/
@[inline] def readMessage (values : FieldDecoder α) (bytes : ByteArray) (fuel : Nat := defaultFuel bytes.size) (strict := false) :
    Except Unreadable α :=
  match arguments bytes fuel strict with
  | .error e => .error e
  -- An argument is not in a record, so it starts with none open.
  | .ok r => outcome r (values r.input r.sent r.start 0 0 r.start fuel)

/-! ## Explanations -/

/-- The kind of a type, as `.did` files name it. -/
def Entry.kind : Entry → String
  | .opt _ => "opt"
  | .vec _ => "vec"
  | .record _ => "record"
  | .variant _ => "variant"
  | .func .. => "func"
  | .service _ => "service"
  | .future .. => "a type of a later version of Candid"

def primitiveName : Primitive → String
  | .null => "null" | .bool => "bool" | .nat => "nat" | .int => "int"
  | .nat8 => "nat8" | .nat16 => "nat16" | .nat32 => "nat32" | .nat64 => "nat64"
  | .int8 => "int8" | .int16 => "int16" | .int32 => "int32" | .int64 => "int64"
  | .float32 => "float32" | .float64 => "float64"
  | .text => "text" | .reserved => "reserved" | .empty => "empty" | .principal => "principal"

def Label.toString : Label → String
  | .name text => text
  | .id n => s!"{n}"

instance : ToString Label := ⟨Label.toString⟩

def Mismatch.toString (table : Table) (m : Mismatch) : String :=
  go "" m
where
  go (path : String) : Mismatch → String
    | .at label why => go (if path.isEmpty then label.toString else s!"{path}.{label}") why
    | .expected type sent => at' path s!"expected {type}, got {sentName sent}"
    | .missing label => at' path s!"{label} is missing"
    | .alternative id => at' path s!"unknown alternative {id}"
    | .reference kind => at' path s!"the {kind} has another type"
    | .invalid message => at' path message
  at' (path message : String) : String := if path.isEmpty then message else s!"{path}: {message}"
  sentName : Slot → String
    | .primitive p => primitiveName p
    | .ref i => (table[i]?.map Entry.kind).getD "?"

def Unreadable.toString : Unreadable → String
  | .malformed e => s!"malformed Candid at byte {e.position}: {e.message}"
  | .mismatch why table => why.toString table

instance : ToString Unreadable := ⟨Unreadable.toString⟩

end IC.Codec

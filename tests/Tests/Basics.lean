/-
The parts of `IC.Candid` one by one, and the text of principals, against DFINITY's reference implementation: known
values, long numbers, subtyping, the text of `.did` files, and maps and sets. And the units of time, and base64.
-/
import Candid.Did.Check
import IC.Base64
import IC.Candid.Containers
import IC.Candid.Did
import IC.Certified
import IC.Entry
import Tests.Candid
import Tests.Same

namespace Tests.Basics

open IC IC.Candid Tests.Candid

/-- Runs a check with random data `rounds` times. It gives an explanation if something is wrong. -/
def repeatedly (name : String) (seed rounds : Nat) (check : Gen (Option String)) : IO Unit := do
  let mut g := mkStdGen seed
  for _ in [0:rounds] do
    let (wrong?, g') := check.run g
    g := g'
    if let some wrong := wrong? then throw (IO.userError s!"{name}: {wrong}")

/-! ## Known values

The library reads the random messages of `Tests.Candid`, and then writes what it has read. If reading and writing have the same
mistake, such as another order of the bytes, the two can cancel out. So here the specification reads what the library writes for
known values. The bytes of each number differ, so that their order matters. -/

/-- Is `a` written as `value`? -/
private def isWritten [CandidArgs α] (a : α) (value : Candid.Value) : Bool :=
  (Candid.decode (encodeCandid a)).toOption.any (·.values == [value])

#guard isWritten true (.bool true) && isWritten false (.bool false)
#guard isWritten (300 : Nat) (.nat 300) && isWritten (-300 : Int) (.int (-300))
#guard isWritten (0x12 : UInt8) (.nat8 0x12)
#guard isWritten (0x1234 : UInt16) (.nat16 0x1234)
#guard isWritten (0x12345678 : UInt32) (.nat32 0x12345678)
#guard isWritten (0x123456789abcdef0 : UInt64) (.nat64 0x123456789abcdef0)
#guard isWritten (-0x12 : Int8) (.int8 (-0x12))
#guard isWritten (-0x1234 : Int16) (.int16 (-0x1234))
#guard isWritten (-0x12345678 : Int32) (.int32 (-0x12345678))
#guard isWritten (-0x123456789abcdef0 : Int64) (.int64 (-0x123456789abcdef0))
#guard isWritten (1.7 : Float32) (.float32 0x3fd9999a)
#guard isWritten (-3.141592653589793 : Float) (.float64 0xc00921fb54442d18)
#guard isWritten "héllo" (.text "héllo")
#guard isWritten (hex! "0102") (.vec [.nat8 1, .nat8 2])
#guard isWritten (principal! "em77e-bvlzu-aq") (.principal [0xab, 0xcd, 0x01])
#guard isWritten (.ok 1 : Except String Nat) (.variant (Candid.hashFieldName "Ok") (.nat 1))
#guard isWritten (.error "no" : Except String Nat) (.variant (Candid.hashFieldName "Err") (.text "no"))
-- The arguments of a call are in the order of the parameters.
#guard (Candid.decode ((remote .anonymous "m" : Nat → String → Call Unit) 1 "a").argument).toOption.any (·.values == [.nat 1, .text "a"])
-- A call knows whether its method is a query, also if the method is given by a reference.
#guard !((remote .anonymous "m" : Nat → Call Unit) 1).isQuery && ((remote .anonymous "m" (isQuery := true) : Nat → Call Unit) 1).isQuery
#guard ((⟨.anonymous, "m"⟩ : MethodRef .query (Nat → Nat)).call 1).isQuery && ((⟨.anonymous, "m"⟩ : MethodRef .compositeQuery (Nat → Nat)).call 1).isQuery
#guard !((⟨.anonymous, "m"⟩ : MethodRef .update (Nat → Nat)).call 1).isQuery

/-! ## Numbers -/

/-- What is wrong with the way in which a number and its negative are written and read. -/
def number (n : Nat) : Option String := Id.run do
  let bytes := pushNat n .empty
  if bytes.toList != Candid.leb128 n then return s!"{n} is written as {bytes}"
  match readNat bytes 0 with
  | .ok n' next => if n' != n || next != bytes.size then return s!"{n} is read as {n'}, up to byte {next}"
  | .error _ => return s!"{n} cannot be read"
  for i in [(n : Int), -n] do
    let bytes := pushInt i .empty
    if bytes.toList != Candid.sleb128 i then return s!"{i} is written as {bytes}"
    match readInt bytes 0 with
    | .ok i' next => if i' != i || next != bytes.size then return s!"{i} is read as {i'}, up to byte {next}"
    | .error _ => return s!"{i} cannot be read"
  return none

def numbers : Gen (Option String) := return number (← anyNat 3000)

/-- The numbers at which another digit, or another word, begins. -/
def powers : IO Unit := do
  for k in [0:300] do for n in [2 ^ k - 1, 2 ^ k, 2 ^ k + 1] do
    if let some wrong := number n then throw (IO.userError s!"numbers: {wrong}")
  -- After the end there is nothing, also at a position that does not fit into a machine word.
  for pos in [1, 2 ^ 32, 2 ^ 64] do
    if (readNat ⟨#[7]⟩ pos) matches .ok .. || (readInt ⟨#[7]⟩ pos) matches .ok .. then throw (IO.userError s!"numbers: byte {pos} of one")

/-- What comes before a number in a message: that is a value, a size, an index, or a number of the header. -/
def beforeNumbers : Array (Subject × List UInt8) := #[
  (subject "Nat" Nat, [0, 1, 0x7d]), (subject "Int" Int, [0, 1, 0x7c]), (subject "String" String, [0, 1, 0x71]),
  (subject "Principal" Principal, [0, 1, 0x68, 1]), (subject "Except Nat Nat" (Except Nat Nat), [1, 0x6b, 2, 0xbc, 0x8a, 0x01, 0x7d, 0xc5, 0xfe, 0xd2, 0x01, 0x7d, 1, 0]),
  (subject "ByteArray" ByteArray, [1, 0x6d, 0x7b, 1, 0]), (subject "Array Nat" (Array Nat), [1, 0x6d, 0x7d, 1, 0]),
  (subject "Array Unit" (Array Unit), [1, 0x6d, 0x7f, 1, 0]), (subject "List Reserved" (List Reserved), [1, 0x6d, 0x7b, 1, 0]),
  (subject "Reserved" Reserved, [1, 0x6d, 0x7d, 1, 0]), (subject "Option Nat" (Option Nat), [1, 0x6d, 0x7f, 1, 0]),
  -- The numbers of types, of values and of fields, an opcode, and the id of a field.
  (subject "Nat" Nat, []), (subject "Nat" Nat, [0]), (subject "Nat" Nat, [1, 0x6c]), (subject "Nat" Nat, [1]), (subject "Nat" Nat, [1, 0x6c, 1])]

/-- Messages with any bytes for a number, which may be longer than it has to be, or have no end. -/
def anyNumbers (seed rounds : Nat) : IO Unit := do
  let mut g := mkStdGen seed
  for k in [0:rounds] do
    let (s, before) := beforeNumbers[k % beforeNumbers.size]!
    let ((bytes, fuel), g') := (do
      -- Sometimes all digits after the first are 0. Then the number is small, however long it is.
      let first ← times (← below 2) do return (128 + (← below 128)).toUInt8
      let count ← below (if ← once 2 then 12 else 200)
      let most ← if ← once 3 then pure 1 else pure 128
      let digits := first ++ (← times count do return (128 + (← below most)).toUInt8)
      let last ← pick #[0, 1, 2, 63, 64, 127, (← below 128).toUInt8]
      let after := (← times (← below 8) (below 3)).map (·.toUInt8)
      return ((if ← once 10 then digits else digits ++ [last]) ++ after, ← pick #[5, 3000]) : Gen (List UInt8 × Nat)).run g
    g := g'
    discard <| Tests.Candid.check s ⟨("DIDL".toUTF8.toList ++ before ++ bytes).toArray⟩ fuel {}

/-! In explanations a number of a million digits is not written out. -/

#guard [1000, -1000, 2 ^ 256 - 1, 2 ^ 256, -(2 ^ 300) - 1].map shown == ["1000", "-1000", toString (2 ^ 256 - 1), "about 2^256", "about -2^300"]

/-! ## Principals -/

#guard Principal.anonymous.toText == "2vxsx-fae" && Principal.managementCanister.toText == "aaaaa-aa"
#guard hex! "0aF9" == ⟨#[0x0a, 0xf9]⟩

def principals : Gen (Option String) := do
  let bytes := (← times (← below 30) (below 256)).map (·.toUInt8)
  let some p := Principal.ofBytes? ⟨bytes.toArray⟩ | return s!"{bytes} are too many"
  if p.toText != Candid.principalText bytes then return s!"the text of {bytes} is {p.toText}"
  if Principal.ofText? p.toText != some p || Principal.ofText? p.toText.toUpper != some p then return s!"{p.toText} is not read"
  -- Another letter is noticed.
  let i ← below p.toText.length
  let changed := p.toText.toList.modify i fun c => if c == 'q' then 'z' else 'q'
  if Principal.ofText? (String.ofList changed) != none then return s!"{String.ofList changed} is read"
  return none

/-! ## Subtypes -/

/-- A few types that contain each other, so that most questions about them lead back to others that are still open. -/
def entangled : Gen Candid.RawTypeTable := do
  let size := 1 + (← below 6)
  let slot : Gen Candid.Slot := do
    if ← once 6 then return .primitive (← pick #[.nat, .int, .null]) else return .ref (← below size)
  let entries ← times size do
    let fields := (← times (← below 4) slot).mapIdx fun i t => (i.toUInt32, t)
    match ← below 8 with
    | 0 => return Candid.Composite.opt (← slot)
    | 1 => return .vec (← slot)
    | 2 => return .variant fields
    | 3 | 4 => return .func (← times (← below 3) slot) (← times (← below 3) slot) []
    | _ => return .record fields
  return ⟨entries.toArray⟩

def subtypes : Gen (Option String) := do
  let (table, slots) ← if ← once 2 then pure (← entangled, [Candid.Slot.ref 0])
    else internAll <$> Subject.types <$> pick (subjects.filter (!·.types.isEmpty))
  let some (T, ts) ← senderTypes table slots | return none
  let some (U, us) ← senderTypes (← if ← once 2 then pure table else pure T.raw) slots | return none
  let closed (T : Candid.TypeTable) (t : Candid.Slot) : ClosedType := ⟨T.raw.entries.map .ofComposite, t⟩
  let slot (roots : List Candid.Slot) (size : Nat) : Gen Candid.Slot := do
    match ← below 6 with
    | 0 => anySlot size
    | 1 => return roots.getD (← below roots.length) default
    | _ => if size = 0 then return default else return .ref (← below size)
  -- What is found out for one question is remembered for the next ones, as for the references of a message.
  let mut answers : Answers := {}
  for _ in [0:20] do
    let t ← slot ts T.size
    let u ← if ← once 3 then pure t else slot us U.size
    let some a := T.root? t | return none
    let some b := U.root? u | return none
    let expected := Candid.decSubtype T U a b
    let (yes, known) := answer (closed T t) (closed U u) answers
    if yes != expected || isSubtype (closed T t) (closed U u) != expected then
      return s!"{repr t} of {repr T.raw} is a subtype of {repr u} of {repr U.raw}: {expected}. Known before: {answers.toList}"
    answers := known
  return none

/-! ## Descriptions -/

/-- Labels that are words of Candid, or no names there. -/
structure Labels where
  type : Nat
  service : Nat
  «with space» : Nat
  «"quoted\\"» : Nat
  «déjà vu» : Nat
  _7_ : Nat
  _plain_ : Nat
  deriving CandidType

-- The number of a label has 32 bits.
#guard Label.ofName "_7_" == .id 7 && Label.ofName "_4294967296_" == .name "_4294967296_"

inductive Kind where
  | «opt»
  | record (query : Bool) (vec : Option Kind)
  | «1» (_ : Kind)
  | tuple (_ : Nat) (_ : String)
  deriving CandidType

structure Tuple where
  _0_ : Nat
  _1_ : Kind
  _2_ : Labels
  deriving CandidType

structure Nothing where
  deriving CandidType

/-- The interface with one method that takes and gives values of these types, as text. -/
def describe (types : List Ty) (kind : MethodKind) : String :=
  let parameters := types.zipIdx.map fun (t, i) => ([some "type", some "a b", none][i]?.getD (some s!"y{i}"), t)
  Interface.toDid { init := parameters, methods := [{ name := "the method", kind, parameters, results := types, doc? := some "What it does.\nAnd how */ // so." }] }

/-- Types that are easily described as others. -/
def corners : List Ty := [
  -- Names in Lean that end alike, and one that is a type of Candid.
  .named "A.T" [] none fun _ => .prim .nat, .named "B.T" [] none fun _ => .prim .text, .named "text" [] none fun _ => .prim .nat,
  -- Labels that cannot be left out, since they do not count up from 0.
  .record [(.id 1, .prim .nat), (.id 0, .prim .text)], .record [(.id 1, .prim .nat), (.id 2, .prim .text)],
  -- Two methods that differ only in their kind, and one whose name needs quotes.
  .func [] [.prim .nat] [.query], .func [] [.prim .nat] [], .service [("a b", .func [] [] [])]]

def descriptions : IO Unit := do
  for (name, types) in subjects.toList.map (fun s => (s.name, s.types)) ++
      [("Tuple", CandidArgs.types (Args (Tuple × Nothing))), ("Labels", CandidArgs.types Labels), ("maps", CandidArgs.types (Args (Std.TreeMap Principal Labels × Std.HashSet Nat))),
       ("corners", corners)] do
    for kind in [MethodKind.query, .update, .compositeQuery] do
      let text := describe types kind
      match Candid.Did.checkDescriptionIn [] text with
      | .error e => throw (IO.userError s!"{name}: {e} in the description\n{text}")
      | .ok interface =>
        let expected := (Ty.service [("the method", .func types types kind.annotations)]).closed
        let actual : Option ClosedType := interface.service.map fun (_, slot) => ⟨interface.table.raw.entries.map .ofComposite, slot⟩
        unless actual.any (same expected) do throw (IO.userError s!"{name}: another interface is described by\n{text}")

-- These words need quotes as names. The specification's parser takes `query` without them, but DFINITY's parser in Rust does not.
#guard (Candid.Text.keywords ++ ["query", "oneway", "composite_query"]).all (!Did.isName ·)

-- Conditions and default values make no difference to the text.
namespace Free
structure Box (α : Type) where
  content : α
  deriving CandidType
inductive Status where
  | active
  | closed
  deriving CandidType
structure Dated where
  day : Nat
  status : Status
  deriving CandidType
structure Order extends Dated where
  box : Box UInt8
  bytes : Array UInt8
  others : Array Dated
  deriving CandidType
end Free
namespace Checked
structure Digit where
  n : UInt8
instance : CandidType Digit := .via (condition := "a digit") (·.n) fun n => if n < 10 then .ok ⟨n⟩ else .error "too large"
structure Box (α : Type) where
  content : α
  deriving CandidType
inductive Status where
  | active
  | closed (proof : 1 < 2)
  deriving CandidType
structure Dated where
  day : Nat := 1
  status : Status := .active
  deriving CandidType
structure Order extends Dated where
  box : Box Digit := ⟨⟨1⟩⟩
  bytes : Array Digit := #[]
  others : Array Dated
  day := 2
  status := .closed (by decide)
  short : bytes.size < 10
  deriving CandidType
end Checked
/-- The description of a method with this type, where each name in it has a comment. -/
def commented (type : Ty) : String :=
  Interface.toDid { init := [], methods := [{ name := "f", kind := .query, parameters := [(none, type)], results := [], doc? := none }] }
    fun name => (name.splitOn ".").getLast?
#guard commented (CandidType.type Checked.Order) == commented (CandidType.type Free.Order)
-- What is the same to Candid also has one entry in the table of a message.
structure Upto (most : Nat) where
  n : Nat
  small : n ≤ most
  deriving CandidType
#guard (internAll [CandidType.type (Upto 10), CandidType.type (Upto 20)]).1.entries.size == 1
structure Limited (α : Type) (most : Nat) where
  first : α
  second : Upto most
  deriving CandidType
#guard (internAll [CandidType.type (Limited (Upto 10) 10), CandidType.type (Limited (Upto 10) 20)]).1.entries.size == 2
#guard (internAll [CandidType.type (Checked.Box Checked.Digit), CandidType.type (Checked.Box UInt8)]).1.entries.size == 1

-- Two types can have the same name and the same parameters that are types, and still differ.
def Content : Bool → Type
  | true => Nat
  | false => String
instance : CandidType (Content true) := inferInstanceAs (CandidType Nat)
instance : CandidType (Content false) := inferInstanceAs (CandidType String)
structure Versioned (isNew : Bool) [CandidType (Content isNew)] where
  content : Content isNew
  deriving CandidType
def versions : Versioned true × Versioned false := (⟨(5 : Nat)⟩, ⟨("five" : String)⟩)
#guard match decodeCandid (Versioned true × Versioned false) (encodeCandid versions) with
  | .ok (new, old) => let ((n : Nat), (text : String)) := (new.content, old.content); n == 5 && text == "five"
  | .error _ => false
-- And so can types that have such types as parameters.
structure Twice (α : Type) where
  first : α
  second : α
  deriving CandidType
def twice : Twice (Versioned true) × Twice (Versioned false) := (⟨versions.1, versions.1⟩, ⟨versions.2, versions.2⟩)
#guard match decodeCandid (Twice (Versioned true) × Twice (Versioned false)) (encodeCandid twice) with
  | .ok (new, old) => let ((n : Nat), (text : String)) := (new.second.content, old.second.content); n == 5 && text == "five"
  | .error _ => false
-- The text that tells types apart does not get twice as long with each level.
#guard
  let length (α : Type) [CandidType α] := ((CandidType.type α).key (all := true)).length
  length (Twice (Twice (Twice (Twice (Twice Nat))))) < 2 * length (Twice (Twice (Twice (Twice Nat))))
def methods : MethodRef .query (Versioned true → Nat) × MethodRef .query (Versioned false → Nat) := (⟨.anonymous, "new"⟩, ⟨.anonymous, "old"⟩)
#guard match decodeCandid (MethodRef .query (Versioned true → Nat) × MethodRef .query (Versioned false → Nat)) (encodeCandid methods) with
  | .ok (new, old) => new.method == "new" && old.method == "old"
  | .error _ => false
-- The type of such a parameter can be another parameter.
structure Marked (α : Type) (mark : α) where
  n : Nat
  deriving CandidType
#guard (CandidType.type (Marked Nat 5)).key (all := true) != (CandidType.type (Marked Nat 6)).key (all := true)
-- An instance can be such a parameter too.
class Contents where
  type : Type
  instance_ : CandidType type
instance [Contents] : CandidType Contents.type := Contents.instance_
structure Package [Contents] where
  content : Contents.type
  deriving CandidType
@[reducible] def ofNumbers : Contents := ⟨Nat, inferInstance⟩
@[reducible] def ofIntegers : Contents := ⟨Int, inferInstance⟩
def packages : @Package ofNumbers × @Package ofIntegers := (@Package.mk ofNumbers (5 : Nat), @Package.mk ofIntegers (-1 : Int))
#guard match decodeCandid (@Package ofNumbers × @Package ofIntegers) (encodeCandid packages) with
  | .ok (a, b) => (show Nat from @Package.content ofNumbers a) == 5 && (show Int from @Package.content ofIntegers b) == -1
  | .error _ => false
-- Parameters of all kinds, and constants that a condition mentions: also those for whose values there is no text, because their type has no Candid type, or
-- cannot have one.
structure Applied (F : Type → Type) [CandidType (F Nat)] where
  content : F Nat
  deriving CandidType
#guard (decodeCandid (Applied Option) (encodeCandid (⟨some 3⟩ : Applied Option))).toOption.map (·.content) == some (some 3)
-- A type like this can be in another one twice, once as an argument, with other parameters that are not types.
structure Change (α : Type) (F : Type → Type) [CandidType (F Nat)] where
  before : α
  after : Applied F
  deriving CandidType
abbrev Plain (α : Type) : Type := α
def changes : Change (Applied Plain) Option × Change (Applied Plain) Plain := (⟨⟨(1 : Nat)⟩, ⟨none⟩⟩, ⟨⟨(1 : Nat)⟩, ⟨(2 : Nat)⟩⟩)
#guard match decodeCandid (Change (Applied Plain) Option × Change (Applied Plain) Plain) (encodeCandid changes) with
  | .ok (a, b) => a.after.content == none && (show Nat from b.after.content) == 2
  | .error _ => false
/-- A type and what belongs to it. -/
structure Universe where
  type : Type
  instance_ : CandidType type
  most : Nat
instance (u : Universe) : CandidType u.type := u.instance_
def inNumbers : Universe := { type := Nat, instance_ := inferInstance, most := 3 }
structure Several (u : Universe) (f : Nat → Nat) where
  all : Array u.type
  few : f all.size ≤ u.most
  same : all.size ≤ inNumbers.most
  deriving CandidType
def two : Several inNumbers id := ⟨(#[1, 2] : Array Nat), by decide, by decide⟩
#guard (decodeCandid (Several inNumbers id) (encodeCandid two)).toOption.map (encodeCandid ·) == some (encodeCandid two)
structure Opaque where
  n : Nat
noncomputable instance : Repr Opaque := ⟨fun _ _ => Classical.choice ⟨.nil⟩⟩
noncomputable instance : CandidType Opaque := Classical.choice ⟨.via (·.n) fun n => .ok ⟨n⟩⟩
def Opaque.value (o : Opaque) : Nat := o.n
def hidden : Opaque := ⟨5⟩
structure Shown where
  n : Nat
  small : n < hidden.n ∧ n < hidden.value
  deriving CandidType
#guard (decodeCandid Shown (encodeCandid (⟨4, by decide⟩ : Shown))).toOption.map (·.n) == some 4

/--
info: type Versioned = record {
  content : nat;
};
type Basics_Versioned = record {
  content : text;
};
service : ("type" : record { Versioned; Basics_Versioned; Versioned }) -> {
  // What it does.
  // And how */ // so.
  "the method" : ("type" : record {
      Versioned;
      Basics_Versioned;
      Versioned
    }) -> (record { Versioned; Basics_Versioned; Versioned }) query;
}
-/
#guard_msgs in
#eval IO.println (describe [CandidType.type (Versioned true × Versioned false × Versioned true)] .query)

/-! ## Tuples -/

private def nat : Ty := .prim .nat
private def tupleOf (types : List Ty) : Ty := .record (types.mapIdx fun i t => (.id i.toUInt32, t))
private def isType (α : Type) [CandidType α] (type : Ty) : Bool := same (CandidType.type α).closed type.closed

#guard isType (Nat × String) (tupleOf [nat, .prim .text])
#guard isType (Nat × String × Bool × Nat) (tupleOf [nat, .prim .text, .prim .bool, nat])
#guard isType ((Nat × Nat) × (Nat × Bool)) (tupleOf [tupleOf [nat, nat], nat, .prim .bool])
#guard isType (Std.TreeMap String (Nat × Nat)) (.vec (tupleOf [.prim .text, tupleOf [nat, nat]]))
#guard isType (Std.HashMap String (Nat × Nat)) (.vec (tupleOf [.prim .text, tupleOf [nat, nat]]))
#guard isType (Array (String × Nat × Nat)) (.vec (tupleOf [.prim .text, nat, nat]))
#guard (CandidArgs.types (Nat × String)).length == 1
#guard (CandidArgs.types (Args (Nat × String × Bool))).length == 3
#guard encodeCandid (1, "a", true) == encodeCandid ((1, "a", true) : Nat × String × Bool)
#guard (decodeCandid (Nat × String × Bool) (encodeCandid (1, "a", true))).toOption == some (1, "a", true)
#guard (decodeCandid (Args (Nat × String)) (encodeCandid args(1, "a"))).toOption == some args(1, "a")
/-- With more components than the receiver knows, and fewer. -/
example : (decodeCandid (Nat × String) (encodeCandid (1, "a", true))).toOption = some (1, "a") := by native_decide
example : (decodeCandid (Nat × String × Option Bool) (encodeCandid (1, "a"))).toOption = some (1, "a", none) := by native_decide

/-! ## Structures that extend others -/

private structure Base where
  a : Nat
  deriving CandidType
private structure Extended extends Base where
  b : Nat
  deriving CandidType
private structure Named extends base : Base where
  b : Nat
  deriving CandidType

-- As the guide says, the other one is a field.
#guard isType (Extended × Named) (tupleOf (["toBase", "base"].map fun name => .record [(.name name, .record [(.name "a", nat)]), (.name "b", nat)]))

/-! ## Parameters that are not types -/

private structure Callback (kind : MethodKind) where
  method : MethodRef kind (Nat → Nat)
  deriving CandidType, BEq

private def callbacks : Callback .query × Option (Callback .update) := (⟨.anonymous, "a"⟩, some ⟨.anonymous, "b"⟩)

-- What is in a type can depend on one. Then these are different types with the same name.
#guard isType (Callback .query × Callback .update) (tupleOf ([.query, .update].map fun kind : MethodKind =>
  .record [(.name "method", .func [nat] [nat] kind.annotations)]))
#guard (CandidType.type (α := Callback .query × Callback .update × Callback .query)).toDid == "record { Callback; Basics_Callback; Callback }"
-- If a message had the first of them for both, the option would be `none`.
#guard (decodeCandid (Callback .query × Option (Callback .update)) (encodeCandid callbacks)).toOption == some callbacks

private structure Digit (base : Nat) where
  value : Nat
  lt : value < base
  deriving CandidType

private structure Numeral (base : Nat) where
  digits : Array (Digit base)
  deriving CandidType

private structure Index (κ : Type) [Ord κ] where
  places : Std.TreeMap κ Nat
  deriving CandidType

-- If a parameter changes nothing there, it is one type.
#guard (CandidType.type (α := Numeral 2 × Numeral 10)).toDid == "record { Numeral; Numeral }"
#guard (CandidType.type (α := Index String × @Index String ⟨fun a b => compare b a⟩)).toDid == "record { Index_text; Index_text }"

/-! ## Types that refuse values -/

private structure Even where
  half : Nat
  deriving BEq

private instance : CandidType Even := .via (condition := "even") (fun e => 2 * e.half) fun n => if n % 2 == 0 then .ok ⟨n / 2⟩ else .error s!"{n} is odd"

private structure Interval where
  first : Nat
  last : Nat
  ordered : first ≤ last
  deriving CandidType

/-- An `opt` whose value does not fit is `none`, but not if it is the Lean type that refuses it. -/
private def refused (α : Type) [CandidArgs α] [CandidArgs β] (message : β) : String :=
  match decodeCandid α (encodeCandid message) with
  | .ok _ => "accepted"
  | .error e => toString e

private def isRead (α : Type) [CandidArgs α] [CandidArgs β] (message : β) : Bool := (decodeCandid α (encodeCandid message)).toOption.isSome

#guard (decodeCandid (Option Even) (encodeCandid (some 4))).toOption == some (some ⟨2⟩)
#guard (decodeCandid (Option Even) (encodeCandid (some "4"))).toOption == some none
-- In the state of a canister that value would get lost. So there it is an error, for each kind of variable.
#eval show IO Unit from do
  let variables := [(← State.new (none : Option Nat)).persistent "state", (← FormerState.new (α := Option Nat)).persistent "former state",
    (← CertifiedState.new "x" (none : Option Nat)).persistent "certified state"]
  for x in variables do
    if (x.load (encodeCandid (some "4"))) matches .ok _ then throw (IO.userError s!"an upgrade would lose the value of a {x.name}")
#guard refused (Option Even) (some 5) == "0: 5 is odd"
#guard refused (Option Even) 5 == "0: 5 is odd"
#guard refused (Option (Array Even × Nat)) (some (#[4, 5], 1)) == "0.0.[]: 5 is odd"
#guard refused Interval (1, 2) != "accepted"
#guard refused (Option Interval) (some ({ first := 1, last := 2, ordered := by decide } : Interval)) == "accepted"

-- A field or a last argument that the sender leaves out is `none`, if its type is an `Option` or represented by one.
#guard (CandidType.via (id : Option Nat → _) .ok).default? == some none
#guard (readMessage (Export.argument (Option Nat) "b" 0) (encodeCandid ())).toOption == some none

/-- Alternatives with nothing but a proof. -/
private inductive Possible where
  | yes (proof : 1 < 2)
  | no (proof : 2 < 1)
  deriving CandidType

private inductive Said where
  | yes | no
  deriving CandidType

#guard isRead Possible Said.yes
#guard refused Possible Said.no == "0.no: 2 < 1 does not hold"

/-- Conditions on arguments without a name. In Candid they are the fields `_0_` and `_1_`. -/
private inductive Unnamed where
  | edge (_ : Nat) (small : ‹Nat› < 5) (_ : Nat) (even : ‹Nat› % 2 = 0)
  | node (_ : Nat) (small : ‹Nat› ≤ 7)
  deriving CandidType

private inductive Unlimited where
  | edge (_ _ : Nat)
  | node (_ : Nat)
  deriving CandidType

#guard isRead Unnamed (Unlimited.edge 4 6) && isRead Unnamed (Unlimited.node 7)
#guard refused Unnamed (Unlimited.edge 5 6) == "0.edge: _0_ < 5 does not hold"
#guard refused Unnamed (Unlimited.edge 4 5) == "0.edge: _1_ % 2 = 0 does not hold"
#guard refused Unnamed (Unlimited.node 8) == "0.node: _0_ ≤ 7 does not hold"

/-- More fields than one function reads, and proofs, of which the last needs the one before it. -/
private structure Checked where
  (a b c d e f g h i j k l m n o p q : Nat)
  ordered : a < b
  limits : Array Nat
  enough : b < limits.size
  within : q < limits[b]
  deriving CandidType

private structure Unchecked where
  (a b c d e f g h i j k l m n o p q : Nat := 0)
  limits : Array Nat := #[0, 10]
  deriving CandidType

private structure Shorter where
  (a b c d e f g h i j k l m n o p q : Nat := 0)
  deriving CandidType

#guard isRead Checked ({ b := 1 } : Unchecked)
#guard refused Checked ({} : Unchecked) == "0: a < b does not hold"
#guard refused Checked ({ b := 2 } : Unchecked) == "0: b < limits.size does not hold"
#guard refused Checked ({ b := 1, q := 10 } : Unchecked) == "0: q < limits[b] does not hold"
-- What does not fit the Candid type comes first.
#guard refused Checked ({} : Shorter) == "0: limits is missing"

/-- A condition that mentions a constant. Whoever sends a wrong value gets to see the condition, but not the value of the constant. -/
private def passphrase : String := "correct horse"
private structure Login where
  text : String
  right : text = passphrase
  deriving CandidType
private structure Attempt where
  text : String
  deriving CandidType
#guard refused Login ({ text := "correct horse" } : Attempt) == "accepted"
#guard refused Login ({ text := "a" } : Attempt) == "0: text = passphrase does not hold"

/-! ## How many values a message may have -/

-- 16 for each byte, whether they are read or passed over.
#guard isRead (Array (Unit × Unit × Bool)) (Array.replicate 100_000 ((), (), true))
#guard isRead (Array (Option Nat)) (Array.replicate 100_000 ((), (), (), true))
-- But of `null`s, 10,000 with the array they are in, and then one for each of the 11 bytes.
#guard isRead (Array Unit) (Array.replicate 10_010 ())
#guard !isRead (Array Unit) (Array.replicate 10_011 ())
-- More arrays do not have more together.
#guard isRead (Array (Array Unit)) (Array.replicate 100 (Array.replicate 100 ()))
#guard !isRead (Array (Array Unit)) (Array.replicate 100 (Array.replicate 101 ()))
-- It is the same with records that take no bytes, of which each is three values here, also if they are read as something else,
#guard isRead (Array (Unit × Unit)) (Array.replicate 3_345 ((), ()))
#guard !isRead (Array (Unit × Unit)) (Array.replicate 3_346 ((), ()))
#guard isRead (Array (Option Nat)) (Array.replicate 3_346 ((), ()))
#guard !isRead (Array (Option Nat)) (Array.replicate 3_347 ((), ()))
-- and if there are bytes beside them.
#guard isRead (Array (Option Nat)) (Array.replicate 7_392 (((), ()), true))
#guard !isRead (Array (Option Nat)) (Array.replicate 7_393 (((), ()), true))
-- The byte of an option is enough for an empty record in it.
#guard isRead (Array (Option Nothing)) (Array.replicate 100_000 (some Nothing.mk))

/-- A record as it was once, with one byte here, -/
private structure Before where
  a : Option Nat := none
  deriving CandidType
/-- and as it is now. -/
private structure Now where
  (a b c d e f g h i j : Option Nat := none)
  deriving CandidType
private structure Five where
  (a b c d e : Option Nat := none)
  deriving CandidType
private structure Six where
  (a b c d e f : Option Nat := none)
  deriving CandidType
private structure Nulls where
  a : Option Nat := none
  (b c d e f g h i j : Unit := ())
  deriving CandidType
private structure Later where
  a : Option Nat := none
  more : Option Now := none
  deriving CandidType
private inductive Letter where
  | a | b
  deriving CandidType
private structure Sent where
  a : Letter := .a
  (b c : Unit := ())
  deriving CandidType
private structure Three where
  a : Option Letter
  (b c : Option Nat)
  deriving CandidType
private inductive ChoiceBefore where
  | first (a : Option Nat)
  deriving CandidType
private inductive ChoiceNow where
  | first (a b c d e f g h i j k : Option Nat)
  deriving CandidType
private structure In (α : Type) where
  inner : α
  deriving CandidType
private structure InOption (α : Type) where
  inner : Option α
  other : Option Nat := none
  deriving CandidType

-- A structure has room for all its fields, so each of them counts for 3, also if the sender leaves it out,
#guard isRead (Array Now) (Array.replicate 10_349 ({} : Before))
#guard !isRead (Array Now) (Array.replicate 10_350 ({} : Before))
-- or sends a `null` for it, which has no byte either,
#guard isRead (Array Now) (Array.replicate 1_538 ({} : Nulls))
#guard !isRead (Array Now) (Array.replicate 1_539 ({} : Nulls))
-- and in a tuple, where each pair is a structure with two.
#guard isRead (Array (Unit × Unit × Unit × Bool)) (Array.replicate 7_389 ((), (), (), true))
#guard !isRead (Array (Unit × Unit × Unit × Bool)) (Array.replicate 7_390 ((), (), (), true))
-- The arguments of a constructor are fields too, if they have names or if there are several,
#guard !isRead (Array ChoiceNow) (Array.replicate 50_000 (ChoiceBefore.first none))
-- and an entry of a map is a pair.
#guard isRead (Std.HashMap Unit Unit) (Array.replicate 3_345 ((), ()))
#guard !isRead (Std.HashMap Unit Unit) (Array.replicate 3_346 ((), ()))
-- The `some` around a value that was sent without an option counts for 3 as well.
#guard isRead (Array (InOption (InOption Bool))) (Array.replicate 21_258 (In.mk (In.mk true)))
#guard !isRead (Array (InOption (InOption Bool))) (Array.replicate 21_259 (In.mk (In.mk true)))
-- But one byte can be enough for five fields, though not for six,
#guard isRead (Array Five) (Array.replicate 100_000 ({} : Before))
#guard !isRead (Array Six) (Array.replicate 100_000 ({} : Before))
-- and for three it is enough also if it is a variant that is read as an option, with two `null`s beside it.
#guard isRead (Array Three) (Array.replicate 100_000 ({} : Sent))
-- There can be any number of records with a byte for each field, and new fields can be in a structure of their own.
#guard isRead (Array Now) (Array.replicate 100_000 ({} : Now))
#guard isRead (Array Later) (Array.replicate 100_000 ({} : Before))
-- The canister's own data can have any number of values.
#guard (decodeCandid (Array Unit) (encodeCandid (Array.replicate 100_000 ())) (fuel := 2 ^ 62)).toOption.isSome
#guard (decodeCandid (Array Now) (encodeCandid (Array.replicate 100_000 ({} : Before))) (fuel := 2 ^ 62)).toOption.isSome

/-! ## The order of principals -/

/-- As that of `Array`. -/
def order : Gen (Option String) := do
  let bytes (n : Nat) : Gen (Array UInt8) := return (← times (← below n) do return (← below 3).toUInt8).toArray
  let (a, b) := (← bytes 5, ← bytes 5)
  return if compare (ByteArray.mk a) ⟨b⟩ == compare a b then none else some s!"{a} {b}"

example : Std.TransOrd Principal := inferInstance
example : Std.LawfulEqOrd Principal := inferInstance

/-! ## Maps and sets -/

/-- Reading a tree map gives what inserting its entries one after the other gives, also for what is done with it then. -/
def treeMap (cmp : Nat → Nat → Ordering) (pairs : List (Nat × Nat)) : Gen Bool := do
  let expected := pairs.foldl (fun m (k, a) => m.insert k a) (∅ : Std.TreeMap Nat Nat cmp)
  let expectedSet := pairs.foldl (fun s (k, _) => s.insert k) (∅ : Std.TreeSet Nat cmp)
  let .ok m := decodeCandid (Std.TreeMap Nat Nat cmp) (encodeCandid pairs) | return false
  let .ok s := decodeCandid (Std.TreeSet Nat cmp) (encodeCandid (pairs.map (·.1))) | return false
  let (new, old) := (← below 200, ← below 200)
  return m.toList == expected.toList && m.size == expected.size && (List.range 200).all (fun k => m[k]? == expected[k]?)
    && ((m.insert new 7).erase old).toList == ((expected.insert new 7).erase old).toList
    && s.toList == expectedSet.toList && ((s.insert new).erase old).toList == ((expectedSet.insert new).erase old).toList
    && encodeCandid m == encodeCandid expected.toArray && encodeCandid s == encodeCandid expectedSet.toArray

def containers : Gen (Option String) := do
  let keys ← anyKeys
  let pairs ← keys.mapM fun k => return (k, ← anyNat 70)
  -- Also in an order in which different keys are the same. A map keeps the last of these, and a set the first.
  for (order, cmp) in [("ascending", compare), ("descending", fun a b => compare b a), ("thirds", compareOn (· / 3))] do
    unless ← treeMap cmp pairs do return s!"{pairs}: a tree map, {order}"
  let last := Std.TreeMap.ofList pairs
  match decodeCandid (Std.HashMap Nat Nat) (encodeCandid pairs), decodeCandid (Std.HashSet Nat) (encodeCandid keys) with
  | .ok m, .ok s =>
    -- In the same order as well: from that come the bytes when it is written.
    unless m.toList == (Std.HashMap.ofList pairs).toList && s.toList == (Std.HashSet.ofList keys).toList
        && (List.range 200).all (fun k => m[k]? == last[k]? && s.contains k == last.contains k) do
      return s!"{pairs}: a hash map"
    unless encodeCandid m == encodeCandid m.toArray && encodeCandid s == encodeCandid s.toArray do return s!"{pairs}: writing a hash map"
  | _, _ => return s!"{pairs}: reading a hash map"
  -- In the state that an upgrade reads, equal keys are an error.
  let isKept (α : Type) [CandidType α] (saved : ByteArray) := (decodeCandid α saved (strict := true)).toOption.isSome
  let (saved, savedKeys) := (encodeCandid pairs, encodeCandid keys)
  for (kind, kept) in [("tree map", isKept (Std.TreeMap Nat Nat) saved), ("hash map", isKept (Std.HashMap Nat Nat) saved),
      ("tree set", isKept (Std.TreeSet Nat) savedKeys), ("hash set", isKept (Std.HashSet Nat) savedKeys)] do
    unless kept == (last.size == pairs.length) do return s!"{pairs}: a {kind} in the state"
  -- In one another. An inner array makes room for its elements while the outer one has not ended.
  let nested := pairs.map fun (k, a) => (k, (pairs.take (a % 50)).toArray)
  unless (decodeCandid (Array (Nat × Array (Nat × Nat))) (encodeCandid nested)).toOption == some nested.toArray do return s!"{nested}: arrays of arrays"
  let ofMaps := (Std.TreeMap.ofList nested).toList.map fun (k, inner) => (k, (Std.TreeMap.ofArray inner).toList)
  unless (decodeCandid (Std.TreeMap Nat (Std.TreeMap Nat Nat)) (encodeCandid nested)).toOption.map (·.toList.map fun (k, m) => (k, m.toList)) == some ofMaps do
    return s!"{nested}: maps of maps"
  return none

/-! ## Units of time -/

-- In nanoseconds, as the system counts.
#guard [nanoseconds 1, microseconds 1, milliseconds 1, seconds 1, minutes 1, hours 1, days 1] ==
  [1, 1_000, 1_000_000, 1_000_000_000, 60_000_000_000, 3_600_000_000_000, 86_400_000_000_000]
-- In seconds: `boundedWait` waits for five minutes, if no other time is given.
#guard (remote .anonymous "m" : Call Unit).boundedWait.wait == .bounded 300

/-! ## Base64 -/

-- The examples of RFC 4648.
#guard ["", "f", "fo", "foo", "foob", "fooba", "foobar"].map (Base64.encode ·.toUTF8) == ["", "Zg==", "Zm8=", "Zm9v", "Zm9vYg==", "Zm9vYmE=", "Zm9vYmFy"]
-- All characters, in the order of their values.
#guard Base64.encode (hex! "00108310518720928b30d38f41149351559761969b71d79f8218a39259a7a29aabb2dbafc31cb3d35db7e39ebbf3dfbf") ==
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
#guard ["A", "AA", "AAA", "=", "==", "====", "A===", "AA=A", "A=AA", "AA==AAAA", "AA A", "AA-_", "AAA\n", "AAé"].all (Base64.decode? · == none)

/-- Random bytes are the same after they have been written and read. -/
def base64 : Gen (Option String) := do
  let bytes : ByteArray := ⟨((← times (← below 20) (below 256)).map (·.toUInt8)).toArray⟩
  let text := Base64.encode bytes
  return if text.length == (bytes.size + 2) / 3 * 4 && Base64.decode? text == some bytes then none else some s!"{bytes} is written as {text}"

/-- The time grows with the size, and not with its square: a whole stable memory can be read in this way. -/
def largeBase64 : IO Unit := do
  let bytes : ByteArray := ⟨(Array.range 1_000_000).map (·.toUInt8)⟩
  let start ← IO.monoMsNow
  unless Base64.decode? (Base64.encode bytes) == some bytes do throw (.userError "1 MB is not the same after it has been written and read")
  unless (← IO.monoMsNow) < start + 5000 do throw (.userError s!"1 MB takes {(← IO.monoMsNow) - start} ms")

end Tests.Basics

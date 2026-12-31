/-
`IC.Candid` against `Candid`, dfinity's executable specification.

For Lean types of every shape, messages are made up whose types are the Lean type's Candid type
with random changes, as if the sender had another version of the interface, and whose bytes
have sometimes been changed as well. IC's decoder must say of each what `Candid.decodeAt` says:
the same values, that the values do not fit, or the same error at the same byte, also when the
number of values is limited. The limit is at most 10,000 here, as IC counts some of the values
after these for more than one (`Input.dear`).
-/
import Candid.DecodeAt
import IC.Candid.Containers
import IC.Candid.Derive
import IC.Candid.Reference
import Tests.Random

namespace Tests.Candid

open IC IC.Candid
open _root_.Candid (Value Slot Composite Primitive FieldId RawTypeTable TypeTable)

/-! ## The types -/

structure Account where
  owner : Principal
  subaccount : Option ByteArray
  deriving CandidType

inductive TransferError where
  | BadFee (expected_fee : Nat)
  | InsufficientFunds (balance : Nat)
  | TemporarilyUnavailable
  | GenericError (error_code : Nat) (message : String)
  | Code (_ : UInt8)
  | Pair : Nat → Option String → TransferError
  deriving CandidType

structure Generic (α β : Type) where
  a : α
  b : Array β
  _7_ : Option β
  deriving CandidType

inductive Tree (α : Type) where
  | leaf
  | node (left : Tree α) (value : α) (right : Tree α)
  deriving CandidType

structure Rose where
  children : List Rose
  label : Option String
  deriving CandidType

structure Numbers where
  n8 : UInt8
  n16 : UInt16
  n32 : UInt32
  n64 : UInt64
  i8 : Int8
  i16 : Int16
  i32 : Int32
  i64 : Int64
  f32 : Float32
  f64 : Float
  nat : Nat
  int : Int
  bool : Bool
  deriving CandidType

structure Nulls where
  a : Unit
  b : Reserved
  c : Option (Option Unit)
  deriving CandidType

/-- The key of a map. -/
inductive Key where
  | number (n : Nat)
  | nothing
  deriving CandidType, BEq, Hashable, Ord

/-- What it is for a sender who has a later version. -/
inductive LaterKey where
  | number (n : Nat)
  | nothing
  | later (n : Nat)
  deriving CandidType

structure References where
  callback : MethodRef .query (Account → Option Nat → Except TransferError Nat)
  ledger : ServiceRef (.service [("transfer", Signature.type .update (Account → Nat → Nat)), ("name", Signature.type .query String)])
  notify : Option (MethodRef .oneway (Array Rose → Unit))
  deriving CandidType

/-- References whose types have parts in common. That of `next` has the type itself in it. -/
structure Page where
  next : Option (MethodRef .query (Nat → Page))
  account : Array (Option (MethodRef .query (Nat → Account)))
  accounts : Option (MethodRef .query (Nat → Array Account))
  deriving CandidType

/-- More fields than one function reads (`Derive.groupSize`). -/
structure Many (α β : Type) where
  (a b c d e f g h i j : Option α)
  (k l m n o p q r s t : β)
  (u v w x y z : Unit)
  (A B C D : Option Reserved)
  (E F : Array (Option β))
  _7_ : Option (α × β)
  _4000000000_ : α
  deriving CandidType

/-- The same in a type that is in itself. -/
inductive Long where
  | short (n : Nat)
  | long (a b c d e f g h i j k l m n o p : Option Nat) (q r : Nat) (s : Option Long) (t : Array Long)
  | plain (_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ : Option Bool)
  deriving CandidType

/-- More alternatives than are compared one after the other (`Derive.search`), with and without values. -/
inductive Alternatives where
  | one | two | three | four | five | six
  | seven (n : Nat)
  | eight (_ : String)
  | nine (a : Option Nat) (b : Array Alternatives)
  | ten (_ : Unit)
  | _11_ (_ : Reserved)
  deriving CandidType

mutual
/-- What is in it depends on `kind`, which is not a type. It also has itself in it, as a value and in the type of a method. -/
structure Feed (kind : MethodKind) where
  items : Array Nat
  next : Option (Next kind)
  deriving CandidType
inductive Next (kind : MethodKind) where
  | feed (_ : Feed kind)
  | method (_ : MethodRef kind (Nat → Feed kind))
  deriving CandidType
end

/-! ## The two decoders -/

/-- What a decoder says of a message. -/
inductive Verdict where
  | values (vs : List Value)
  | mismatch
  | error (position : Nat) (rejection : _root_.Candid.Rejection)
  deriving Repr

/-- `Float.toBits` has one NaN, so that is all that can be compared. -/
partial def canonical : Value → Value
  | .float32 b => .float32 (Float32.ofBits b).toBits
  | .float64 b => .float64 (Float.ofBits b).toBits
  | .opt v => .opt (canonical v)
  | .vec vs => .vec (vs.map canonical)
  | .record fs => .record (fs.map fun (i, v) => (i, canonical v))
  | .variant i v => .variant i (canonical v)
  | v => v

def Verdict.beq : Verdict → Verdict → Bool
  | .values a, .values b => a.map canonical == b.map canonical
  | .mismatch, .mismatch => true
  | .error p r, .error p' r' => p == p' && r == r'
  | _, _ => false

structure Subject where
  name : String
  types : List Ty
  decode : ByteArray → (fuel : Nat) → Except String Verdict
  deriving Inhabited

/-- What IC's decoder says. The value it reads is encoded again, for the specification to read. -/
def subject (name : String) (α : Type) [CandidArgs α] : Subject where
  name
  types := CandidArgs.types α
  decode bytes fuel := match readMessage (α := α) (CandidArgs.decode 0) bytes fuel with
    | .error (.malformed e) => .ok (.error e.position e.rejection)
    | .error (.mismatch ..) => .ok .mismatch
    | .ok a => match _root_.Candid.decode (encodeCandid a) with
      | .ok m => .ok (.values m.values)
      | .error e => .error s!"wrote a malformed message: {e.message}"

/-- A container. It must have what `make` makes of the array that is read from the same message, or the same error.
The array is compared with the specification. -/
def container (name : String) (γ : Type) {ε : Type} [CandidType γ] [CandidType ε] [BEq ε] (make : Array ε → γ)
    (elements : γ → List ε) : Subject where
  name
  types := CandidArgs.types γ
  decode bytes fuel := do
    let read (α : Type) [CandidType α] : Except Unreadable α := readMessage (CandidArgs.decode 0) bytes fuel
    match read γ, read (Array ε) with
    | .ok c, .ok a => unless elements c == elements (make a) do throw "other elements than in the array"
    | .error e, .error e' => unless toString e == toString e' do throw s!"{e}, but in the array {e'}"
    | .ok _, .error e => throw s!"no error, but in the array {e}"
    | .error e, .ok _ => throw s!"{e}, but no error in the array"
    (subject name (Array ε)).decode bytes fuel

/-- An order in which different keys are the same. A map keeps the last of these, and a set the first. -/
def thirds : Key → Key → Ordering := compareOn fun
  | .number n => n / 3
  | .nothing => 0

def maps : Array Subject := #[
  container "TreeMap" (Std.TreeMap Key (Option Nat)) (.ofArray · _) (·.toList),
  container "TreeMap, descending" (Std.TreeMap Key (Option Nat) fun a b => compare b a) (.ofArray · _) (·.toList),
  container "TreeMap, thirds" (Std.TreeMap Key (Option Nat) thirds) (.ofArray · _) (·.toList),
  container "HashMap" (Std.HashMap Key (Option Nat)) .ofArray (·.toList),
  container "List" (List (Key × Option Nat)) (·.toList) id ]

def sets : Array Subject := #[
  container "TreeSet" (Std.TreeSet Key) (.ofArray · _) (·.toList),
  container "TreeSet, thirds" (Std.TreeSet Key thirds) (.ofArray · _) (·.toList),
  container "HashSet" (Std.HashSet Key) .ofArray (·.toList) ]

def subjects : Array Subject := maps ++ sets ++ #[
  subject "Nat" Nat,
  subject "Int" Int,
  subject "Option Int" (Option Int),
  subject "Option (Option Nat)" (Option (Option Nat)),
  subject "String" String,
  subject "ByteArray" ByteArray,
  subject "Array UInt8" (Array UInt8),
  subject "List (Option UInt64)" (List (Option UInt64)),
  subject "Array Unit" (Array Unit),
  subject "Reserved" Reserved,
  subject "Unit" Unit,
  subject "Principal" Principal,
  subject "Account" Account,
  subject "TransferError" TransferError,
  subject "Except TransferError Nat" (Except TransferError Nat),
  subject "Generic" (Generic Int (Nat × String)),
  subject "Tree" (Tree Int),
  subject "Rose" Rose,
  subject "Numbers" Numbers,
  subject "Nulls" (Array Nulls),
  subject "Many" (Many Nat String),
  subject "Many in Many" (Option (Many Bool (Many Int Unit))),
  subject "Long" Long,
  subject "Alternatives" (Array Alternatives),
  subject "References" References,
  subject "Option References" (Option References),
  subject "Args" (Args (Account × Option Nat × Principal × Option Bool)),
  subject "Tuple" (Nat × Option String × Bool × (Int × Unit) × Option Nat),
  subject "Empty" (Option Empty),
  subject "Pairs in pairs" (((((Reserved × Nat) × Unit) × Unit) × Option Unit) × Reserved),
  subject "Pages" (Array Page),
  subject "Feeds" (Args (Feed .query × Feed .update)) ]

/-! ## Messages -/

def primitives : Array Primitive := #[.null, .bool, .nat, .int, .nat8, .nat16, .nat32, .nat64, .int8, .int16, .int32,
  .int64, .float32, .float64, .text, .reserved, .empty, .principal]

/-- Any slot of a table of `size` entries. -/
def anySlot (size : Nat) : Gen Slot := do
  if size > 0 && (← once 2) then return .ref (← below size) else return .primitive (← pick primitives)

/-- A slot changed a little: into one that may be a subtype, or into any. -/
def changeSlot (size : Nat) (t : Slot) : Gen Slot := do
  match t, ← below 4 with
  | .primitive .int, 0 | .primitive .int, 1 => return .primitive .nat
  | .primitive .nat8, 0 | .primitive .nat8, 1 => return .primitive .nat8
  | _, _ => anySlot size

def changeFields (size : Nat) (fs : List (FieldId × Slot)) : Gen (List (FieldId × Slot)) := do
  match ← below 5 with
  | 0 => let i ← below fs.length; return fs.eraseIdx i
  | 1 => return (← anyNat 32).toUInt32 :: fs.map (·.1) |>.eraseDups |>.zip (← times (fs.length + 1) (anySlot size))
  | 2 => return ((← anyNat 32).toUInt32, ← anySlot size) :: fs
  | _ =>
    let i ← below fs.length
    let t ← changeSlot size ((fs[i]?.map (·.2)).getD default)
    return fs.modify i fun (id, _) => (id, t)

def changeEntry (size : Nat) (c : Composite) : Gen Composite := do
  if ← once 12 then return .future (-25 - (← below 100)) [1, 2, 3]
  match c with
  | .opt t => return .opt (← changeSlot size t)
  | .vec t => return .vec (← changeSlot size t)
  | .record fs => return .record (← changeFields size fs)
  | .variant fs => return .variant (← changeFields size fs)
  | .func args rets ann => match ← below 4 with
    | 0 => return .func args rets [if ← once 2 then .query else .compositeQuery]
    | 1 => return .func (args ++ [← anySlot size]) rets ann
    | 2 => return .func args (rets ++ [← anySlot size]) ann
    | _ => return .func (args.drop 1) (rets.drop 1) ann
  | .service ms => match ← below 2 with
    | 0 => return .service (ms.drop 1)
    | _ => return .service (("other", (ms.head?.map (·.2)).getD default) :: ms)
  | c => return c

/-- The sender's types: the receiver's, with a few changes. -/
def senderTypes (table : RawTypeTable) (types : List Slot) : Gen (Option (TypeTable × List Slot)) := do
  let mut entries := table.entries
  let mut types := types
  for _ in [0:← below 4] do
    match ← below 6 with
    | 0 => -- An option around something.
      let t ← anySlot entries.size
      entries := entries.push (.opt t)
      if ← once 2 then types := types.modify (← below types.length) fun t' => if t' == t then .ref entries.size else t'
    | 1 => let i ← below types.length; let t ← anySlot entries.size; types := types.set i t
    | 2 => if ← once 2 then types := types.dropLast else types := types ++ [← anySlot entries.size]
    | 3 => -- A new root around an old one.
      let i ← below types.length
      let some t := types[i]? | continue
      types := types.set i (.ref entries.size)
      entries := entries.push (← pick #[.opt t, .vec t, .record [(0, t)], .variant [(1, t)]])
    | _ =>
      let i ← below entries.size
      let some c := entries[i]? | continue
      entries := entries.set! i (← changeEntry entries.size c)
  return do return (← (RawTypeTable.mk entries).check, types)

/-- A value of a type, or nothing if none was found. `depth` bounds it. This follows `value` in
Candid's own tests, `lean/Oracle/Differential.lean`. -/
partial def anyValue (T : TypeTable) (depth : Nat) (t : Slot) : Gen (Option Value) := do
  match t with
  | .primitive p => match p with
    | .null | .reserved => return some .null
    | .empty => return none
    | .bool => return some (.bool (← once 2))
    | .nat => return some (.nat (← anyNat 150))
    | .int => let n ← anyNat 150; return some (.int (if ← once 2 then n else -n))
    | .nat8 => return some (.nat8 (← anyNat 8).toUInt8)
    | .nat16 => return some (.nat16 (← anyNat 16).toUInt16)
    | .nat32 => return some (.nat32 (← anyNat 32).toUInt32)
    | .nat64 => return some (.nat64 (← anyNat 64).toUInt64)
    | .int8 => return some (.int8 (← anyNat 8).toUInt8.toInt8)
    | .int16 => return some (.int16 (← anyNat 16).toUInt16.toInt16)
    | .int32 => return some (.int32 (← anyNat 32).toUInt32.toInt32)
    | .int64 => return some (.int64 (← anyNat 64).toUInt64.toInt64)
    | .float32 => return some (.float32 (← anyNat 32).toUInt32)
    | .float64 => return some (.float64 (← anyNat 64).toUInt64)
    | .text => return some (.text (← pick #["", "a", "héllo", "日本語", "😀"]))
    | .principal => return some (.principal ((← times (← below 30) (below 256)).map (·.toUInt8)))
  | .ref i => match T.lookup? i with
    | some (.opt t) =>
      if depth = 0 || (← once 3) then return some .null
      match ← anyValue T (depth - 1) t with
      | some v => return some (.opt v)
      | none => return some .null
    | some (.vec t) =>
      let n ← if depth = 0 then pure 0 else below 4
      return some (.vec ((← times n (anyValue T (depth - 1) t)).filterMap id))
    | some (.record fs) =>
      if depth = 0 then return none
      let vs ← (_root_.Candid.sortById fs).mapM fun (id, t) => do return (← anyValue T (depth - 1) t).map (id, ·)
      return (vs.mapM id).map .record
    | some (.variant fs) =>
      if depth = 0 || fs.isEmpty then return none
      for _ in [0:4] do
        let some (id, t) := fs[← below fs.length]? | continue
        if let some v ← anyValue T (depth - 1) t then return some (.variant id v)
      return none
    | some (.func ..) => return some (.func ((← times (← below 5) (below 256)).map (·.toUInt8)) "method")
    | some (.service _) => return some (.service ((← times (← below 5) (below 256)).map (·.toUInt8)))
    | _ => return some .null

/-- The start of a message with values of these types. -/
def headerOf (T : TypeTable) (types : List Slot) : List UInt8 :=
  _root_.Candid.magic ++ _root_.Candid.lebList T.raw.entries.toList Composite.encode ++ _root_.Candid.lebList types Slot.encode

/-- The bytes with one changed, inserted, removed, or with some missing at the end. -/
def damage (bytes : ByteArray) : Gen ByteArray := do
  let xs := bytes.toList
  -- Mostly past the magic number.
  let i ← if ← once 10 then below xs.length else (4 + ·) <$> below (xs.length - 4)
  let b := (← if ← once 2 then below 4 else below 256).toUInt8
  let xs := match ← below 5 with
    | 0 | 1 => xs.set i b
    | 2 => xs.insertIdx i b
    | 3 => xs.eraseIdx i
    | _ => xs.take i
  return ⟨xs.toArray⟩

/-- A message whose types are mostly records of records, which start at the same byte. Such a
type may contain itself at no cost, and then has no value: a decoder has to notice. The first
fields have the labels that the receiver looks for. -/
def records (table : RawTypeTable) : Gen ByteArray := do
  let labels := (table.entries.toList.flatMap fun | .record fs => fs.map (·.1) | _ => []) ++ [0, 1, 2]
  let size := 1 + (← below 5)
  let slot : Gen Slot := do
    if (← once 4) then return .primitive (← pick #[.null, .reserved, .nat8, .nat]) else return .ref (← below size)
  let entries ← times size do
    match ← below 12 with
    | 0 => return Composite.opt (← slot)
    | 1 => return .vec (← slot)
    | 2 => return .variant [(← pick labels.toArray, ← slot)]
    | _ =>
      let ids := (← times (← below 4) (pick labels.toArray)).eraseDups
      return .record (_root_.Candid.sortById (← ids.mapM fun id => return (id, ← slot)))
  let types := [← slot]
  return ⟨(_root_.Candid.magic ++ _root_.Candid.lebList entries Composite.encode ++ _root_.Candid.lebList types Slot.encode ++
    (← times (← below 4) (below 3)).map (·.toUInt8)).toArray⟩

/-! ## The comparison -/

structure Counts where
  values : Nat := 0
  mismatches : Nat := 0
  errors : Nat := 0
  exhausted : Nat := 0
  deriving Repr

def expected (types : List Ty) (bytes : ByteArray) (fuel : Nat) : Except String Verdict := do
  let (table, slots) := internAll types
  let some table := table.check | throw "the type table of the Lean type is not well formed"
  match _root_.Candid.decodeAt bytes table slots (some fuel) with
  | .error e => return .error e.position e.rejection
  | .ok (.ok (some vs)) => return .values vs
  | .ok (.ok none) => return .mismatch
  | .ok (.error _) => throw "an outcome that no Lean type should have"

def check (s : Subject) (bytes : ByteArray) (fuel : Nat) (counts : Counts) : IO Counts := do
  let fail (message : String) : IO Counts :=
    throw (IO.userError s!"{s.name}, message {bytes.toList}, at most {fuel} values: {message}")
  match expected s.types bytes fuel, s.decode bytes fuel with
  | .error e, _ | _, .error e => fail e
  | .ok e, .ok v =>
    unless e.beq v do let _ ← fail s!"expected {repr e}, got {repr v}"
    return match e with
      | .values _ => { counts with values := counts.values + 1 }
      | .mismatch => { counts with mismatches := counts.mismatches + 1 }
      | .error _ .tooManyValues => { counts with exhausted := counts.exhausted + 1 }
      | .error .. => { counts with errors := counts.errors + 1 }

/-- Checks `rounds` random messages for each type. -/
def differential (seed rounds : Nat) (subjects : Array Subject := subjects) : IO Counts := do
  let mut g := mkStdGen seed
  let mut counts : Counts := {}
  for s in subjects do
    let (table, slots) := internAll s.types
    for _ in [0:rounds] do
      let (message, g') := (do
        let some (T, types) ← senderTypes table slots | return none
        let bytes ← if ← once 4 then
            -- Any bytes at all for the values. Only so can a type without finite values come up.
            pure (⟨(headerOf T types ++ (← times (← below 12) (below 4)).map (·.toUInt8)).toArray⟩ : ByteArray)
          else
            let depth := 1 + (← below 6)
            let some values := (← types.mapM (anyValue T depth)).mapM id | return none
            let some bytes := _root_.Candid.encode T types values | return none
            if ← once 3 then damage bytes else pure bytes
        let fuel ← if ← once 5 then below 20 else pure 10000
        return some (bytes, fuel) : Gen (Option (ByteArray × Nat))).run g
      g := g'
      if let some (bytes, fuel) := message then counts ← check s bytes fuel counts
  return counts

/-- Checks `rounds` messages of `records` for each type. -/
def recordsWithoutValues (seed rounds : Nat) : IO Counts := do
  let mut g := mkStdGen seed
  let mut counts : Counts := {}
  for s in subjects do
    let (table, _) := internAll s.types
    for _ in [0:rounds] do
      let ((bytes, fuel), g') := (do return (← records table, ← if ← once 3 then below 12 else pure 10000) : Gen _).run g
      g := g'
      counts ← check s bytes fuel counts
  return counts

/-- A message with many keys, or with keys and values. -/
def manyKeys (values : Bool) : Gen ByteArray := do
  let keys ← anyKeys
  let unknown ← below (3 * keys.length)
  let keys := keys.mapIdx fun i k => if i = unknown then .later k else if k = 0 then LaterKey.nothing else .number k
  let bytes ← if values then encodeCandid <$> keys.mapM fun k => return (k, ← anyNat 70) else pure (encodeCandid keys)
  if ← once 2 then damage bytes else return bytes

/-- Checks `rounds` messages of `manyKeys` for each container. -/
def longContainers (seed rounds : Nat) : IO Counts := do
  let mut g := mkStdGen seed
  let mut counts : Counts := {}
  for (s, values) in maps.map (·, true) ++ sets.map (·, false) do
    for _ in [0:rounds] do
      let ((bytes, fuel), g') := (do return (← manyKeys values, ← if ← once 5 then below 300 else pure 10000) : Gen _).run g
      g := g'
      counts ← check s bytes fuel counts
  return counts

end Tests.Candid

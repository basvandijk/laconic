/-
Keys as bytes (`IC.StableKey`). It is also proved that a key can be read back, that the order of the bytes is that of the keys, and
which keys a range has. But the proofs are about the definitions, and this runs what the compiler makes of them, with the functions of
the runtime that stand for some. All the rest is only tested, such as how long keys are, what it takes to write and to read them, and
which changes of their types are accepted.
-/
import IC.StableKey.Derive
import Tests.Random

namespace Tests.Keys

open IC IC.StableKey

attribute [local instance] lexOrd

/-! ## Random keys -/

/-- Keys that are often close to each other. -/
class Any (α : Type) where
  any : Gen α

export Any (any)

/-- Numbers of up to 11 bytes, sometimes 300, and many at the borders where the number of bytes changes. -/
instance : Any Nat := ⟨do
  let most := if ← once 8 then 300 else 11
  if ← once 2 then anyNat (8 * most) else return 256 ^ (← below most) + (← below 4) - (← below 3)⟩
instance : Any Int := ⟨do let n ← any (α := Nat); return if ← once 2 then n else -n⟩
instance : Any UInt8 := ⟨return (← pick #[0, 1, 2, 3, 127, 128, 254, 255]) + (← below 2).toUInt8⟩
instance : Any UInt16 := ⟨return (← any (α := Nat)).toUInt16⟩
instance : Any UInt32 := ⟨return (← any (α := Nat)).toUInt32⟩
instance : Any UInt64 := ⟨return (← any (α := Nat)).toUInt64⟩
instance : Any Int8 := ⟨return (← any (α := UInt8)).toInt8⟩
instance : Any Int16 := ⟨return (← any (α := UInt16)).toInt16⟩
instance : Any Int32 := ⟨return (← any (α := UInt32)).toInt32⟩
instance : Any Int64 := ⟨return (← any (α := UInt64)).toInt64⟩
instance : Any Bool := ⟨once 2⟩
instance : Any Char := ⟨do
  let border ← pick #[0, 0x7f, 0x80, 0x7ff, 0x800, 0xd7ff, 0xe000, 0xffff, 0x10000, 0x10ffff, 97]
  return Char.ofNat (border + (← below 3) - (← below 3))⟩
instance : Any String := ⟨return String.ofList (← times (← below 5) (any (α := Char)))⟩
/-- Short, or of the size of principals and hashes, and with many bytes that are written in another way. -/
def anyBytes : Gen ByteArray := do
  let size ← if ← once 4 then below 40 else below 5
  return (← times size (any (α := UInt8))).toByteArray
instance : Any ByteArray := ⟨anyBytes⟩
instance : Any Principal := ⟨return (Principal.ofBytes? ((← anyBytes).extract 0 29)).getD .anonymous⟩
instance [Any α] : Any (Option α) := ⟨do if ← once 3 then return none else return some (← any)⟩
instance [Any α] [Any β] : Any (α × β) := ⟨return (← any, ← any)⟩
instance [Any α] : Any (Down α) := ⟨return ⟨← any⟩⟩
instance : Any (Fin 1000) := ⟨return ⟨(← any (α := Nat)) % 1000, Nat.mod_lt _ (by decide)⟩⟩
instance : Any { bytes : ByteArray // bytes.size = n } := ⟨do
  let bytes : Vector UInt8 n ← Vector.ofFnM fun _ => any
  return ⟨⟨bytes.toArray⟩, bytes.size_toArray⟩⟩
instance : Any Digest := ⟨return ⟨← any, ← any, ← any, ← any, ← any, ← any, ← any, ← any⟩⟩
deriving instance Ord for Digest

/-! ## Types of keys -/

structure Entry where
  owner : Principal
  id : Nat
  deriving Ord, StableKey, OrderedKey
instance : Any Entry := ⟨return { owner := ← any, id := ← any }⟩

structure Deep where
  entry : Entry
  kind : String
  at' : Option Int
  positive : entry.id ≠ 7
  deriving Ord, StableKey, OrderedKey
instance : Any Deep := ⟨do
  let entry ← any
  if h : entry.id ≠ 7 then return { entry, kind := ← any, at' := ← any, positive := h }
  else return { entry := { entry with id := 8 }, kind := ← any, at' := ← any, positive := by simp }⟩

inductive Color where
  | red | green | blue
  deriving Ord, StableKey, OrderedKey, Inhabited
instance : Any Color := ⟨pick #[.red, .green, .blue]⟩

inductive Item where
  | user (owner : Principal)
  | order (number : UInt64) (color : Color)
  | none
  | setting (name : String) (value : Option ByteArray)
  deriving Ord, StableKey, OrderedKey
instance : Any Item := ⟨do match ← below 4 with
  | 0 => return .user (← any)
  | 1 => return .order (← any) (← any)
  | 2 => return .none
  | _ => return .setting (← any) (← any)⟩

/-- The same number of bytes in each key, and something behind them. -/
structure Block where
  hash : { bytes : ByteArray // bytes.size = 2 }
  height : Nat
  deriving Ord, StableKey, OrderedKey
instance : Any Block := ⟨return { hash := ← any, height := ← any }⟩

/-! ## Tests -/

def contains (range : StableKey.Range κ) (bytes : ByteArray) : Bool :=
  (compare range.start bytes).isLE && match range.stop with
    | some stop => compare bytes stop == .lt
    | none => true

def isPrefix (a b : ByteArray) : Bool := a.size ≤ b.size && b.extract 0 a.size == a

/-- What must hold for any three keys. -/
def laws (α : Type) [Any α] [Ord α] [StableKey α] : Gen (Except String Unit) := do
  let a : α ← any
  let b : α ← any
  let k : α ← any
  let before ← anyBytes
  let after ← anyBytes
  return do
    let check (what : String) (holds : Bool) : Except String Unit := unless holds do
      throw s!"{what}: {[a, b, k].map fun a => (toBytes a).toList}"
    let same (a : Option α) (b : α) : Bool := a.any fun a => compare a b == .eq && toBytes a == toBytes b
    check "reading a key" (same (ofBytes? (toBytes a)) a)
    let inside := before ++ push a .empty ++ after
    check "reading a key among other bytes" <| match read (α := α) inside before.size with
      | .ok a' next => same (some a') a && next + after.size == inside.size
      | .error => false
    check "the order" (compare (toBytes a) (toBytes b) == compare a b)
    check "the order with more bytes" <|
      compare (push a .empty ++ before) (push b .empty ++ after) == (compare a b).then (compare before after)
    check "a beginning" (isPrefix (push a .empty) (push b .empty) == (compare a b == .eq))
    let isIn (what : String) {ρ : Type} [StableKey.ToRange ρ α] (range : ρ) (expected : Bool) :=
      check what (contains (StableKey.ToRange.toRange range) (toBytes k) == expected)
    let (ak, kb) := (compare a k, compare k b)
    isIn "a...=b" (a...=b) (ak.isLE && kb.isLE)
    isIn "a...b" (a...b) (ak.isLE && kb == .lt)
    isIn "a...*" (a...*) ak.isLE
    isIn "a<...=b" (a<...=b) (ak == .lt && kb.isLE)
    isIn "a<...b" (a<...b) (ak == .lt && kb == .lt)
    isIn "a<...*" (a<...*) (ak == .lt)
    isIn "*...=b" (*...=b) kb.isLE
    isIn "*...b" (*...b) (kb == .lt)
    isIn "*...*" (*...* : Std.Rii α) true

/-- The keys with a given beginning. -/
def beginnings (π κ : Type) [Any π] [Any κ] [Ord π] [StableKey κ] [KeyBeginning π κ] : Gen (Except String Unit) := do
  let k : κ ← any
  let first : π := KeyBeginning.first k
  let p : π ← if ← once 2 then pure first else any
  let a : κ ← any
  let under := StableKey.Range.under (κ := κ) p
  let behind := StableKey.ToRange.toRange (a<...*)
  return if contains under (toBytes k) == (compare p first == .eq)
      && contains (under ∩ behind) (toBytes k) == (contains under (toBytes k) && contains behind (toBytes k)) then .ok ()
    else .error s!"a beginning of {(toBytes k).toList}"

/-- The texts with a given beginning. -/
def startingWith : Gen (Except String Unit) := do
  let text : String ← any
  let first ← if ← once 2 then pure (String.ofList (text.toList.take (← below 4))) else any
  return if contains (StableKey.Range.startingWith first) (toBytes text) == first.toList.isPrefixOf text.toList then .ok ()
    else .error s!"{repr text} begins with {repr first}"

/-- How many bytes a number takes. -/
def sizes : Gen (Except String Unit) := do
  let n ← anyNat 5000
  let bytes := if n = 0 then 0 else n.log2 / 8 + 1
  let data ← anyBytes
  let special := data.toList.countP (· ≤ 1)
  return if (toBytes n).size == bytes / 255 + 1 + bytes && (toBytes (n : Int)).size == bytes / 255 + 2 + bytes
      && (push data .empty).size == data.size + special + 1 && (toBytes data).size == data.size
    then .ok () else .error s!"the size of {n} or {data.toList}"

/-- The key of a hash has the bytes of the hash. -/
def hashes : Gen (Except String Unit) := do
  let digest : Digest ← any
  return if toBytes digest == digest.bytes && ofBytes? digest.bytes == some digest then .ok ()
    else .error s!"the hash {digest.bytes.toList}"

/-- Keys of so many bytes. No map has them, but a caller of a canister can ask for them. -/
def long (size : Nat) : IO Unit := do
  let start ← IO.monoMsNow
  let check (what : String) (holds : Bool) : IO Unit := unless holds do throw (IO.userError s!"{what} of {size} bytes")
  let n := 1 <<< (8 * size) - 1
  check "a number" (ofBytes? (toBytes n) == some n)
  check "a negative number" (ofBytes? (toBytes (-n : Int)) == some (-n : Int))
  let text := "".pushn 'x' size
  let beginning := StableKey.Range.startingWith text
  check "the beginning of a text" (contains beginning (toBytes (text.push 'y')) && !contains beginning (toBytes "y"))
  -- The bytes of this number are all 255. So the range ends where the byte in front of them is one more.
  let under := StableKey.Range.under (κ := Nat × Nat) n
  check "the beginning of a pair" (contains under (toBytes (n, 0)) && !contains under (toBytes (n + 1, 0)))
  -- This takes less than a second. If a function takes quadratic time, it takes minutes.
  let time := (← IO.monoMsNow) - start
  if time > 20000 then throw (IO.userError s!"keys of {size} bytes take {time} ms")

-- A canister has too little stack for a function that calls itself for each byte. In a native program clang may make a loop of it, but
-- Lean's interpreter, which runs this, does not.
#guard contains (StableKey.Range.startingWith ("".pushn 'x' 3000000)) (toBytes ("".pushn 'x' 3000001))

/-! ## Keys of an earlier version -/

/-- `Color` with one more. -/
inductive Color' where
  | red | green | blue | black
  deriving Ord, StableKey, Inhabited
instance : Any Color' := ⟨pick #[.red, .green, .blue, .black]⟩

/-- `Item` with other names, more constructors, and a structure in place of two arguments. -/
structure Order where
  number : UInt64
  color : Color'
  deriving Ord, StableKey
inductive Item' where
  | user (principal : ByteArray)
  | order (order : Order)
  | none
  | setting (key : String) (value : Option ByteArray)
  | more (n : Nat)
  deriving Ord, StableKey
instance : Any Item' := ⟨do match ← below 5 with
  | 0 => return .user (← any)
  | 1 => return .order { number := ← any, color := ← any }
  | 2 => return .none
  | 3 => return .setting (← any) (← any)
  | _ => return .more (← any)⟩

/-- A structure with a condition, inside of another one, and as an argument. -/
structure Span where
  first : Nat
  last : Nat
  ordered : first ≤ last
  deriving Ord, StableKey
instance : Any Span := ⟨do
  let first ← any
  let last ← any
  if h : first ≤ last then return { first, last, ordered := h } else return { first, last := first, ordered := by simp }⟩
inductive Choice where
  | nat (n : Nat)
  | span (span : Span)
  deriving Ord, StableKey
instance : Any Choice := ⟨do if ← once 2 then return .nat (← any) else return .span (← any)⟩
inductive Choice' where
  | nat (n : Nat)
  | span (span : Nat × Nat)
  | small (n : Fin 1000)
  deriving Ord, StableKey
instance : Any Choice' := ⟨do match ← below 3 with | 0 => return .nat (← any) | 1 => return .span (← any) | _ => return .small (← any)⟩

instance : Any Unit := ⟨pure ()⟩
instance : Ord Unit := ⟨fun _ _ => .eq⟩

/-- Parts without bytes. A text in front of one is not the last part of its key. -/
structure Nothing where
  deriving Ord, StableKey
instance : Any Nothing := ⟨pure {}⟩
structure Proved : Type where
  proved : 1 + 1 = 2
  deriving Ord, StableKey
instance : Any Proved := ⟨pure ⟨rfl⟩⟩
structure Tagged where
  name : String
  tag : Nothing
  deriving Ord, StableKey
instance : Any Tagged := ⟨return { name := ← any, tag := {} }⟩
inductive Note where
  | of (text : String)
  | empty
  deriving Ord, StableKey
instance : Any Note := ⟨do if ← once 3 then return .empty else return .of (← any)⟩
inductive Note' where
  | of (text : String) (proved : Proved)
  | empty (tag : Nothing)
  deriving Ord, StableKey
instance : Any Note' := ⟨do if ← once 3 then return .empty {} else return .of (← any) ⟨rfl⟩⟩

/-- A type, the same with another constructor in the place of the last one, and the same with new names for all of them. -/
inductive Currency where
  | usd
  | eur
  | token (ledger : Principal)
  deriving Ord, StableKey
instance : Any Currency := ⟨do match ← below 3 with | 0 => return .usd | 1 => return .eur | _ => return .token (← any)⟩
inductive Currency' where
  | usd
  | eur
  | custom (issuer : Principal)
  deriving Ord, StableKey
instance : Any Currency' := ⟨do match ← below 3 with | 0 => return .usd | 1 => return .eur | _ => return .custom (← any)⟩
inductive Renamed where
  | dollar
  | euro
  | coin (ledger : Principal)
  deriving Ord
instance : StableKey Renamed := .via (fun | .dollar => Currency.usd | .euro => .eur | .coin ledger => .token ledger)
  (fun | .usd => some .dollar | .eur => some .euro | .token ledger => some (.coin ledger))
instance : Any Renamed := ⟨do match ← below 3 with | 0 => return .dollar | 1 => return .euro | _ => return .coin (← any)⟩

/-- Two fields that have three parts together, but not each as many as before. -/
structure Page where
  range : Nat × Nat
  page : Nat
  deriving Ord, StableKey
instance : Any Page := ⟨return { range := ← any, page := ← any }⟩
structure Page' where
  range : Nat
  page : Nat × Nat
  deriving Ord, StableKey
instance : Any Page' := ⟨return { range := ← any, page := ← any }⟩

/-- Fields that move into a structure, which has them in another order. -/
structure Day where
  owner : String
  year : Nat
  month : Nat
  day : Nat
  deriving Ord, StableKey
instance : Any Day := ⟨return { owner := ← any, year := ← any, month := ← any, day := ← any }⟩
structure Date where
  day : Nat
  month : Nat
  year : Nat
  deriving Ord, StableKey
instance : Any Date := ⟨return { day := ← any, month := ← any, year := ← any }⟩
structure Day' where
  owner : String
  date : Date
  deriving Ord, StableKey
instance : Any Day' := ⟨return { owner := ← any, date := ← any }⟩

/-- A field with a new name, whose own fields have changed places. Its condition has the same words. -/
structure Turn where
  last : Nat
  first : Nat
  ordered : first ≤ last
  deriving Ord, StableKey
instance : Any Turn := ⟨do let span : Span ← any; return { first := span.first, last := span.last, ordered := span.ordered }⟩
structure Row where
  span : Span
  n : Nat
  deriving Ord, StableKey
instance : Any Row := ⟨return { span := ← any, n := ← any }⟩
structure Row' where
  turn : Turn
  n : Nat
  deriving Ord, StableKey
instance : Any Row' := ⟨return { turn := ← any, n := ← any }⟩

/-- A constructor that no key can have any more. -/
inductive Role where
  | user (n : Nat)
  | admin
  deriving Ord, StableKey
instance : Any Role := ⟨do if ← once 2 then return .user (← any) else return .admin⟩
inductive Role' where
  | user (n : Nat)
  | admin (never : False)
  deriving Ord, StableKey
instance : Any Role' := ⟨return .user (← any)⟩

/-- Two arguments with one name. -/
inductive Shape where
  | point (n : Nat)
  | edge (n n : Nat)
  deriving Ord, StableKey
instance : Any Shape := ⟨do if ← once 2 then return .point (← any) else return .edge (← any) (← any)⟩

/-! ### What the bytes mean

This reads them as the format says and as the table in `IC/StableKey/Class.lean` describes them, without the functions of the instances. -/

/-- What a key says. -/
structure Meaning where
  /-- Its values, one after the other, and what some of them are in: an option, a `Down`, or a constructor. -/
  text : String := ""
  /-- What it has names for, and which parts these are: from which number on, and up to which. A field is there with its name alone, with those around it,
  and with the parts of its structure. -/
  names : Array (String × Nat × Nat) := #[]

structure Reading extends Meaning where
  rest : List UInt8
  /-- The bytes of each part that has been read, also of those that have none. An option and the like is a part, and what is in it are others. -/
  parts : Array (List UInt8) := #[]

abbrev Reader := StateT Reading Option

def take (n : Nat) : Reader (List UInt8) := do
  let r ← get
  guard (n ≤ r.rest.length)
  set { r with rest := r.rest.drop n }
  return r.rest.take n

/-- Reads the complement of the bytes. -/
def complemented (read : Reader α) : Reader α := do
  let complement := modify fun (r : Reading) => { r with rest := r.rest.map (~~~ ·) }
  complement *> read <* complement

/-- A number, and how many bytes it has in front of it: the sum of the bytes up to the first that is not 255. -/
partial def number (size : Nat := 0) : Reader (List UInt8) := do
  let [b] ← take 1 | failure
  return b :: (← if b = 255 then number (size + 255) else take (size + b.toNat))

def value (isLast : Bool) : String → Reader (List UInt8)
  | "nat" => number
  | "int" => do
    let [sign] ← take 1 | failure
    return sign :: (← if sign = 1 then number else complemented number)
  | "char" => do
    let first := (← get).rest.headD 0
    take (if first < 0x80 then 1 else if first < 0xe0 then 2 else if first < 0xf0 then 3 else 4)
  | "nat16" | "int16" => take 2
  | "nat32" | "int32" => take 4
  | "nat64" | "int64" => take 8
  | name => do
    unless name matches "text" | "blob" | "principal" do return ← take 1
    let rest := (← get).rest
    let bytes ← if isLast then take rest.length else take (rest.takeWhile (· != 0)).length <* take 1
    guard (name != "text" || bytes.toByteArray.validateUTF8)
    return bytes

/-- What each name in a format stands for, also in constructors that a key does not have: the numbers of the first part and of the one after the last.
In front of them is the way to there, if they are inside of another part: its number and the name of the constructor. `around` has the names of the
fields around it. -/
partial def places (way around : String) (f : StableKey.Format) : StateM (Nat × Array (String × String)) Unit := do
  let (start, _) ← get
  let call (name : String) (first : Nat) : StateM (Nat × Array (String × String)) Unit :=
    modify fun (next, names) => (next, names.push (name, s!"{way}{first} to {next}"))
  let part (inside : List (String × StableKey.Format)) : StateM (Nat × Array (String × String)) Unit := modify fun (_, names) =>
    (start + 1, inside.foldl (init := names) fun names (constructor, f) =>
      names ++ ((places s!"{way}{start}, {constructor}: " around f).run (0, #[])).2.2)
  match f with
  | .basic _ | .bytes _ | .fields [] => part []
  | .option f | .down f => part [("", f)]
  | .constructors cs => part cs
  | .where _ f => places way around f
  | .named type f =>
    places way around f
    for name in type.all do call s!"type {name}" start
  | .fields fs =>
    for (name, f) in fs do
      let (first, _) ← get
      places way (if name.isEmpty then around else s!"{around}{name}.") f
      unless name.isEmpty do
        call s!"field {name}" first
        call s!"path {around}{name}" first

/-- Does each name that both have stand for the same? One of them can have it for more. -/
def sameNames (old new : StableKey.Format) : Bool :=
  let named (f : StableKey.Format) := ((places "" "" f).run (0, #[])).2.2
  let (old, new) := (named old, named new)
  old.all fun (name, _) =>
    let having (names : Array (String × String)) := (names.filter (·.1 == name)).map (·.2)
    (having new).all (having old).contains || (having old).all (having new).contains

/-- Reads the next key. Only the last part of all may have no end of its own. `scope` says which options and the like the key is in, by their numbers,
and `around` has the names of the fields around it there. -/
partial def meaning (isLast : Bool) (scope around : String) (f : StableKey.Format) : Reader Unit := do
  let position : Reader Nat := return (← get).parts.size
  let start ← position
  let say (text : String) : Reader Unit := modify fun r => { r with text := r.text ++ text }
  let call (name : String) (first last : Nat) : Reader Unit := modify fun r => { r with names := r.names.push (scope ++ name, first, last) }
  let part (bytes : List UInt8) : Reader Unit := modify fun r => { r with parts := r.parts.push bytes }
  let plain (bytes : List UInt8) : Reader Unit := do part bytes; say (toString bytes)
  let inside (what : String) (isLast : Bool) (f : StableKey.Format) : Reader Unit := do
    part []
    say s!"{what}("
    meaning isLast s!"{scope}{start}/" "" f
    say ")"
  match f with
  | .basic name => plain (← value isLast name)
  | .bytes size => plain (← take size)
  | .fields [] => plain []
  | .option g => match ← take 1 with
    | [0] => plain [0]
    | [1] => inside "some" isLast g
    | _ => failure
  | .down g => complemented (inside "down" false g)
  | .constructors cs =>
    let [i] ← take 1 | failure
    let some (name, g) := cs[i.toNat]? | failure
    inside name isLast g
  | .fields fs =>
    let mut fields := #[]
    for (name, f) in fs, i in [1:fs.length + 1] do
      let first ← position
      meaning (isLast && i == fs.length) scope (if name.isEmpty then around else s!"{around}{name}.") f
      unless name.isEmpty do fields := fields.push (name, first, ← position)
    for (name, first, last) in fields do
      call s!"field {name}" first last
      call s!"path {around}{name}" first last
      call s!"field {name} in {start} to {← position}" first last
  | .named type f =>
    meaning isLast scope around f
    for name in type.all do call s!"type {name}" start (← position)
  | .where condition f =>
    meaning isLast scope around f
    -- One of the conditions that the random formats below have, about two fields. Those of types are checked by their instances.
    if let ["LE.le", a, b] := condition.key.splitOn " " then
      let r ← get
      let field (name : String) : Reader (List UInt8) := do
        -- If two have the same name, the last one.
        let some (_, first, _) := r.names.findRev? (·.1 == s!"{scope}field {name} in {start} to {r.parts.size}") | failure
        return r.parts[first]!
      guard (compare (← field a) (← field b)).isLE

/-- Are two keys the same? They have the same values in the same order, and a name that both have stands for the same parts. (Several fields can have
one name, and one of these can get another.) -/
def Meaning.same (old new : Meaning) : Bool :=
  old.text == new.text && old.names.all fun (name, _) =>
    let places (key : Meaning) := (key.names.filter (·.1 == name)).map (·.2)
    (places new).all (places old).contains || (places old).all (places new).contains

/-- What all of the bytes mean. -/
def meaning? (format : StableKey.Format) (bytes : List UInt8) : Option Meaning := do
  let (_, r) ← (meaning true "" "" format).run { rest := bytes }
  guard r.rest.isEmpty
  return r.toMeaning

/-- Do they mean the same in both formats? -/
def isSame (old new : StableKey.Format) (bytes : List UInt8) : Bool :=
  match meaning? old bytes, meaning? new bytes with
  | some a, some b => a.same b
  | _, _ => false

/-! ### Types -/

/-- A type of keys, to compare with another. -/
structure Subject where
  name : String
  {α : Type}
  [any : Any α]
  [ord : Ord α]
  [key : StableKey α]

attribute [instance] Subject.any Subject.ord Subject.key

def subject (name : String) (α : Type) [Any α] [Ord α] [StableKey α] : Subject := { name, α }

def subjects : List Subject := [
  subject "UInt8" UInt8, subject "UInt16" UInt16, subject "UInt64" UInt64, subject "Int8" Int8, subject "Int16" Int16, subject "Nat" Nat,
  subject "Int" Int, subject "Bool" Bool, subject "Char" Char, subject "String" String, subject "ByteArray" ByteArray,
  subject "Principal" Principal, subject "Unit" Unit, subject "two bytes" { bytes : ByteArray // bytes.size = 2 }, subject "Fin 1000" (Fin 1000),
  subject "32 bytes" { bytes : ByteArray // bytes.size = 32 }, subject "Digest" Digest,
  subject "Down Nat" (Down Nat), subject "Option Nat" (Option Nat), subject "Option Unit" (Option Unit), subject "Principal × Nat" (Principal × Nat),
  subject "ByteArray × Nat" (ByteArray × Nat), subject "Principal × Down Nat" (Principal × Down Nat), subject "Nat × Principal" (Nat × Principal),
  subject "Entry" Entry, subject "Entry × String" (Entry × String), subject "ByteArray × Nat × ByteArray" (ByteArray × Nat × ByteArray),
  subject "Deep" Deep, subject "Principal × Nat × String × Option Int" (Principal × Nat × String × Option Int),
  subject "Span" Span, subject "Nat × Nat" (Nat × Nat), subject "Principal × Span" (Principal × Span), subject "Principal × Nat × Nat" (Principal × Nat × Nat),
  subject "Option Span" (Option Span), subject "Option (Nat × Nat)" (Option (Nat × Nat)), subject "Option (Fin 1000)" (Option (Fin 1000)),
  subject "Choice" Choice, subject "Choice'" Choice',
  subject "Color" Color, subject "Color'" Color', subject "Item" Item, subject "Item'" Item', subject "Option Item" (Option Item), subject "Option Item'" (Option Item'),
  subject "Nothing" Nothing, subject "Proved" Proved, subject "String × Unit" (String × Unit), subject "Unit × String" (Unit × String),
  subject "Option String" (Option String), subject "Option Tagged" (Option Tagged), subject "Option String × Proved" (Option String × Proved),
  subject "Down String" (Down String), subject "Down Tagged" (Down Tagged), subject "Note" Note, subject "Note'" Note', subject "Tagged" Tagged,
  subject "String × Nat" (String × Nat), subject "String × Unit × Nat" (String × Unit × Nat), subject "Tagged × Nat" (Tagged × Nat),
  subject "Currency" Currency, subject "Currency'" Currency', subject "Renamed" Renamed, subject "Page" Page, subject "Page'" Page',
  subject "Nat × Nat × Nat" (Nat × Nat × Nat), subject "(Nat × Nat) × Nat" ((Nat × Nat) × Nat), subject "Day" Day, subject "Day'" Day',
  subject "Row" Row, subject "Row'" Row', subject "Span × Nat" (Span × Nat), subject "Nat × Span" (Nat × Span), subject "Shape" Shape,
  subject "Role" Role, subject "Role'" Role']

/-- The bytes of a random key of the first type, and whether it is the same key of the second: it is read, also in front of others, means the same,
has the same bytes when it is written again, and is where the keys of the second type look for it. -/
def Subject.keeps (old new : Subject) : Gen (List UInt8 × Bool) := do
  let a : old.α ← Any.any
  let other : new.α ← Any.any
  let (last, first) := (toBytes a, push a .empty)
  return (last.toList, match ofBytes? (α := new.α) last, read (α := new.α) (first ++ last) 0 with
    | some b, .ok b' next => next == first.size && toBytes b == last && push b' .empty == first
      && compare b other == compare last (toBytes other) && isSame (format old.α) (format new.α) last.toList
    | _, _ => false)

/-! ### Random formats -/

/-- The bytes of a random key, whether it satisfies the conditions or not. -/
partial def anyKey (isLast : Bool) : StableKey.Format → Gen (List UInt8)
  | .basic "nat8" => return [← any]
  | .basic name => do
    let bytes : List UInt8 ← times (← below 4) (pick #[0, 1, 2, if name == "text" then 97 else 255])
    return if isLast then bytes else bytes.flatMap (fun | 0 => [1, 1] | 1 => [1, 2] | b => [b]) ++ [0]
  | .bytes size => times size any
  | .option f => do if ← once 4 then return [0] else return 1 :: (← anyKey isLast f)
  | .down f => return (← anyKey false f).map (~~~ ·)
  | .fields fs => do
    let mut bytes := []
    for (_, f) in fs, i in [1:fs.length + 1] do bytes := bytes ++ (← anyKey (isLast && i == fs.length) f)
    return bytes
  | .constructors cs => do
    let i ← below cs.length
    return i.toUInt8 :: (← anyKey isLast (cs[i]!).2)
  | .where _ f | .named _ f => anyKey isLast f

/-- The formats of two versions. They have the same parts one after the other, except that one is missing now and then, and most of them keep their
names and types. But the structures that the parts are in are chosen for each. -/
partial def versions (depth : Nat) : Gen (StableKey.Format × StableKey.Format) := do
  -- Often there are only numbers, which conditions are about.
  let kinds ← pick #[3, if depth = 0 then 6 else 9]
  let (old, new) := (← times (← pick #[0, 1, 1, 2, 2, 3, 4]) (field kinds)).unzip
  return (← structures name true (← fewer old), ← structures name true (← fewer new))
where
  name : Gen String := pick #["", "a", "b", "c"]
  field (kinds : Nat) : Gen ((String × StableKey.Format) × (String × StableKey.Format)) := do
    let (old, new) ← part kinds
    let (oldName, newName) ← both name
    let (oldType, newType) ← both type
    return ((oldName, typed oldType old), (newName, typed newType new))
  /-- Two types can have the same name in different namespaces, and types with parameters. -/
  type : Gen (Option StableKey.Format.TypeName) := do
    let name := pick #[StableKey.Format.TypeName.of ["A"] [], .of ["A", "N.A"] [], .of ["A", "M.A"] [], .of ["B"] []]
    if ← once 2 then return none
    if ← once 4 then return some (.of ["B", "N.B"] [← name, ← pick #[.text "1", .text "2", ← name]])
    return some (← name)
  /-- Mostly the same one. -/
  both {α} (name : Gen α) : Gen (α × α) := do
    let old ← name
    return (old, ← if ← once 3 then name else pure old)
  typed (type : Option StableKey.Format.TypeName) (f : StableKey.Format) : StableKey.Format := match type with
    | some type => .named type f
    | none => f
  part (kinds : Nat) : Gen (StableKey.Format × StableKey.Format) := do match ← below kinds with
    | 0 | 1 | 2 => return (.basic "nat8", .basic "nat8")
    | 3 => return (.basic "text", .basic (← pick #["text", "text", "blob"]))
    | 4 => return (.basic "blob", .basic (← pick #["blob", "blob", "text"]))
    | 5 => return (.fields [], .fields [])
    | 6 => return (← versions (depth - 1)).map .option .option
    | 7 => return (← versions (depth - 1)).map .down .down
    | _ =>
      let (old, new) := (← times ((← below 3) + 1) (versions (depth - 1))).unzip
      return (.constructors ((← constructors 3).zip (← fewer old)), .constructors ((← constructors 3).zip (← fewer new)))
  fewer {α} (xs : List α) : Gen (List α) := do if xs.length < 2 then return xs else return xs.eraseIdx (← below (12 * xs.length))
  /-- Names of constructors, all different, and often in the same order. -/
  constructors (n : Nat) : Gen (List String) := do
    let mut left := ["a", "b", "c", "d"]
    let mut chosen := []
    for _ in [0:n] do
      let name := left.getD (if ← once 4 then 1 else 0) ""
      chosen := chosen ++ [name]
      left := left.erase name
    return chosen
  /-- Puts several fields into a structure of their own now and then, which gets a name, and with `conditions` also a condition. -/
  structures (name : Gen String) (conditions : Bool) (parts : List (String × StableKey.Format)) : Gen StableKey.Format := do
    if parts.length < 2 then return parts.head?.elim (.fields []) (·.2)
    let mut fields := []
    let mut left := parts
    while left != [] do
      let n ← if ← once 2 then pure 1 else pure ((← below (min left.length (parts.length - 1))) + 1)
      fields := fields ++ (← if n = 1 then pure (left.take 1) else pure [(← name, ← structures name conditions (left.take n))])
      left := left.drop n
    let numbers := (fields.filter fun (name, f) => name != "" && f matches .basic "nat8" | .named _ (.basic "nat8")).map (·.1)
    if !conditions || numbers.length < 2 || (← once 4) then return .fields fields
    let i ← below numbers.length
    return .where s!"LE.le {numbers[i]!} {numbers[(i + 1) % numbers.length]!}" (.fields fields)

deriving instance Repr for IC.Candid.Condition, StableKey.Format.TypeName, StableKey.Format

/-- What is directly in a format. -/
def content : StableKey.Format → List StableKey.Format
  | .option f | .down f | .where _ f | .named _ f => [f]
  | .fields fs | .constructors fs => fs.map (·.2)
  | .basic _ | .bytes _ => []

/-- The format with these in it instead. -/
def putInto (f : StableKey.Format) (gs : List StableKey.Format) : StableKey.Format := match f, gs with
  | .option _, [g] => .option g
  | .down _, [g] => .down g
  | .where condition _, [g] => .where condition g
  | .named type _, [g] => .named type g
  | .fields fs, gs => .fields ((fs.zip gs).map fun ((name, _), g) => (name, g))
  | .constructors cs, gs => .constructors ((cs.zip gs).map fun ((name, _), g) => (name, g))
  | f, _ => f

/-- The ways to all that is in a format, at any depth: which one of its `content`, then which one of the content of that, and so on. -/
partial def ways (f : StableKey.Format) : List (List Nat) := [] :: (content f).zipIdx.flatMap fun (g, i) => (ways g).map (i :: ·)

partial def follow (f : StableKey.Format) : List Nat → StableKey.Format
  | [] => f
  | i :: way => follow (content f)[i]! way

partial def replace (f : StableKey.Format) (g : StableKey.Format) : List Nat → StableKey.Format
  | [] => g
  | i :: way => let gs := content f; putInto f (gs.set i (replace gs[i]! g way))

/-- Without the structures that have no names: their parts are like those around them. -/
partial def flat (f : StableKey.Format) : StableKey.Format := match putInto f ((content f).map flat) with
  | .fields fs => match fs.flatMap fun | ("", .fields (g :: gs)) => g :: gs | field => [field] with
    | [("", g)] => g
    | fs => .fields fs
  | f => f

/-- Two things in a key change places now and then, wherever they are, and the structures that the parts are in are others in each version. Such a change
can be made if each thing that has a name is where it was, and only then: a name of its own, of its type, or of something in it. All of these are
different here, so things without names are the same if they have the same bytes. -/
def exchanges : Gen (Except String Unit) := do
  let old : StableKey.Format := .fields (← times ((← below 3) + 2) (part 2))
  let all := (ways old).toArray
  let (a, b) := (← pick all, ← pick all)
  let new := if a.isPrefixOf b || b.isPrefixOf a then old else replace (replace old (follow old b) a) (follow old a) b
  let isSame := flat old == flat new
  let regrouped (f : StableKey.Format) := match f with | .fields fs => versions.structures name false fs | f => pure f
  let (before, after) := (← regrouped old, ← regrouped new)
  match before.accepts after with
  | .ok () => return if isSame then .ok () else .error s!"{repr before} → {repr after}: accepted"
  | .error why => return if isSame then .error s!"{repr before} → {repr after}: {why}" else .ok ()
where
  name : Gen String := do if ← once 2 then return "" else return s!"x{← below 1000000000}"
  /-- Two types can be the same but for a namespace, also that of a parameter. -/
  type : Gen (Option StableKey.Format.TypeName) := do
    let name ← name
    if name.isEmpty then return none
    let own := StableKey.Format.TypeName.of ["Id", s!"{name}.Id"] []
    pick #[some (.of [name] []), some own, some (.of ["Ref"] [own]), some (.of ["Ref"] [.text "1", .text name])]
  part (depth : Nat) : Gen (String × StableKey.Format) := do
    let f ← match depth, ← below 7 with
      | 0, _ | _, 0 | _, 1 | _, 2 => pure (.basic "nat8")
      | depth + 1, 3 => return (← name, .option (← part depth).2)
      | depth + 1, 4 => return (← name, .down (← part depth).2)
      | depth + 1, 5 => pure (.constructors [("a", .fields []), ("b", .fields [← part depth]), ("c", .fields [← part depth, ← part depth])])
      | depth + 1, _ => pure (.fields [← part depth, ← part depth])
    return (← name, versions.typed (← type) f)

/-! ### All of them -/

/-- For each two types, whether keys of the first can stay when the second takes its place. Where the formats say so,
each key must be the same one. Then the same for random formats, which no type has. The result has the pairs that are
accepted, and those that are refused although all keys that came up could have stayed. -/
def changes (seed rounds : Nat) : IO (List String × List String) := do
  let mut g := mkStdGen seed
  let mut accepted := []
  let mut needless := []
  for old in subjects do
    for new in subjects do
      let change := s!"{old.name} → {new.name}"
      let isOk := ((format old.α).accepts (format new.α)).isOk
      if old.name == new.name && !isOk then throw (IO.userError s!"{old.name} cannot stay as it is")
      let mut kept := sameNames (format old.α) (format new.α)
      if isOk && !kept then throw (IO.userError s!"{change}: a name stands for something else")
      for _ in [0:rounds] do
        let ((key, isKept), g') := (old.keeps new).run g
        g := g'
        if isOk && !isKept then throw (IO.userError s!"{change}: {key}")
        kept := kept && isKept
      if isOk then accepted := change :: accepted else if kept then needless := change :: needless
  for _ in [0:100 * rounds] do
    let ((old, new), g') := (versions 2).run g
    g := g'
    let change := s!"{old} → {new}"
    let isOk := (old.accepts new).isOk
    unless (old.accepts old).isOk do throw (IO.userError s!"{old} cannot stay as it is")
    let mut kept := sameNames old new
    if isOk && !kept then throw (IO.userError s!"{repr old} → {repr new}: a name stands for something else")
    for _ in [0:20] do
      let (key, g') := (anyKey true old).run g
      g := g'
      if (meaning? old key).isSome && !isSame old new key then
        if isOk then throw (IO.userError s!"{change}, with the conditions {(old.conditions ++ new.conditions).map (·.key)}: {key}")
        kept := false
    if isOk then accepted := change :: accepted else if kept then needless := change :: needless
  return (accepted.reverse, needless.reverse)

/-! ## Names -/

/-- What is said if the keys of a structure have the type `β` instead of `α`, without the way out that is the same for all names. -/
def change (α β : Type) [StableKey α] [StableKey β] : IO Unit :=
  IO.println (match (StableKey.format α).accepts (StableKey.format β) with
    | .ok () => "accepted"
    | .error why => why.replace " (if only names have changed, upgrade to a version without this name first)" "")

-- Names can change. And the bytes of a principal or a text can be those of a byte array, but not the other way round.
/-- info: accepted -/
#guard_msgs in
#eval change Item Item'
/-- info: accepted -/
#guard_msgs in
#eval change (Entry × String) (ByteArray × Nat × ByteArray)
/-- info: `2` was blob and is text now -/
#guard_msgs in
#eval change (Principal × ByteArray) (Principal × String)
-- No other type of the library can take the place of another one, also if the keys of both have as many bytes. (The random test above cannot tell: each byte is
-- a number of `UInt8` as well as one of `Int8`, and a short text is a principal as a rule.)
/-- info: ["text → blob", "principal → blob"] -/
#guard_msgs in
#eval
  let formats := [format UInt8, format UInt16, format UInt32, format UInt64, format Int8, format Int16, format Int32, format Int64, format Nat, format Int,
    format Bool, format Char, format String, format ByteArray, format Principal, format Digest, format Unit, format { bytes : ByteArray // bytes.size = 1 },
    format (Option Nat), format (Down Nat), format (Nat × Nat)].zipIdx
  formats.flatMap fun (a, i) => (formats.filter fun (b, j) => i != j && (a.accepts b).isOk).map fun (b, _) => s!"{a} → {b}"
/-- info: accepted -/
#guard_msgs in
#eval change { bytes : ByteArray // bytes.size = 32 } Digest
/-- info: the key was 2 bytes and is 3 bytes now -/
#guard_msgs in
#eval change { bytes : ByteArray // bytes.size = 2 } { bytes : ByteArray // bytes.size = 3 }
inductive Numbered where
  | user (id : Nat)
  deriving StableKey
/-- info: `user.owner` was nat and is principal now -/
#guard_msgs in
#eval change Numbered Item
structure Period where
  start : Nat
  stop : Nat
  deriving StableKey
-- The parentheses of a tuple do not matter.
/-- info: accepted -/
#guard_msgs in
#eval change ((Nat × Nat) × Nat × Nat) (Nat × Nat × Nat × Nat)
/-- info: accepted -/
#guard_msgs in
#eval change (Nat × Period × Period × Nat) ((Nat × Period) × Period × Nat)

structure Trip where
  there : Period
  back : Period
  deriving StableKey
inductive Event where
  | never
  | during (period : Period)
  | between (first last : Nat)
  deriving StableKey
/-- It has the bytes of its field. -/
structure Id where
  id : Nat
  deriving StableKey
structure Edge where
  source : Id
  target : Id
  deriving StableKey

-- The bytes do not say which field or constructor they are of. So with two parts in the other order each old key could be read, but as
-- another one.
namespace Turned
inductive Color where
  | red | blue | green
  deriving StableKey
structure Period where
  stop : Nat
  start : Nat
  deriving StableKey
structure Trip where
  back : Keys.Period
  there : Keys.Period
  deriving StableKey
inductive Event where
  | never
  | between (first last : Nat)
  | during (period : Keys.Period)
  deriving StableKey
inductive Event' where
  | never
  | during (period : Keys.Period)
  | between (last first : Nat)
  deriving StableKey
structure Edge where
  target : Nat
  source : Nat
  deriving StableKey
end Turned
/-- info: the key: the constructor `green` was number 2 and is number 3 now -/
#guard_msgs in
#eval change Color Turned.Color
/-- info: the key: the field `there` was parts 1 to 2 and is parts 3 to 4 now -/
#guard_msgs in
#eval change Trip Turned.Trip
/-- info: the key: the constructor `during` was number 2 and is number 3 now -/
#guard_msgs in
#eval change Event Turned.Event
/-- info: `between`: the field `between.first` was part 1 and is part 2 now -/
#guard_msgs in
#eval change Event Turned.Event'
/-- info: the key: the field `source` was part 1 and is part 2 now -/
#guard_msgs in
#eval change Edge Turned.Edge
/-- info: `2`: the field `1.start` was part 1 and is part 2 now -/
#guard_msgs in
#eval change (Nat × Option (Down (Period × Nat))) (Nat × Option (Down (Turned.Period × Nat)))
/-- info: the key: the field `range` was parts 1 to 2 and is part 1 now -/
#guard_msgs in
#eval change Page Page'
-- The fields of a structure have names also if a macro declares it.
macro "declare_spans" one:ident two:ident : command => `(
  structure $one where (first last : Nat) (ordered : first ≤ last) deriving StableKey
  structure $two where (last first : Nat) (ordered : first ≤ last) deriving StableKey)
declare_spans Declared Declared'
/-- info: accepted -/
#guard_msgs in
#eval change Declared Declared
/-- info: the key: the field `first` was part 1 and is part 2 now -/
#guard_msgs in
#eval change Declared Declared'
macro "declare_color" name:ident : command => `(inductive $name where | red | mixed (n : Nat) deriving StableKey)
declare_color DeclaredColor
#guard toString (StableKey.format DeclaredColor) == "red | mixed (nat)"
-- A field is also known by its own name, whatever structures it is in.
/-- info: the key: the field `year` was part 2 and is part 4 now, as `date.year` -/
#guard_msgs in
#eval change Day Day'
/-- info: the key: the field `span.first` was part 1 and is part 2 now, as `turn.first` -/
#guard_msgs in
#eval change Row Row'
/-- info: the key: the type `Tests.Keys.Period` was parts 1 to 2 and is parts 2 to 3 now -/
#guard_msgs in
#eval change (Period × Nat) (Nat × Period)

-- Two parts with the same bytes that change places are noticed if there is a name in one of them, or for the type of one.
structure UserId where
  id : Nat
  deriving StableKey
structure PostId where
  id : Nat
  deriving StableKey
/-- info: the key: the type `Tests.Keys.UserId` was part 1 and is part 2 now -/
#guard_msgs in
#eval change (UserId × PostId) (PostId × UserId)
/-- info: the key: the type `Tests.Keys.UserId` was in part 1 and is in part 2 now -/
#guard_msgs in
#eval change (Option (Down UserId) × Option (Down PostId)) (Option (Down PostId) × Option (Down UserId))
/-- info: accepted -/
#guard_msgs in
#eval change (Nat × Nat) (UserId × PostId)
/-- info: accepted -/
#guard_msgs in
#eval change (UserId × PostId) (Nat × Nat)
/-- info: accepted -/
#guard_msgs in
#eval change (UserId × UserId) (PostId × UserId)
/-- info: accepted -/
#guard_msgs in
#eval change (PostId × UserId) (UserId × UserId)
-- The parameters of a type belong to its name: here a value, and there another type.
inductive Kind where
  | user | post
structure Number (kind : Kind) where
  n : Nat
  deriving StableKey
/-- info: the key: the type `Tests.Keys.Number(user)` was part 1 and is part 2 now -/
#guard_msgs in
#eval change (Number .user × Number .post) (Number .post × Number .user)
structure Of (α : Type) where
  n : Nat
  deriving StableKey
/-- info: the key: the type `Tests.Keys.Of(Tests.Keys.UserId)` was part 1 and is part 2 now -/
#guard_msgs in
#eval change (Of UserId × Of (Option PostId)) (Of (Option PostId) × Of UserId)
/-- info: the key: the type `Tests.Keys.Of(Tests.Keys.UserId)` was part 1 and is part 2 now -/
#guard_msgs in
#eval change (Of UserId × Of (Option UserId)) (Of (Option UserId) × Of UserId)
/-- info: ["Nat", "Option UserId", "Down UserId", "(UserId, Option Number(post))", "Of(Of((UserId, UserId)))", "Color", "Span"] -/
#guard_msgs in
#eval [format Nat, format (Option UserId), format (Down UserId), format (UserId × Option (Number .post)), format (Of (Of (UserId × UserId))),
  format Color, format Span].map (·.typeName.short)

-- A type of the library has its name in Lean, which no type of a program can have. What it demands belongs to that.
/--
info: ["Nat", "Int", "Bool", "Char", "String", "ByteArray", "IC.Principal", "UInt8", "UInt64", "Int16", "()", "32 bytes",
  "(Nat where less than 5)", "Option (Nat where less than 6)"]
-/
#guard_msgs in
#eval [format Nat, format Int, format Bool, format Char, format String, format ByteArray, format Principal, format UInt8, format UInt64, format Int16,
  format Unit, format Digest, format (Fin 5), format (Option (Fin 6))].map (·.typeName.full)
/-- info: { short := "Principal", full := "IC.Principal", parts := ["Principal", "IC.Principal"] } -/
#guard_msgs in
#eval (format Principal).typeName
/-- As Candid calls the numbers. -/
structure _root_.nat where
  n : Nat
  deriving StableKey
/-- info: the key: the type `Tests.Keys.Of(nat)` was part 1 and is part 2 now -/
#guard_msgs in
#eval change (Of nat × Of Nat) (Of Nat × Of nat)
/-- info: the key: the type `Tests.Keys.Of((Nat where less than 5))` was part 1 and is part 2 now -/
#guard_msgs in
#eval change (Of (Fin 5) × Of (Fin 6)) (Of (Fin 6) × Of (Fin 5))
/-- info: accepted -/
#guard_msgs in
#eval change (Of (Fin 5) × Nat) (Of (Fin 6) × Nat)

-- Two types can have the same name in different namespaces, and one type can come into another namespace.
structure User.Id where
  id : Nat
  deriving StableKey
structure Post.Id where
  id : Nat
  deriving StableKey
structure Shop.User.Id where
  id : Nat
  deriving StableKey
structure Shop.Post.Id where
  id : Nat
  deriving StableKey
structure Shop.Of (α : Type) where
  n : Nat
  deriving StableKey
structure Link (α β : Type) where
  n : Nat
  deriving StableKey
private structure Hidden.Id where
  id : Nat
  deriving StableKey
/--
info: { short := "Id",
  full := "Tests.Keys.Shop.User.Id",
  parts := ["Id", "User.Id", "Shop.User.Id", "Keys.Shop.User.Id", "Tests.Keys.Shop.User.Id"] }
-/
#guard_msgs in
#eval (format Shop.User.Id).typeName
/-- info: "Tests.Keys.Hidden.Id" -/
#guard_msgs in
#eval (format Hidden.Id).typeName.full
/-- info: "Tests.Keys.Link(Option Tests.Keys.User.Id, (Nat, Tests.Keys.Number(user)))" -/
#guard_msgs in
#eval (format (Link (Option User.Id) (Nat × Number .user))).typeName.full
/-- info: the key: the type `Tests.Keys.User.Id` was part 1 and is part 2 now -/
#guard_msgs in
#eval change (User.Id × Post.Id) (Post.Id × User.Id)
/-- info: the key: the type `Tests.Keys.User.Id` was in part 1 and is in part 2 now -/
#guard_msgs in
#eval change (Option (Down User.Id) × Option (Down Post.Id)) (Option (Down Post.Id) × Option (Down User.Id))
/-- info: the key: the type `Tests.Keys.Of(Tests.Keys.User.Id)` was part 1 and is part 2 now -/
#guard_msgs in
#eval change (Of User.Id × Of Post.Id) (Of Post.Id × Of User.Id)
/-- info: accepted -/
#guard_msgs in
#eval change (User.Id × Post.Id) (Shop.User.Id × Shop.Post.Id)
/-- info: accepted -/
#guard_msgs in
#eval change (Shop.Of Shop.User.Id × Shop.Of Shop.Post.Id) (Of User.Id × Of Post.Id)
-- Both at once.
/-- info: the key: the type `Tests.Keys.User.Id` was part 1 and is part 2 now, as `Tests.Keys.Shop.User.Id` -/
#guard_msgs in
#eval change (User.Id × Post.Id) (Shop.Post.Id × Shop.User.Id)
/-- info: the key: the type `Tests.Keys.Of(Tests.Keys.User.Id)` was part 1 and is part 2 now, as `Tests.Keys.Shop.Of(Tests.Keys.Shop.User.Id)` -/
#guard_msgs in
#eval change (Of User.Id × Of Post.Id) (Shop.Of Shop.Post.Id × Shop.Of Shop.User.Id)
/-- info: the key: the type `Tests.Keys.Of(Option Tests.Keys.User.Id)` was part 1 and is part 2 now, as `Tests.Keys.Shop.Of(Option Tests.Keys.Shop.User.Id)` -/
#guard_msgs in
#eval change (Of (Option User.Id) × Of (Nat × Post.Id)) (Shop.Of (Nat × Shop.Post.Id) × Shop.Of (Option Shop.User.Id))
/-- info: the key: the type `Tests.Keys.Of(Option Tests.Keys.User.Id)` was part 1 and is part 2 now, as `Tests.Keys.Shop.Of(Option Tests.Keys.Shop.User.Id)` -/
#guard_msgs in
#eval change (Of (Option User.Id) × Of (Option Post.Id)) (Shop.Of (Option Shop.Post.Id) × Shop.Of (Option Shop.User.Id))
-- The parameters count if the type itself gets another name, and their order does.
/-- info: the key: the type `Tests.Keys.Of(Tests.Keys.UserId)` was part 1 and is part 2 now, as `Tests.Keys.Link(Tests.Keys.UserId, Nat)` -/
#guard_msgs in
#eval change (Of UserId × Of PostId) (Link PostId Nat × Link UserId Nat)
/-- info: the key: the type `Tests.Keys.Link(Tests.Keys.User.Id, Tests.Keys.Post.Id)` was part 1 and is part 2 now -/
#guard_msgs in
#eval change (Link User.Id Post.Id × Link Post.Id User.Id) (Link Post.Id User.Id × Link User.Id Post.Id)
structure Shop.Link (α β : Type) where
  n : Nat
  deriving StableKey
/-- info: the key: the type `Tests.Keys.Link(Tests.Keys.UserId, Tests.Keys.PostId)` was part 1 and is part 2 now, as `Tests.Keys.Shop.Link(Tests.Keys.UserId, Tests.Keys.PostId)` -/
#guard_msgs in
#eval change (Link UserId PostId × Link PostId UserId) (Shop.Link PostId UserId × Shop.Link UserId PostId)
-- One of two types with the same last name can go, and one can come.
/-- info: accepted -/
#guard_msgs in
#eval change (User.Id × Post.Id) (User.Id × Nat)
/-- info: accepted -/
#guard_msgs in
#eval change (Nat × Post.Id) (User.Id × Post.Id)
/-- info: accepted -/
#guard_msgs in
#eval change (User.Id × Nat) (Post.Id × Nat)
-- What is inside of an `Option` and the like can change places with what is not, or with what is deeper inside.
/-- info: the key: the type `Tests.Keys.PostId` was part 2 and is in part 1 now -/
#guard_msgs in
#eval change (Down UserId × PostId) (Down PostId × UserId)
/-- info: the key: the type `Tests.Keys.UserId` was part 1 and is in part 2 now -/
#guard_msgs in
#eval change (UserId × Option PostId) (PostId × Option UserId)
/-- info: the key: the type `Tests.Keys.UserId` was part 1 and is in part 2 now -/
#guard_msgs in
#eval change (UserId × Option Nat) (Nat × Option UserId)
/-- info: the key: the type `Tests.Keys.UserId` was in part 1 and is in part 2 now -/
#guard_msgs in
#eval change (Option (Down UserId) × Option PostId) (Option (Down PostId) × Option UserId)
/-- info: the key: the type `Tests.Keys.PostId` was part 2 and is in part 1 now -/
#guard_msgs in
#eval change (Option (Down UserId × PostId)) (Option (Down PostId × UserId))
-- So can the arguments of two constructors.
inductive Owner where
  | nobody | user (of : UserId) | post (of : PostId)
  deriving StableKey
namespace Turned
inductive Owner where
  | nobody | user (of : PostId) | post (of : UserId)
  deriving StableKey
end Turned
/-- info: the key: the type `Tests.Keys.UserId` was in `user` and is in `post` now -/
#guard_msgs in
#eval change Owner Turned.Owner
-- If a constructor has another name or number, that is said, and not where its arguments are now.
namespace Named
inductive Owner where
  | nobody | member (of : UserId) | post (of : PostId)
  deriving StableKey
end Named
namespace Moved
inductive Owner where
  | nobody | post (of : PostId) | user (of : UserId)
  deriving StableKey
end Moved
/-- info: the key: the constructor `user` is gone, which there may be keys of. `member` has its number now, and would get them. If `member` is only a new name for `user`, `StableKey.via` to a type with the old names keeps the keys -/
#guard_msgs in
#eval change Owner Named.Owner
/-- info: the key: the constructor `user` was number 2 and is number 3 now -/
#guard_msgs in
#eval change Owner Moved.Owner
/-- info: `1`: the constructor `user` was number 2 and is number 3 now -/
#guard_msgs in
#eval change (Option Owner × Nat) (Option Moved.Owner × Nat)
/-- info: the key: the type `Tests.Keys.Owner` was in part 1 and is in part 2 now -/
#guard_msgs in
#eval change (Option Owner × Option Currency) (Option Currency × Option Owner)
-- A name can come to more places, and can go from some.
namespace Later
inductive Owner where
  | nobody | user (of : UserId) | post (of : PostId) | friend (of : UserId)
  deriving StableKey
end Later
/-- info: accepted -/
#guard_msgs in
#eval change Owner Later.Owner
-- But if it does both at once, nobody can tell whether something has got another name or has become something else. Two upgrades can do it.
namespace Between
inductive Owner where
  | nobody | user (number : UserId) | post (number : PostId)
  deriving StableKey
end Between
namespace NamedLater
inductive Owner where
  | nobody | user (number : UserId) | post (number : PostId) | file (of : Nat)
  deriving StableKey
end NamedLater
/--
info: some
  "the key: the field `user.of` was in `user` and is in `file` now, as `file.of` (if only names have changed, upgrade to a version without this name first)"
-/
#guard_msgs in
#eval match (format Owner).accepts (format NamedLater.Owner) with | .ok () => none | .error why => some why
/-- info: accepted -/
#guard_msgs in
#eval change Owner Between.Owner
/-- info: accepted -/
#guard_msgs in
#eval change Between.Owner NamedLater.Owner
-- Names of fields in an argument of a constructor, whose type has another name now.
inductive Payer where
  | account (payer : Nat) | nobody
  deriving StableKey
inductive Payee where
  | account (payee : Nat) | nobody
  deriving StableKey
namespace Turned
inductive First where
  | account (payee : Nat) | nobody
  deriving StableKey
inductive Second where
  | account (payer : Nat) | nobody
  deriving StableKey
end Turned
/-- info: the key: the field `1.account.payer` was in part 1 and is in part 2 now, as `2.account.payer` -/
#guard_msgs in
#eval change (Payer × Payee) (Turned.First × Turned.Second)

-- If several fields have the same name, it counts which structure they are in, whatever the field with this structure is called now.
structure Before where
  n : Nat
  first : Nat
  deriving StableKey
structure After where
  first : Nat
  n : Nat
  deriving StableKey
structure Outer where
  first : Nat
  x : Before
  deriving StableKey
structure Outer' where
  y : After
  first : Nat
  deriving StableKey
structure Holder where
  a : Outer
  m : Nat
  deriving StableKey
structure Holder' where
  b : Outer'
  m : Nat
  deriving StableKey
/-- info: the key: the field `a.first` was part 1 and is part 3 now, as `b.first` -/
#guard_msgs in
#eval change Holder Holder'
/-- info: the key: the field `1.2.first` was part 2 and is part 4 now, as `2.1.first` -/
#guard_msgs in
#eval change ((Nat × Outer) × Nat) (Nat × Outer' × Nat)

-- A field can also go from inside of a constructor to outside, while another one goes the other way.
inductive Target where
  | all | one (user : UserId)
  deriving StableKey
structure Vote where
  target : Target
  voter : Nat
  deriving StableKey
namespace Turned
inductive Target where
  | all | one (voter : Nat)
  deriving StableKey
structure Vote where
  target : Target
  user : UserId
  deriving StableKey
end Turned
/-- info: the key: the field `voter` was part 2 and is in part 1 now, as `target.one.voter` -/
#guard_msgs in
#eval change Vote Turned.Vote
/-- info: the key: the type `Tests.Keys.PostId` was part 2 and is in part 1 now -/
#guard_msgs in
#eval change (Option UserId × PostId) (Option PostId × UserId)

-- But a structure in an `Option` is another one than those outside, also if it has as many parts. Here `first` stays where it is in both.
namespace Grouped
structure Two where
  first : Nat
  second : Nat
  deriving StableKey
structure Inner where
  two : Two
  third : Nat
  deriving StableKey
structure Outer where
  first : Nat
  second : Nat
  inner : Option Inner
  deriving StableKey
end Grouped
namespace Regrouped
structure Start where
  first : Nat
  second : Nat
  deriving StableKey
structure Inner where
  first : Nat
  second : Nat
  third : Nat
  deriving StableKey
structure Outer where
  start : Start
  inner : Option Inner
  deriving StableKey
end Regrouped
/-- info: accepted -/
#guard_msgs in
#eval change Grouped.Outer Regrouped.Outer
-- Here both versions have an `a` and a `b` in each part, or for each constructor. Only the fields around them tell that they have changed places.
structure OnlyA where
  a : Nat
  deriving StableKey
structure OnlyB where
  b : Nat
  deriving StableKey
structure AInB where
  b : OnlyA
  deriving StableKey
structure BInA where
  a : OnlyB
  deriving StableKey
inductive InOther where
  | one (b : OnlyA) | two (a : OnlyB)
  deriving StableKey
namespace Turned
structure OnlyA where
  b : Nat
  deriving StableKey
structure OnlyB where
  a : Nat
  deriving StableKey
structure InB where
  a : OnlyA
  deriving StableKey
structure InA where
  b : OnlyB
  deriving StableKey
inductive InOther where
  | one (a : OnlyA) | two (b : OnlyB)
  deriving StableKey
end Turned
/-- info: the key: the field `1.b` was part 1 and is part 2 now, as `2.b` -/
#guard_msgs in
#eval change (AInB × BInA) (Turned.InB × Turned.InA)
/-- info: the key: the field `1.b` was in part 1 and is in part 2 now, as `2.b` -/
#guard_msgs in
#eval change (Option AInB × Option BInA) (Option Turned.InB × Option Turned.InA)
/-- info: the key: the field `1.2.b` was in part 1 and is in part 2 now, as `2.2.b` -/
#guard_msgs in
#eval change (Option (Nat × Down AInB) × Option (Nat × Down BInA)) (Option (Nat × Down Turned.InB) × Option (Nat × Down Turned.InA))
/-- info: the key: the field `one.b` was in `one` and is in `two` now, as `two.b` -/
#guard_msgs in
#eval change InOther Turned.InOther

-- Names of constructors can have dots.
namespace Dots
inductive Shade where
  | light.red | dark.red
  deriving StableKey, DecidableEq
inductive Op where
  | i32.add (n : Nat) | i64.add (n : Nat)
  deriving StableKey
end Dots
namespace Turned
inductive Shade where
  | dark.red | light.red
  deriving StableKey
inductive Op where
  | i64.add (n : Nat) | i32.add (n : Nat)
  deriving StableKey
end Turned
/-- info: the key: the constructor `light.red` was number 1 and is number 2 now -/
#guard_msgs in
#eval change Dots.Shade Turned.Shade
/-- info: the key: the constructor `i32.add` was number 1 and is number 2 now -/
#guard_msgs in
#eval change Dots.Op Turned.Op
-- What is in stable memory is what the program calls them. The full name of a private one has the module and the type in it, which can both get another name.
-- And Lean puts `«»` around names with certain letters, which can be others in a later version of it. Here they are only around what no name can have.
inductive Coin where
  | euro
  | «гривня»
  | «dark red»
  | «»
  | private other (name : String)
  deriving StableKey
/-- info: "euro | гривня | «dark red» | «» | other (name : text)" -/
#guard_msgs in
#eval toString (format Coin)
namespace Turned
private inductive Money where
  | euro
  | «гривня»
  | «dark red»
  | «»
  | other (name : String)
  deriving StableKey
/-- info: accepted -/
#guard_msgs in
#eval change Coin Money
end Turned
structure «Валюта» (α : Type) where
  n : Nat
  deriving StableKey
/-- info: ("Валюта(Nat)", "Tests.Keys.Валюта(Nat)") -/
#guard_msgs in
#eval ((format («Валюта» Nat)).typeName.short, (format («Валюта» Nat)).typeName.full)
-- Dots are also in a condition and in the name of a type.
structure Painted (shade : Dots.Shade) where
  n : Nat
  dark : shade = Dots.Shade.dark.red → n > 5
  deriving StableKey
/-- info: the key has to satisfy a condition now that those which are there were not checked for: shade = Dots.Shade.dark.red → n > 5, where shade = dark.red (exactly: "∀ #1 : (Eq Shade $1 Shade.dark.red), (GT.gt Nat n (5 : Nat)), where $1 = dark.red"; they were checked for: "∀ #1 : (Eq Shade $1 Shade.dark.red), (GT.gt Nat n (5 : Nat)), where $1 = light.red") -/
#guard_msgs in
#eval change (Painted Dots.Shade.light.red) (Painted Dots.Shade.dark.red)
/-- info: the key: the type `Tests.Keys.Painted(light.red)` was part 1 and is part 2 now -/
#guard_msgs in
#eval change (Painted Dots.Shade.light.red × Nat) (Nat × Painted Dots.Shade.light.red)

-- A key has the number of its constructor, but not the name. So no other one may get this number, and one with a new name needs `StableKey.via`.
/-- info: the key: the constructor `token` is gone, which there may be keys of. `custom` has its number now, and would get them. If `custom` is only a new name for `token`, `StableKey.via` to a type with the old names keeps the keys -/
#guard_msgs in
#eval change Currency Currency'
/-- info: accepted -/
#guard_msgs in
#eval change Currency Renamed
/-- info: `2`: the constructor `black` is gone, which there may be keys of -/
#guard_msgs in
#eval change (Nat × Color') (Nat × Color)

-- A part without bytes is a part as well: a text in front of it is not the last one.
/-- info: the key was text and is (text, nothing) now -/
#guard_msgs in
#eval change String (String × Unit)
/-- info: `of` was (text : text) and is (text : text, proved : nothing) now -/
#guard_msgs in
#eval change Note Note'
/-- info: accepted -/
#guard_msgs in
#eval change Tagged (String × Unit)

/-- Arguments without names. -/
inductive Pair where
  | none
  | of : Nat → Nat → Pair
  deriving StableKey
/-- info: accepted -/
#guard_msgs in
#eval change Pair Pair
/-- info: accepted -/
#guard_msgs in
#eval change Shape Shape

-- What is no key, but bytes of one of another type.
#guard (ofBytes? (α := Color) (toBytes Color'.black)).isNone
#guard (ofBytes? (α := Item) (toBytes (Item'.more 5))).isNone
#guard (ofBytes? (α := Span) (toBytes (5, 3))).isNone
#guard (ofBytes? (α := Option Span) (toBytes (some (5, 3)))).isNone

-- The path of a field does not have the numbers of tuples. So `item.id` is as good after this change as it was, and does not look like the `id` that is gone.
structure Product where
  id : Nat
  size : Nat
  deriving StableKey
structure Offer where
  shop : Nat
  id : Nat
  size : Nat
  deriving StableKey
structure Sale where
  id : Nat
  item : Offer
  deriving StableKey
structure Sale' where
  number : Nat
  item : Nat × Product
  deriving StableKey
/-- info: accepted -/
#guard_msgs in
#eval change Sale Sale'

-- A type can have the name of a field.
namespace Lower
structure first where
  number : Nat
  deriving StableKey
end Lower
/-- info: the key: the type `Tests.Keys.Lower.first` was in part 1 and is in part 2 now -/
#guard_msgs in
#eval change (Option Lower.first × Option Span) (Option Span × Option Lower.first)

/-! ## Conditions -/

structure Strict where
  first : Nat
  last : Nat
  ordered : first < last
  deriving StableKey
/-- info: the key has to satisfy a condition now that those which are there were not checked for: first ≤ last -/
#guard_msgs in
#eval change (Nat × Nat) Span
/-- info: the key has to satisfy a condition now that those which are there were not checked for: first < last (exactly: "LT.lt Nat first last"; they were checked for: "LE.le Nat first last") -/
#guard_msgs in
#eval change Span Strict
/-- info: accepted -/
#guard_msgs in
#eval change Strict (Nat × Nat)

/-- Two conditions, and the second one of them alone. -/
structure Near where
  first : Nat
  last : Nat
  ordered : first ≤ last
  near : last < first + 10
  deriving StableKey
structure Close where
  first : Nat
  last : Nat
  near : last < first + 10
  deriving StableKey
/-- info: accepted -/
#guard_msgs in
#eval change Near Close
/-- info: the key has to satisfy a condition now that those which are there were not checked for: last < first + 10 (exactly: "LT.lt Nat last (HAdd.hAdd Nat Nat Nat first (10 : Nat))"; they were checked for: "LE.le Nat first last") -/
#guard_msgs in
#eval change Span Near
/-- info: the key has to satisfy a condition now that those which are there were not checked for: first ≤ last (exactly: "LE.le Nat first last"; they were checked for: "LT.lt Nat last (HAdd.hAdd Nat Nat Nat first (10 : Nat))") -/
#guard_msgs in
#eval change Close Near

/-- One on the arguments of a constructor. -/
inductive Ordered where
  | never
  | during (period : Period)
  | between (first last : Nat) (ordered : first ≤ last)
  deriving StableKey
/-- info: `between` has to satisfy a condition now that those which are there were not checked for: first ≤ last -/
#guard_msgs in
#eval change Event Ordered
/-- info: accepted -/
#guard_msgs in
#eval change Ordered Event

-- The names in a condition have to stand for the same parts as before. If two arguments have the same name, it is about the last one.
inductive Second where
  | edge (n n : Nat) (small : n < 5)
  deriving StableKey
inductive First where
  | edge (n m : Nat) (small : n < 5)
  deriving StableKey
/-- info: `edge`: in the condition `n < 5`, the field `edge.n` was part 2 and is part 1 now -/
#guard_msgs in
#eval change Second First
/-- info: accepted -/
#guard_msgs in
#eval change Second Second
-- Another `n` does not count, wherever it is.
structure Count where
  n : Nat
  deriving StableKey
inductive SecondOfTwo where
  | edge (n n : Nat) (count : Count) (small : n < 5)
  deriving StableKey
inductive FirstOfTwo where
  | edge (n m : Nat) (count : Count) (small : n < 5)
  deriving StableKey
/-- info: `edge`: in the condition `n < 5`, the field `edge.n` was part 2 and is part 1 now -/
#guard_msgs in
#eval change SecondOfTwo FirstOfTwo
structure Held where
  span : Span
  last : Nat
  deriving StableKey
structure Held' where
  span : Span
  number : Nat
  deriving StableKey
/-- info: accepted -/
#guard_msgs in
#eval change Held Held'
-- Nor does a type with this name.
structure Listed where
  first : Nat
  last : Nat
  n : Nat
  ordered : first ≤ last
  deriving StableKey
structure Listed' where
  first : Nat
  last : Nat
  n : Lower.first
  ordered : first ≤ last
  deriving StableKey
/-- info: accepted -/
#guard_msgs in
#eval change Listed Listed'
-- And what has a condition can get another name itself.
structure Stay where
  room : Nat
  nights : Span
  deriving StableKey
structure Stay' where
  room : Nat
  days : Span
  deriving StableKey
/-- info: accepted -/
#guard_msgs in
#eval change Stay Stay'
-- A field inside of another one can have the same name, too. It is not the one that the condition is about.
structure Early where
  first : Nat
  x : Before
  small : first < 5
  deriving StableKey
structure Late where
  y : After
  first : Nat
  small : first < 5
  deriving StableKey
/-- info: the key: the field `1.2.first` was part 2 and is part 4 now, as `2.1.first` -/
#guard_msgs in
#eval change ((Nat × Early) × Nat) (Nat × Late × Nat)
/-- An argument of `Twice`, which has the same condition. And `n` is the name of the argument as well as of a field here. -/
structure Inside where
  n : Nat
  m : Nat
  proved : 1 + 1 = 2
  deriving StableKey
inductive Twice where
  | of (n : Inside) (proved : 1 + 1 = 2)
  deriving StableKey
/-- info: accepted -/
#guard_msgs in
#eval change Twice Twice

-- Conditions on parts without bytes.
/-- info: `admin` has to satisfy a condition now that those which are there were not checked for: False -/
#guard_msgs in
#eval change Role Role'
/-- info: `2` has to satisfy a condition now that those which are there were not checked for: 1 + 1 = 2 -/
#guard_msgs in
#eval change (String × Nothing) (String × Proved)

-- Conditions that look the same.
namespace High
def limit := 10
structure Level where
  n : Nat
  small : n < limit
  deriving StableKey
end High
namespace Low
def limit := 5
structure Level where
  n : Nat
  small : n < limit
  deriving StableKey
end Low
structure Level (limit : Nat) where
  n : Nat
  small : n < limit
  deriving StableKey
/-- info: the key has to satisfy a condition now that those which are there were not checked for: n < limit, where limit = 5 (exactly: "LT.lt Nat n $1, where $1 = 5"; they were checked for: "LT.lt Nat n $1, where $1 = 10") -/
#guard_msgs in
#eval change High.Level Low.Level
/-- info: the key has to satisfy a condition now that those which are there were not checked for: n < limit, where limit = 5 (exactly: "LT.lt Nat n $1, where $1 = 5"; they were checked for: "LT.lt Nat n $1, where $1 = 10") -/
#guard_msgs in
#eval change (Level 10) (Level 5)
/-- info: accepted -/
#guard_msgs in
#eval change (Level 5) (Level 5)
/-- info: the key has to satisfy a condition now that those which are there were not checked for: less than 10 (exactly: "less than 10"; they were checked for: "less than 1000") -/
#guard_msgs in
#eval change (Fin 1000) (Fin 10)

/-- The condition is about a type parameter. What that is called makes no difference, but which type it is. -/
class Limited (α : Type) where
  limit : Nat
inductive Floor where
  | a | b
  deriving StableKey
inductive Room where
  | a | b
  deriving StableKey
instance : Limited Floor := ⟨10⟩
instance : Limited Room := ⟨5⟩
structure Index (α : Type) [Limited α] where
  n : Nat
  small : n < Limited.limit α
  deriving StableKey
namespace Turned
structure Index (β : Type) [Limited β] where
  n : Nat
  small : n < Limited.limit β
  deriving StableKey
end Turned
/-- info: the key has to satisfy a condition now that those which are there were not checked for: n < Limited.limit α (exactly: "LT.lt Nat n (Limited.limit $1), where $1 = Room"; they were checked for: "LT.lt Nat n (Limited.limit $1), where $1 = Floor") -/
#guard_msgs in
#eval change (Index Floor) (Index Room)
/-- info: accepted -/
#guard_msgs in
#eval change (Index Floor) (Turned.Index Floor)

-- In words that are the same, but for another number of components.
abbrev Two := { n : Nat × Nat // n.1 ≤ n.2 }
abbrev Three := { n : Nat × Nat × Nat // n.1 ≤ n.2.1 ∧ n.2.1 ≤ n.2.2 }
instance : StableKey Two := .via (condition := "ascending") (·.val) (fun n => if h : _ then some ⟨n, h⟩ else none) fun n => by simp [n.property]
instance : StableKey Three := .via (condition := "ascending") (·.val) (fun n => if h : _ then some ⟨n, h⟩ else none) fun n => by simp [n.property]
/-- info: the key has to satisfy a condition now that those which are there were not checked for: ascending (exactly: "ascending"; they were checked for: "ascending") -/
#guard_msgs in
#eval change (Two × Nat) Three

/-- The keys of a `Span`, with a text for the condition: that is what helps if Lean prints conditions in another way one day. -/
structure Stated where
  span : Span
instance : StableKey Stated := .via (fun s => (s.span.first, s.span.last))
  (fun (first, last) => if h : first ≤ last then some ⟨⟨first, last, h⟩⟩ else none) (condition := "LE.le Nat first last") fun s => by simp [s.span.ordered]
/-- info: accepted -/
#guard_msgs in
#eval change Span Stated

/-! ## `deriving`

Types that cannot be keys are in StableRejected.lean. -/

/-- One constructor, for others to come. -/
inductive Single (α : Type) where
  | first (key : α) (n : Nat)
  deriving Ord, StableKey, OrderedKey
instance [Any α] : Any (Single α) := ⟨return .first (← any) (← any)⟩

/-- Keys of a type of the program in the opposite order. -/
structure Latest where
  entry : Down Entry
  name : Down (Down String)
  deriving Ord, StableKey, OrderedKey

/-- The posts of a board, the last one first. Lean must not compute the bytes of such keys to see that a board is their beginning. -/
structure Posted where
  board : Principal
  newest : Down (UInt64 × UInt64)
  deriving StableKey
#guard contains (StableKey.Range.under (κ := Posted) Principal.anonymous) (toBytes (⟨.anonymous, ⟨5, 6⟩⟩ : Posted))
/-- Nor to see in which order they are. -/
inductive Moment where
  | between (first last : UInt64)
  | at (time : UInt64)
  deriving Ord, StableKey, OrderedKey
instance : Any Moment := ⟨do if ← once 2 then return .between (← any) (← any) else return .at (← any)⟩
/-- The default value of an argument can be made of another one. -/
inductive Stretch where
  | hours (first : Nat) (last : Nat := first + 1) (room : String := s!"{first}")
  | day
  deriving Ord, StableKey, OrderedKey, CandidType, BEq
instance : Any Stretch := ⟨do if ← once 5 then return .day else return .hours (← any) (← any) (← any)⟩
#guard (decodeCandid (Array Stretch) (encodeCandid (α := Array Stretch) #[.hours 5, .day])).toOption == some #[.hours 5 6 "5", .day]

-- Several types at once.
structure Left where
  n : Nat
inductive Right (α : Type) where
  | one (a : α) | none
deriving instance StableKey for Left, Right
/-- info: the key: the type `Tests.Keys.Left` was part 1 and is part 2 now -/
#guard_msgs in
#eval change (Left × Right Nat) (Right Nat × Left)

-- A type can have the instances that its keys need as parameters itself.
structure Equipped (α : Type) (F : Type → Type) [StableKey α] [StableKey (F Nat)] where
  first : α
  other : F Nat
  deriving StableKey
def equipped : Equipped String Option := ⟨"a", some 5⟩
#guard (ofBytes? (toBytes equipped)).any fun (k : Equipped ..) => k.first == "a" && k.other == some 5
#guard contains (StableKey.Range.under (κ := Equipped String Option) "a") (toBytes equipped) && !contains (StableKey.Range.under (κ := Equipped String Option) "b") (toBytes equipped)

-- Without parts, with conditions that are decided already, and with a condition that needs the proof of another one, which has no name.
deriving instance OrderedKey for Nothing, Proved, Note', Role'
-- With parts that have only one value, so that Lean knows what comes of comparing them.
inductive Version where
  | v1
  deriving Ord, StableKey, OrderedKey
structure Filed where
  version : Version
  number : Nat
  nothing : Nothing
  name : String
  deriving Ord, StableKey, OrderedKey
inductive Paper where
  | filed (version : Version) (number : Nat)
  | lost (nothing : Nothing) (name : Option String) (version : Version)
  deriving Ord, StableKey, OrderedKey
instance : Any Paper := ⟨do if ← once 2 then return .filed .v1 (← any) else return .lost {} (← any) .v1⟩
inductive Decided (limit : Nat) where
  | always (n : Nat) (always : 1 + 1 = 2) (small : n < limit)
  | never (n : Nat) (small : n < limit) (never : n + 1 = 0)
  | nonzero (n : Nat) (_ : n < limit) (nonzero : (⟨n, ‹_›⟩ : Fin limit).val ≠ 0)
  | nobody (never : 1 = 2)
  deriving Ord, StableKey, OrderedKey
instance : Any (Decided 1000) := ⟨do let n : Fin 1000 ← any; return .always n.val rfl n.isLt⟩
#guard (ofBytes? (α := Role') (toBytes Role.admin)).isNone
/-- error: `Tests.Keys.Undecided.mk`: the condition
  ∃ m, n = 2 * m
has no `Decidable` instance, so it cannot be checked when a key is read -/
#guard_msgs in
structure Undecided where
  n : Nat
  even : ∃ m, n = 2 * m
  deriving StableKey
/-- error: `Tests.Keys.Hidden.edge`: the condition
  n✝ < 5
is about an argument that has no name, or the same as a later one. Give it a name of its own: later versions find out by the names what the condition is about -/
#guard_msgs in
inductive Hidden where
  | edge (n : Nat) (small : n < 5) (n : Nat)
  deriving StableKey
/-- error: `Tests.Keys.Nameless.edge`: the condition
  x✝ < 5
is about an argument that has no name, or the same as a later one. Give it a name of its own: later versions find out by the names what the condition is about -/
#guard_msgs in
inductive Nameless where
  | edge (_ : Nat) (small : ‹Nat› < 5) (m : Nat)
  deriving StableKey
/-- error: `Tests.Keys.Unsaid.mk`: the argument `small` is implicit, so a key cannot have it -/
#guard_msgs in
structure Unsaid where
  n : Nat
  {small : n < 5}
  deriving StableKey

/-- error: `OrderedKey` says that the bytes of `StableKey` are in the order of `Ord`, but `Tests.Keys.TooEarly` has no `StableKey` instance yet. `deriving Ord, StableKey, OrderedKey` makes all three, in this order -/
#guard_msgs in
structure TooEarly where
  n : Nat
  deriving Ord, OrderedKey, StableKey
/-- error: `OrderedKey` says that the bytes of `StableKey` are in the order of `Ord`, but `Tests.Keys.Period` has no `Ord` instance yet. `deriving Ord, StableKey, OrderedKey` makes all three, in this order -/
#guard_msgs in
deriving instance OrderedKey for Period
/-- error: `Tests.Keys.Row.mk`: `span` has the type
  Span
which has no `OrderedKey` instance, so nothing is known about the order of its keys. `deriving OrderedKey` gives one to a type of your own, and `deriving instance OrderedKey for …` to one that you have not written -/
#guard_msgs in
deriving instance OrderedKey for Row
instance : Ord Trip := ⟨fun a b => compare a.there.start b.there.start⟩
/-- error: `Tests.Keys.Trip.mk`: `there` has the type
  Period
which has no `Ord` instance, so nothing is known about the order of its keys. `deriving Ord` gives one to a type of your own, and `deriving instance Ord for …` to one that you have not written -/
#guard_msgs in
deriving instance OrderedKey for Trip

/-- The order of the arguments is another one. -/
inductive Backwards where
  | of (n m : Nat)
  | none
  deriving StableKey
instance : Ord Backwards := ⟨fun
  | .of a b, .of c d => (compare b d).then (compare a c) | .none, .none => .eq | .none, _ => .gt | _, .none => .lt⟩
/-- error: Lean cannot see that the order of the `Ord` instance of `Tests.Keys.Backwards` is that of its bytes, which is the one of `deriving Ord`: first the constructors, in the order of the declaration, then their arguments, compared one after the other. The order in a map is that of the bytes. If it is the same order, make the instance with `deriving Ord`, or prove it with `OrderedKey.via` -/
#guard_msgs in
deriving instance OrderedKey for Backwards

/-- Its keys are numbers. -/
inductive Size where
  | small | large
  deriving Ord
def Size.number : Size → Nat | .small => 10 | .large => 20
instance : StableKey Size := .via Size.number (fun | 10 => some .small | 20 => some .large | _ => none) (condition := "10 or 20")
/-- error: `deriving OrderedKey` knows the bytes of `deriving StableKey`, but `Tests.Keys.Size` has others. For those of `StableKey.via` there is `OrderedKey.via` -/
#guard_msgs in
deriving instance OrderedKey for Size
instance : OrderedKey Size := .via Size.number fun a b => by cases a <;> cases b <;> rfl
deriving instance OrderedKey for Currency, Renamed

-- If Lean gives up, it says so itself.
/-- error: (deterministic) timeout -/
#guard_msgs (substring := true) in
set_option maxHeartbeats 1000 in
deriving instance OrderedKey for Item

/-! ## All of them -/

def tests : List (String × Gen (Except String Unit)) := [
  ("UInt8", laws UInt8), ("UInt16", laws UInt16), ("UInt32", laws UInt32), ("UInt64", laws UInt64),
  ("Int8", laws Int8), ("Int16", laws Int16), ("Int32", laws Int32), ("Int64", laws Int64),
  ("Nat", laws Nat), ("Int", laws Int), ("Bool", laws Bool), ("Char", laws Char), ("String", laws String),
  ("ByteArray", laws ByteArray), ("Principal", laws Principal), ("Option Nat", laws (Option Nat)),
  ("Option (Option Bool)", laws (Option (Option Bool))), ("Nat × Nat", laws (Nat × Nat)),
  ("String × ByteArray × Int", laws (String × ByteArray × Int)), ("(Nat × Bool) × String", laws ((Nat × Bool) × String)),
  ("Down Nat", laws (Down Nat)), ("Down (String × Int)", laws (Down (String × Int))), ("Principal × Down UInt64", laws (Principal × Down UInt64)),
  ("two bytes", laws { bytes : ByteArray // bytes.size = 2 }), ("Block", laws Block), ("Digest", laws Digest),
  ("Fin 1000", laws (Fin 1000)), ("Entry", laws Entry), ("Deep", laws Deep), ("Color", laws Color), ("Item", laws Item),
  ("Option Item × Color", laws (Option Item × Color)), ("Single Entry", laws (Single Entry)), ("Moment", laws Moment), ("Stretch", laws Stretch), ("Decided", laws (Decided 1000)),
  ("Paper", laws Paper), ("Tagged", laws Tagged), ("Note'", laws Note'), ("Renamed", laws Renamed),
  ("under Principal", beginnings Principal Entry), ("under Entry", beginnings Entry Deep),
  ("under Entry × String", beginnings (Entry × String) Deep), ("under ByteArray", beginnings ByteArray (ByteArray × ByteArray)),
  ("under UInt8", beginnings UInt8 (UInt8 × Nat)), ("under Down String", beginnings (Down String) (Down String × Nat)),
  ("startingWith", startingWith), ("sizes", sizes), ("hashes", hashes), ("exchanges", exchanges)]

/-- Runs each test `rounds` times. -/
def run (seed rounds : Nat) : IO Unit := do
  long 2000000
  for (name, test) in tests do
    let mut g := mkStdGen seed
    for _ in [0:rounds] do
      let (result, g') := test.run g
      g := g'
      if let .error e := result then throw (IO.userError s!"{name}: {e}")

end Tests.Keys

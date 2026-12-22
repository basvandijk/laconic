/-
The parts of the codec one by one, against dfinity's reference implementation: long numbers, the text
of principals, subtyping, the text of `.did` files, and maps and sets.
-/
import Candid.Did.Check
import IC.Codec.Containers
import IC.Codec.Did
import Tests.Codec
import Tests.Same

namespace Tests.Basics

open IC IC.Codec Tests.Codec

/-- Runs a check with random data `rounds` times. It gives an explanation if something is wrong. -/
def repeatedly (name : String) (seed rounds : Nat) (check : Gen (Option String)) : IO Unit := do
  let mut g := mkStdGen seed
  for _ in [0:rounds] do
    let (wrong?, g') := check.run g
    g := g'
    if let some wrong := wrong? then throw (IO.userError s!"{name}: {wrong}")

/-! ## Numbers -/

def numbers : Gen (Option String) := do
  let n ← anyNat 3000
  let i : Int := if ← once 2 then n else -n
  if (pushNat n .empty).toList != Candid.leb128 n then return s!"{n} is written as {pushNat n .empty}"
  if (pushInt i .empty).toList != Candid.sleb128 i then return s!"{i} is written as {pushInt i .empty}"
  match readNat (pushNat n .empty) 0, readInt (pushInt i .empty) 0 with
  | .ok n' _, .ok i' _ => if n' != n || i' != i then return s!"{n} and {i} are read as {n'} and {i'}"
  | _, _ => return s!"{n} or {i} cannot be read"
  return none

/-- Messages with any bytes for a number, which may be longer than it has to be, or have no end. -/
def anyNumbers (seed rounds : Nat) : IO Unit := do
  let mut g := mkStdGen seed
  for k in [0:rounds] do
    let (bytes, g') := (do
      let digits ← times (← below 200) do return (128 + (← below 128)).toUInt8
      let last ← pick #[0, 1, 63, 64, 127, (← below 128).toUInt8]
      return if ← once 10 then digits else digits ++ [last] : Gen (List UInt8)).run g
    g := g'
    let (type, s) : UInt8 × Subject := if k % 2 == 0 then (0x7d, subject "Nat" Nat) else (0x7c, subject "Int" Int)
    discard <| Tests.Codec.check s ⟨("DIDL".toUTF8.toList ++ [0, 1, type] ++ bytes).toArray⟩ 100000 {}

/-! ## Principals -/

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

def subtypes : Gen (Option String) := do
  let s ← pick (subjects.filter (!·.types.isEmpty))
  let (table, slots) := internAll s.types
  let some (T, ts) ← senderTypes table slots | return none
  let some (U, us) ← senderTypes (← if ← once 2 then pure table else pure T.raw) slots | return none
  let closed (T : Candid.TypeTable) (t : Candid.Slot) : ClosedType := ⟨T.raw.entries.map .ofComposite, t⟩
  for _ in [0:10] do
    let t ← if ← once 3 then pick (if ts.isEmpty then #[.primitive .null] else ts.toArray) else anySlot T.size
    let u ← if ← once 3 then pick (if us.isEmpty then #[.primitive .null] else us.toArray) else if ← once 2 then pure t else anySlot U.size
    let some a := T.root? t | return none
    let some b := U.root? u | return none
    let expected := Candid.decSubtype T U a b
    if isSubtype (closed T t) (closed U u) != expected then
      return s!"{s.name}: {repr t} of {repr T.raw} is a subtype of {repr u} of {repr U.raw}: {expected}"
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

def descriptions : IO Unit := do
  for (name, types) in subjects.toList.map (fun s => (s.name, s.types)) ++
      [("Tuple", CandidArgs.types (Args (Tuple × Nothing))), ("Labels", CandidArgs.types Labels), ("maps", CandidArgs.types (Args (Std.TreeMap Principal Labels × Std.HashSet Nat)))] do
    for kind in [MethodKind.query, .update, .compositeQuery] do
      let text := describe types kind
      match Candid.Did.checkDescriptionIn [] text with
      | .error e => throw (IO.userError s!"{name}: {e} in the description\n{text}")
      | .ok interface =>
        let expected := (Ty.service [("the method", .func types types kind.annotations)]).closed
        let actual : Option ClosedType := interface.service.map fun (_, slot) => ⟨interface.table.raw.entries.map .ofComposite, slot⟩
        unless actual.any (same expected) do throw (IO.userError s!"{name}: another interface is described by\n{text}")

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

/-! ## Types that refuse values -/

private structure Even where
  half : Nat
  deriving BEq

private instance : CandidType Even := .via (fun e => 2 * e.half) fun n => if n % 2 == 0 then .ok ⟨n / 2⟩ else .error s!"{n} is odd"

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

#guard (decodeCandid (Option Even) (encodeCandid (some 4))).toOption == some (some ⟨2⟩)
#guard (decodeCandid (Option Even) (encodeCandid (some "4"))).toOption == some none
#guard refused (Option Even) (some 5) == "0: 5 is odd"
#guard refused (Option Even) 5 == "0: 5 is odd"
#guard refused (Option (Array Even × Nat)) (some (#[4, 5], 1)) == "0.0.[]: 5 is odd"
#guard refused Interval (1, 2) != "accepted"
#guard refused (Option Interval) (some ({ first := 1, last := 2, ordered := by decide } : Interval)) == "accepted"

/-! ## The order of principals -/

/-- As that of `Array`. -/
def order : Gen (Option String) := do
  let bytes (n : Nat) : Gen (Array UInt8) := return (← times (← below n) do return (← below 3).toUInt8).toArray
  let (a, b) := (← bytes 5, ← bytes 5)
  return if compare (ByteArray.mk a) ⟨b⟩ == compare a b then none else some s!"{a} {b}"

example : Std.TransOrd Principal := inferInstance
example : Std.LawfulEqOrd Principal := inferInstance

/-! ## Maps and sets -/

def containers : Gen (Option String) := do
  let pairs := (← times (← below 40) do return (← below 30, ← anyNat 70)).toArray
  let last (k : Nat) : Option Nat := (pairs.toList.reverse.find? (·.1 == k)).map (·.2)
  let bytes := encodeCandid pairs
  match decodeCandid (Std.HashMap Nat Nat) bytes, decodeCandid (Std.TreeMap Nat Nat) bytes with
  | .ok hash, .ok tree =>
    for k in [0:31] do if hash[k]? != last k || tree[k]? != last k then return s!"{pairs}: the value for {k}"
    if encodeCandid tree != encodeCandid tree.toArray || encodeCandid hash != encodeCandid hash.toArray then return s!"{pairs}: writing"
  | _, _ => return s!"{pairs}: reading"
  let keys := pairs.map (·.1)
  match decodeCandid (Std.HashSet Nat) (encodeCandid keys), decodeCandid (Std.TreeSet Nat) (encodeCandid keys) with
  | .ok hash, .ok tree =>
    for k in [0:31] do if hash.contains k != keys.contains k || tree.contains k != keys.contains k then return s!"{keys}: {k}"
    if encodeCandid tree != encodeCandid tree.toArray || encodeCandid hash != encodeCandid hash.toArray then return s!"{keys}: writing"
  | _, _ => return s!"{keys}: reading"
  return none

end Tests.Basics

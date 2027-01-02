import Lean.Elab.Term
import Candid.Principal

/-!
Principals: the identities of canisters and users.
-/

namespace IC

/-! ## Equality and order of bytes

They are lawful, which proofs about maps need whose keys are principals or blobs. -/

instance : LawfulBEq ByteArray where
  rfl {a} := show (a.data == a.data) = true from BEq.rfl
  eq_of_beq h := ByteArray.ext (eq_of_beq (α := Array UInt8) h)

protected def compareBytes (a b : ByteArray) (i : Nat) : Ordering :=
  if h : i < a.size then
    if h' : i < b.size then (compare a[i] b[i]).then (IC.compareBytes a b (i + 1)) else .gt
  else if i < b.size then .lt else .eq
termination_by a.size - i

/-- Bytes are ordered as in a dictionary. -/
instance : Ord ByteArray := ⟨fun a b => IC.compareBytes a b 0⟩

private theorem compareBytes_eq (a b : ByteArray) (i : Nat) :
    IC.compareBytes a b i = List.compareLex compare (a.data.toList.drop i) (b.data.toList.drop i) := by
  have size (x : ByteArray) : x.data.toList.length = x.size := Array.length_toList
  have next (x : ByteArray) (h : i < x.size) : x.data.toList.drop i = x[i] :: x.data.toList.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons (by rw [size]; exact h)]; rfl
  have done (x : ByteArray) (h : ¬ i < x.size) : x.data.toList.drop i = [] :=
    List.drop_eq_nil_of_le (by rw [size]; omega)
  unfold IC.compareBytes
  split
  · next h =>
    rw [next a h]
    split
    · next h' => rw [next b h', List.compareLex_cons_cons, compareBytes_eq a b (i + 1)]
    · next h' => rw [done b h', List.compareLex_cons_nil]
  · next h =>
    rw [done a h]
    split
    · next h' => rw [next b h', List.compareLex_nil_cons]
    · next h' => rw [done b h', List.compareLex_nil_nil]
termination_by a.size - i

/-- This is the order of their lists. -/
theorem compare_bytes (a b : ByteArray) : compare a b = compare a.data.toList b.data.toList := by
  show IC.compareBytes a b 0 = _
  rw [compareBytes_eq]; rfl

instance : Std.TransOrd ByteArray where
  eq_swap {a b} := by rw [compare_bytes, compare_bytes]; exact Std.OrientedOrd.eq_swap
  isLE_trans {a b c} h h' := by rw [compare_bytes] at *; exact Std.TransOrd.isLE_trans h h'

instance : Std.LawfulEqOrd ByteArray where
  compare_self {a} := by rw [compare_bytes]; exact Std.ReflOrd.compare_self
  eq_of_compare {a b} h := by
    rw [compare_bytes] at h
    exact ByteArray.ext (Array.toList_inj.mp (Std.LawfulEqOrd.eq_of_compare h))

/-! ## Principals -/

/-- The identity of a canister, a user or a subnet: at most 29 bytes. -/
structure Principal where
  bytes : ByteArray
  size_le : bytes.size ≤ _root_.Candid.maxPrincipalLength
  deriving DecidableEq

namespace Principal

def ofBytes? (bytes : ByteArray) : Option Principal :=
  if h : bytes.size ≤ _root_.Candid.maxPrincipalLength then some ⟨bytes, h⟩ else none

/-- The management canister, `aaaaa-aa`: the system's own functions. -/
def managementCanister : Principal := ⟨.empty, by decide⟩

/-- The sender of a message that nobody signed, `2vxsx-fae`. -/
def anonymous : Principal := ⟨⟨#[4]⟩, by decide⟩

instance : Inhabited Principal := ⟨managementCanister⟩

def isAnonymous (p : Principal) : Bool := p.bytes == anonymous.bytes

instance : Hashable Principal := ⟨fun p => hash p.bytes⟩

/-- Principals are ordered by their bytes. -/
instance : Ord Principal := ⟨compareOn bytes⟩
instance : Std.TransOrd Principal := inferInstanceAs (Std.TransCmp (compareOn bytes))
instance : Std.LawfulEqOrd Principal where
  compare_self := Std.ReflCmp.compare_self (cmp := compareOn bytes)
  eq_of_compare {p q} h := by
    cases p; cases q
    cases Std.LawfulEqOrd.eq_of_compare (α := ByteArray) h
    rfl

/-! ## Text

The text of a principal is the base32 encoding of a CRC-32 checksum and its bytes, in
groups of five characters. DFINITY's `Candid.principalText` defines it; these are the same
functions on arrays, for canisters that print many principals (`Tests.Basics` compares them). -/

/-- One byte into a CRC-32 (reflected, polynomial `0xEDB88320`). -/
private def crcByte (crc : UInt32) (byte : UInt8) : UInt32 := go 8 (crc ^^^ byte.toUInt32)
where go : Nat → UInt32 → UInt32
  | 0, c => c
  | n + 1, c => go n (if c &&& 1 == 1 then (c >>> 1) ^^^ 0xEDB88320 else c >>> 1)

private def checksum (bytes : ByteArray) : UInt32 := (bytes.foldl crcByte 0xFFFFFFFF) ^^^ 0xFFFFFFFF

private def base32Char (v : UInt32) : Char :=
  if v < 26 then Char.ofNat (97 + v.toNat) else Char.ofNat (24 + v.toNat)

/-- The state of base32 encoding: the text, the characters in it, and the bits not yet written. -/
private structure Encoding where
  text : String := ""
  count : Nat := 0
  bits : UInt32 := 0
  width : UInt32 := 0

private def Encoding.char (e : Encoding) (v : UInt32) : Encoding :=
  let text := if e.count != 0 && e.count % 5 == 0 then e.text.push '-' else e.text
  { e with text := text.push (base32Char v), count := e.count + 1 }

private def Encoding.byte (e : Encoding) (b : UInt8) : Encoding :=
  let bits := (e.bits <<< 8) ||| b.toUInt32
  let width := e.width + 8
  -- Fewer than five bits were left over, so there are one or two characters to write.
  let e := { e with bits, width := width - 5 }.char ((bits >>> (width - 5)) &&& 31)
  if e.width < 5 then e else { e with width := e.width - 5 }.char ((e.bits >>> (e.width - 5)) &&& 31)

/-- The principal's text, such as `ryjl3-tyaaa-aaaaa-aaaba-cai`. -/
def toText (p : Principal) : String :=
  let crc := checksum p.bytes
  let e : Encoding := ([crc >>> 24, crc >>> 16, crc >>> 8, crc].map (·.toUInt8)).foldl .byte {}
  let e := p.bytes.foldl .byte e
  if e.width == 0 then e.text else (e.char ((e.bits <<< (5 - e.width)) &&& 31)).text

/-- The principal that `text` stands for, ignoring the case of its letters. `none` if it is
not the text of a principal, which its checksum decides. -/
def ofText? (text : String) : Option Principal := do
  ofBytes? ⟨(← _root_.Candid.principalOfText? text).toArray⟩

instance : ToString Principal := ⟨toText⟩
instance : Repr Principal := ⟨fun p _ => s!"principal! \"{p}\""⟩

end Principal

open Lean Elab Term Meta in
/-- A principal from its text, checked when the program is compiled:
`principal! "ryjl3-tyaaa-aaaaa-aaaba-cai"`. -/
elab "principal! " text:str : term => do
  let some p := Principal.ofText? text.getString
    | throwErrorAt text "this is not the text of a principal"
  let bytes := p.bytes.toList.toArray.map fun b => Syntax.mkNumLit (toString b.toNat)
  elabTerm (← `((⟨⟨#[$bytes,*]⟩, by decide⟩ : IC.Principal))) (some (mkConst ``IC.Principal))

/-- Bytes are shown in hexadecimal. This is what `deriving Repr` needs for a type with a `ByteArray` in it. -/
scoped instance : Repr ByteArray where
  reprPrec bs _ := s!"hex! \"{digits bs}\""
where
  /-- This is a function of its own, since `foldl` is not always a loop in an instance (see `IC.Candid.pushEach`). -/
  digits (bs : ByteArray) : String := bs.foldl (fun s b => (s.push (digit (b >>> 4))).push (digit (b &&& 15))) ""
  digit (d : UInt8) : Char := Nat.digitChar d.toNat

open Lean Elab Term in
/-- Bytes from their hexadecimal digits, checked when the program is compiled: `hex! "00ff"`.
Spaces may separate them. -/
elab "hex! " text:str : term => do
  let digits := text.getString.toList.filter (· != ' ')
  let value (c : Char) : TermElabM Nat := do
    if '0' ≤ c ∧ c ≤ '9' then return c.toNat - '0'.toNat
    if 'a' ≤ c ∧ c ≤ 'f' then return c.toNat - 'a'.toNat + 10
    if 'A' ≤ c ∧ c ≤ 'F' then return c.toNat - 'A'.toNat + 10
    throwErrorAt text "`{c}` is not a hexadecimal digit"
  let rec bytes : List Char → TermElabM (List Nat)
    | a :: b :: rest => return (16 * (← value a) + (← value b)) :: (← bytes rest)
    | [] => return []
    | _ => throwErrorAt text "an odd number of hexadecimal digits"
  let bytes := (← bytes digits).toArray.map fun b => Syntax.mkNumLit (toString b)
  elabTerm (← `((⟨#[$bytes,*]⟩ : ByteArray))) (some (mkConst ``ByteArray))

open Lean Elab Term in
/-- The bytes that a file has when the program is compiled, such as a picture: `include_bytes "logo.png"`. As with `include_str`, the path begins at the
folder of this Lean file, and Lake sees a change of the file only if `lakefile.toml` names it. -/
elab "include_bytes " path:str : term => do
  let file := ((System.FilePath.mk (← getFileName)).parent.getD ".") / path.getString
  let bytes ← try IO.FS.readBinFile file catch e => throwErrorAt path e.toMessageData
  -- Lean has literals for texts only, so there is a character for each byte.
  let text := Syntax.mkStrLit (bytes.foldl (·.push <| Char.ofNat ·.toNat) "")
  elabTerm (← `((String.foldl (·.push ·.toUInt8) .empty $text : ByteArray))) (some (mkConst ``ByteArray))

end IC

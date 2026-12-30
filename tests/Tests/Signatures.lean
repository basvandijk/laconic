/-
What the tests of signatures have in common: random elements of fields and curves, the laws that hold for them, vectors in files, and signatures with one
bit changed.
-/
import IC.Curve.Point
import IC.Principal
import Tests.Random

namespace Tests.Signatures
open IC IC.Curve

/-! ## Random elements -/

/-- Fields of which the tests take random elements. -/
class Random (F : Type) where
  any : Gen F

/-- Also negative numbers, and ones that are larger than `p`: these stand for their remainders. -/
instance : Random (Residue p) := ⟨return ⟨(← below (6 * p) : Nat) - 3 * (p : Int)⟩⟩

/-- A random point of the curve. There is one for about every other x-coordinate. -/
partial def anyPoint [Curve F] [Random F] [Inhabited F] : Gen (Point F) := do
  match Point.ofX? (← Random.any (F := F)) (← once 2) with
  | some P => return P
  | none => anyPoint

/-- A number in bytes, the highest one first. -/
def numberBytes (n size : Nat) : ByteArray := ⟨Array.ofFn fun i : Fin size => (n >>> (8 * (size - 1 - i))).toUInt8⟩

def anyBytes (size : Nat) : Gen ByteArray := return numberBytes (← below (256 ^ size)) size

/-! ## Laws -/

/-- What holds in every field. -/
def field (F : Type) [Field F] [Random F] [Inhabited F] : Gen (Option String) := do
  let a : F ← Random.any
  let b : F ← Random.any
  let c : F ← Random.any
  unless a + b == b + a && (a + b) + c == a + (b + c) && a - b == a + -b && a - a == 0 && 3 • a == a + a + a do return "a sum"
  unless a * b == b * a && (a * b) * c == a * (b * c) && (a + b) * c == a * c + b * c && a * 1 == a && a * 0 == 0 do return "a product"
  unless reduce (a ⊗ b + c) == a * b + c && reduce a == a do return "a product without its remainder"
  if a == b || a == a + 1 then return "different elements that are equal"
  unless a * inverse a == 1 && inverse (0 : F) == 0 do return "an inverse"
  let root := sqrt? (a * a)
  unless root == some a || root == some (-a) do return "the root of a square"
  if let some root := sqrt? b then unless root * root == b do return "a root"
  unless sqrt? (0 : F) == some 0 do return "the root of zero"
  return none

/-- What holds for numbers modulo `p`. `other` is one that has no square root. -/
def residues (p : Nat) (other : Residue p) : Gen (Option String) := do
  if let some wrong ← field (Residue p) then return wrong
  let a : Residue p ← Random.any
  -- Then one of these two has a root.
  unless (sqrt? a).isSome != (sqrt? (a * other)).isSome do return "neither a nor a * other is a square, or both are"
  unless (sqrt? a).isSome == (a.pow ((p - 1) / 2) == 1) do return "Euler's criterion for squares"
  unless a.toNat < p && ⟨a.toNat⟩ == a && a == ⟨a.int + 5 * p⟩ && a == ⟨a.int - 5 * p⟩ do return "a remainder"
  unless sqrt? (⟨p⟩ : Residue p) == some 0 && inverse (⟨p⟩ : Residue p) == 0 do return "zero in another form"
  unless Residue.ofNat? (p := p) a.toNat == some a do return "a remainder as a number"
  for n in [p, p + a.toNat] do if (Residue.ofNat? (p := p) n).isSome then return "a number that is no remainder"
  return none

/-- What holds for the points of every curve, which are a group. `order` is how many points there are. -/
def group [Add P] [Neg P] [BEq P] (zero : P) (double : P → P) (mul : Nat → P → P) (order : Nat) (point : Gen P) : Gen (Option String) := do
  let P ← point
  let Q ← point
  let R ← point
  let (m, n) := (← below (2 ^ 256), ← below (2 ^ 64))
  -- Formulas that are not for equal points, or not for the neutral one, give only zeros for them, and these are equal to every point.
  if P == -P || [P, P + Q, P + P, P + -P, P + zero, zero + P, zero + zero, double P, double zero].any (· == Q) then return "different points that are equal"
  unless P + Q == Q + P && (P + Q) + R == P + (Q + R) && P + zero == P && zero + P == P && P + -P == zero do return "a sum"
  unless double P == P + P && double zero == zero && zero + zero == zero && -zero == zero do return "a double"
  unless mul 0 P == zero && mul 1 P == P && mul 3 P == P + P + P && mul (m + n) P == mul m P + mul n P && mul n (mul m P) == mul (m * n) P do
    return "a multiple"
  unless sumOfMultiples zero double (· + ·) m P n Q == mul m P + mul n Q && sumOfMultiples zero double (· + ·) n P m P == mul (m + n) P do
    return "a sum of multiples"
  unless mul order P == zero do return "the number of points of the curve"
  return none

private def timesA [Curve F] (x : F) : F := match (Curve.a : Option F) with | some a => a * x | none => 0

def isOnCurve [Curve F] (P : Point F) : Bool :=
  P.y * P.y * P.z == P.x * P.x * P.x + timesA P.x * P.z * P.z + Curve.timesB 1 * P.z * P.z * P.z

/-- What holds for the points of a curve `y² = x³ + a * x + b`. -/
def curve (F : Type) [Curve F] [Random F] [Inhabited F] (order : Nat) : Gen (Option String) := do
  if let some wrong ← group (.infinity : Point F) .double .mul order anyPoint then return wrong
  let P : Point F ← anyPoint
  let Q : Point F ← anyPoint
  unless isOnCurve P && isOnCurve (P + Q) && isOnCurve P.double && isOnCurve (.infinity : Point F) do return "points of the curve"
  let some (x, y) := (P + Q).affine? | return "a point without coordinates"
  unless P + Q == ⟨x, y, 1⟩ && y * y == x * x * x + timesA x + Curve.timesB 1 && (Point.infinity : Point F).affine?.isNone do return "the coordinates of a point"
  if let some P := (Point.ofX? 0 false : Option (Point F)) then unless P.affine?.any (·.1 == 0) do return "the coordinates of a point with x = 0"
  if P + Q == ⟨x + 1, y, 1⟩ || P + Q == ⟨x, y + 1, 1⟩ then return "points that are equal, although one of their coordinates is not"
  unless Curve.sign y != Curve.sign (-y) do return "the sign of y, which should differ from that of -y"
  unless Point.ofX? x (Curve.sign y) == some (P + Q) && Point.ofX? x (!Curve.sign y) == some (-(P + Q)) do return "the points with the same x"
  return none

/-- A point in 33 bytes. -/
def compress [Curve (Residue p)] (P : Point (Residue p)) : ByteArray :=
  let (x, y) := P.affine?.get!
  ⟨#[if y.toNat % 2 == 0 then 2 else 3]⟩ ++ numberBytes x.toNat 32

/-! ## Signatures -/

/-- Changes one of the bits. -/
def flip (bytes : ByteArray) (bit : Nat) : ByteArray := bytes.set! (bit / 8) (bytes[bit / 8]! ^^^ (1 <<< (bit % 8).toUInt8))

/-- The first of these for which something does not hold. It tries all of them at the same time, on as many processors as there are. -/
def firstWrong (xs : List α) (holds : α → Bool) : Option α :=
  ((xs.map fun x => (x, Task.spawn fun _ => holds x)).find? (!·.2.get)).map (·.1)

/-- With any bit changed, of the key, the message or the signature, nothing fits any more. Neither does it with a byte less or more. -/
def damaged (verify : (publicKey message signature : ByteArray) → Bool) (publicKey message signature : ByteArray) : IO Unit := do
  unless verify publicKey message signature do throw (.userError "the signature should be right")
  let others (bytes : ByteArray) := (List.range (8 * bytes.size)).map (fun bit => (s!"bit {bit}", flip bytes bit)) ++
    [("a byte less", bytes.extract 0 (bytes.size - 1)), ("a byte more", bytes.push 0), ("a byte before it", ⟨#[0]⟩ ++ bytes), ("nothing", .empty)]
  let wrong := (others publicKey).map (fun (change, key) => (s!"the key, {change}", key, message, signature)) ++
    (others message).map (fun (change, message) => (s!"the message, {change}", publicKey, message, signature)) ++
    (others signature).map (fun (change, signature) => (s!"the signature, {change}", publicKey, message, signature))
  if let some (change, _) := firstWrong wrong fun (_, key, message, signature) => !verify key message signature then
    throw (.userError s!"{change}: this should be refused")

/-- Bytes from their hexadecimal digits. -/
def unhex (text : String) : ByteArray :=
  let digit (c : Char) : Nat := if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10
  let rec bytes : List Char → List UInt8
    | a :: b :: rest => (16 * digit a + digit b).toUInt8 :: bytes rest
    | _ => []
  ⟨(bytes text.toList).toArray⟩

/-- The lines of a file in `signatures` with their columns, but without the first line, which has the names of these. -/
def table (file : String) : IO (List (List String)) := return ((← IO.FS.lines s!"Tests/signatures/{file}").toList.drop 1).map (·.splitOn ",")

end Tests.Signatures

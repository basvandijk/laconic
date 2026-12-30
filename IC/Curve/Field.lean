/-!
Arithmetic for the curves of signatures: numbers modulo a prime number, and what the fields of the curves have in common.

The numbers are Lean's own. Each operation on large ones is a call of Lean's runtime, which makes a new object for the result. So sums are not
cheap: in a program one takes almost as long as a product, and in a canister a third or a half of that. Remainders are the most expensive: in a
canister one costs about three times as much as a product. So the formulas for the curves have few operations of any kind, and above all few
remainders, whereas the usual ones save products by means of more sums.

Only what is public goes through this code, so it does not matter that some numbers take it longer than others.
-/

namespace IC.Curve

/-! ## Multiples -/

/-- Goes through the binary digits of `n` below the highest one, from high to low: for each it doubles, and for a 1 it adds as well. -/
@[specialize] def ladder (n : Nat) (double add : α → α) (a : α) : α := go n.log2 a
where @[specialize] go : Nat → α → α
  | 0, a => a
  | k + 1, a => let a := double a; go k (if n.testBit k then add a else a)

/-- `m` times `a`, and `n` times `b` added to it. It doubles only as often as for one of the two. -/
@[specialize] def sumOfMultiples (zero : α) (double : α → α) (add : α → α → α) (m : Nat) (a : α) (n : Nat) (b : α) : α :=
  let both := add a b
  go both (max m.log2 n.log2 + 1) zero
where @[specialize] go (both : α) : Nat → α → α
  | 0, sum => sum
  | k + 1, sum =>
    let sum := double sum
    go both k (match m.testBit k, n.testBit k with
      | true, true => add sum both
      | true, false => add sum a
      | false, true => add sum b
      | false, false => sum)

/-! ## Fields -/

/-- What the fields of the curves have in common.

A value consists of integers that stand for their remainders modulo a prime number `p`. Sums, differences and small multiples stay as they come, so
they can be larger than `p`, or negative. This is always right, but products of long numbers take long. So `*` makes its result short again. -/
class Field (F : Type) extends Add F, Sub F, Neg F, Mul F, SMul Nat F, BEq F where
  ofNat : Nat → F
  /-- The product as it comes, for a sum of products: there one `reduce` at the end is enough. -/
  times : F → F → F
  /-- The remainders themselves. -/
  reduce : F → F
  /-- Of zero this is zero. -/
  inverse : F → F
  sqrt? : F → Option F

export Field (reduce inverse sqrt?)
@[inherit_doc] scoped infixl:70 " ⊗ " => Field.times

@[always_inline] instance [Field F] : OfNat F n := ⟨Field.ofNat n⟩

/-- An integer, which stands for its remainder modulo `p`. For inverses and square roots `p` has to be a prime number. -/
structure Residue (p : Nat) where
  int : Int
  deriving Inhabited

namespace Residue

/-- The remainder, at least 0 and less than `p`. -/
def toNat (a : Residue p) : Nat := (a.int % p).toNat

def pow (a : Residue p) (n : Nat) : Residue p := ⟨Nat.powMod a.toNat n p⟩

/-- `n` itself, but only if it is less than `p`. -/
def ofNat? (n : Nat) : Option (Residue p) := if n < p then some ⟨n⟩ else none

/-- A square root, if there is one. For this `p` has to be 3 modulo 4, or 5 modulo 8. -/
def sqrt? (a : Residue p) : Option (Residue p) :=
  let isRoot (b : Residue p) : Bool := (b.int * b.int - a.int) % p == 0
  if p % 4 == 3 then
    let b := a.pow ((p + 1) / 4)
    if isRoot b then some b else none
  else
    -- If `a` has a root, then this is one of `a` or of `-a`. In the second case it still has to be multiplied by a root of -1.
    let b := a.pow ((p + 3) / 8)
    let c : Residue p := ⟨b.int * Nat.powMod 2 ((p - 1) / 4) p % p⟩
    if isRoot b then some b else if isRoot c then some c else none

@[always_inline] instance : Field (Residue p) where
  ofNat n := ⟨n⟩
  add a b := ⟨a.int + b.int⟩
  sub a b := ⟨a.int - b.int⟩
  neg a := ⟨-a.int⟩
  smul n a := ⟨n * a.int⟩
  times a b := ⟨a.int * b.int⟩
  reduce a := ⟨a.int % p⟩
  mul a b := ⟨a.int * b.int % p⟩
  beq a b := (a.int - b.int) % p == 0
  inverse a := a.pow (p - 2)
  sqrt? := Residue.sqrt?

end Residue

/-! ## Numbers in bytes -/

/-- The number that the bytes from `start` to `stop` are, the highest first. -/
def number (bytes : ByteArray) (start stop : Nat) : Nat := bytes.foldl (fun n byte => n <<< 8 ||| byte.toNat) 0 start stop

/-- The same with the lowest byte first. -/
def numberLowFirst (bytes : ByteArray) (start stop : Nat) : Nat := (bytes.extract start stop).data.foldr (fun byte n => n <<< 8 ||| byte.toNat) 0

end IC.Curve

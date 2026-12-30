/-!
The fields of the curve BLS12-381: `Fp`, the integers modulo a prime number `p` of 381 bits, and two extensions of it, `Fp2` and `Fp12`.

The numbers are Lean's own. Each operation on large ones is a call of Lean's runtime, in which a sum takes about as long as a product, and
a remainder about twice as long. So these formulas have few operations of any kind, and above all few remainders, whereas the usual ones save
products by means of more sums. For the same reason there is no `Fp6` between `Fp2` and `Fp12`: it would save nothing.
-/

namespace IC.Bls12381

/-! ## Numbers -/

/-- The number that all others follow from. The literature has it with a minus sign, as `x`, `z` or `u`. -/
def seed : Nat := 0xd201000000010000

/-- The prime number of the fields. -/
def p : Nat := 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab

/-- The number of points in each of the groups `G1` and `G2`, which is prime too. -/
def r : Nat := 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001

example : r = seed ^ 4 - seed ^ 2 + 1 := by decide
example : 3 * (p + seed) = (seed + 1) ^ 2 * r := by decide

/-- Goes through the binary digits of `n` below the highest one, from high to low: for each it doubles, and for a 1 it adds as well. -/
@[specialize] def ladder (n : Nat) (double add : α → α) (a : α) : α := go n.log2 a
where @[specialize] go : Nat → α → α
  | 0, a => a
  | k + 1, a => let a := double a; go k (if n.testBit k then add a else a)

/-! ## The operations -/

/-- What `Fp` and `Fp2` have in common.

A value consists of integers that stand for their remainders modulo `p`. Sums, differences and small multiples stay as they come, so they
can be larger than `p`, or negative. This is always right, but products of long numbers take long. So `*` makes its result short again. -/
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
@[inherit_doc] infixl:70 " ⊗ " => Field.times

@[always_inline] instance [Field F] : OfNat F n := ⟨Field.ofNat n⟩

/-! ## Fp -/

/-- An integer, which stands for its remainder modulo `p`. -/
structure Fp where
  int : Int
  deriving Inhabited

namespace Fp

/-- The remainder, at least 0 and less than `p`. -/
def toNat (a : Fp) : Nat := (a.int % p).toNat

def pow (a : Fp) (n : Nat) : Fp := ⟨Nat.powMod a.toNat n p⟩

@[always_inline] instance : Field Fp where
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
  -- This is a root if there is one, since `p` is 3 modulo 4.
  sqrt? a := let b := a.pow ((p + 1) / 4); if b.int * b.int % p == a.int % p then some b else none

end Fp

/-! ## Fp2 -/

/-- `re + im * i`, where `i² = -1`. -/
structure Fp2 where
  (re im : Fp)
  deriving Inhabited

namespace Fp2

/-- The product with `ξ = 1 + i`. This number has neither a square root nor a cube root in `Fp2`, so `Fp12` can be made with it. -/
@[inline] def timesξ (a : Fp2) : Fp2 := ⟨a.re - a.im, a.re + a.im⟩

/-- `a ^ p`. -/
@[inline] def conj (a : Fp2) : Fp2 := ⟨a.re, -a.im⟩

/-- The product with a number of `Fp`. -/
@[inline] def scale (a : Fp2) (b : Fp) : Fp2 := ⟨a.re * b, a.im * b⟩

/-- The square as it comes, like `⊗`. -/
@[inline] def square (a : Fp2) : Fp2 := ⟨(a.re + a.im) ⊗ (a.re - a.im), (a.re + a.re) ⊗ a.im⟩

protected def mul (a b : Fp2) : Fp2 := ⟨reduce (a.re ⊗ b.re - a.im ⊗ b.im), reduce (a.re ⊗ b.im + a.im ⊗ b.re)⟩

@[always_inline] instance : Field Fp2 where
  ofNat n := ⟨Field.ofNat n, Field.ofNat 0⟩
  add a b := ⟨a.re + b.re, a.im + b.im⟩
  sub a b := ⟨a.re - b.re, a.im - b.im⟩
  neg a := ⟨-a.re, -a.im⟩
  smul n a := ⟨n • a.re, n • a.im⟩
  times a b := ⟨a.re ⊗ b.re - a.im ⊗ b.im, a.re ⊗ b.im + a.im ⊗ b.re⟩
  reduce a := ⟨reduce a.re, reduce a.im⟩
  mul := Fp2.mul
  beq a b := a.re == b.re && a.im == b.im
  inverse a := a.conj.scale (inverse (a.re ⊗ a.re + a.im ⊗ a.im))
  sqrt? a := do
    -- `s²` is the norm of `a`, which is `a * a.conj`. It is a square in `Fp` exactly if `a` has a root. Then `(a + s)² = a * t`, so with a `k` for
    -- which `t * k² = 1`, the root is `(a + s) * k`. If `t` is no square, then `t * k² = -1` for the `k` here, and the root is `(a + s) * k * i`.
    let s ← sqrt? (a.re * a.re + a.im * a.im)
    let s := if a.re + s == 0 then -s else s
    let t := 2 • (a.re + s)
    let b := (Fp2.mk (a.re + s) a.im).scale (t.pow ((p - 3) / 4))
    return if b.square.re == a.re && b.square.im == a.im then b else ⟨-b.im, b.re⟩

end Fp2

/-! ## Fp12 -/

/-- A polynomial in `w` with coefficients in `Fp2`, where `w⁶ = ξ`. -/
structure Fp12 where
  (c0 c1 c2 c3 c4 c5 : Fp2)
  deriving Inhabited

namespace Fp12
open Fp2 (timesξ)

instance : OfNat Fp12 1 := ⟨⟨1, 0, 0, 0, 0, 0⟩⟩

protected def beq (a b : Fp12) : Bool := a.c0 == b.c0 && a.c1 == b.c1 && a.c2 == b.c2 && a.c3 == b.c3 && a.c4 == b.c4 && a.c5 == b.c5

instance : BEq Fp12 := ⟨Fp12.beq⟩

protected def mul : Fp12 → Fp12 → Fp12
  | ⟨a0, a1, a2, a3, a4, a5⟩, ⟨b0, b1, b2, b3, b4, b5⟩ => ⟨
    reduce (a0 ⊗ b0 + timesξ (a1 ⊗ b5 + a2 ⊗ b4 + a3 ⊗ b3 + a4 ⊗ b2 + a5 ⊗ b1)),
    reduce (a0 ⊗ b1 + a1 ⊗ b0 + timesξ (a2 ⊗ b5 + a3 ⊗ b4 + a4 ⊗ b3 + a5 ⊗ b2)),
    reduce (a0 ⊗ b2 + a1 ⊗ b1 + a2 ⊗ b0 + timesξ (a3 ⊗ b5 + a4 ⊗ b4 + a5 ⊗ b3)),
    reduce (a0 ⊗ b3 + a1 ⊗ b2 + a2 ⊗ b1 + a3 ⊗ b0 + timesξ (a4 ⊗ b5 + a5 ⊗ b4)),
    reduce (a0 ⊗ b4 + a1 ⊗ b3 + a2 ⊗ b2 + a3 ⊗ b1 + a4 ⊗ b0 + timesξ (a5 ⊗ b5)),
    reduce (a0 ⊗ b5 + a1 ⊗ b4 + a2 ⊗ b3 + a3 ⊗ b2 + a4 ⊗ b1 + a5 ⊗ b0)⟩

instance : Mul Fp12 := ⟨Fp12.mul⟩

/-- `a * a`. -/
def square : Fp12 → Fp12
  | ⟨a0, a1, a2, a3, a4, a5⟩ => ⟨
    reduce (a0.square + timesξ (2 • (a1 ⊗ a5 + a2 ⊗ a4) + a3.square)),
    reduce (2 • (a0 ⊗ a1 + timesξ (a2 ⊗ a5 + a3 ⊗ a4))),
    reduce (2 • (a0 ⊗ a2) + a1.square + timesξ (2 • (a3 ⊗ a5) + a4.square)),
    reduce (2 • (a0 ⊗ a3 + a1 ⊗ a2 + timesξ (a4 ⊗ a5))),
    reduce (2 • (a0 ⊗ a4 + a1 ⊗ a3) + a2.square + timesξ a5.square),
    reduce (2 • (a0 ⊗ a5 + a1 ⊗ a4 + a2 ⊗ a3))⟩

/-- The product with `b0 + b2 * w² + b3 * w³`. -/
def mulSparse (a : Fp12) (b0 b2 b3 : Fp2) : Fp12 :=
  let ⟨a0, a1, a2, a3, a4, a5⟩ := a
  ⟨reduce (a0 ⊗ b0 + timesξ (a4 ⊗ b2 + a3 ⊗ b3)),
    reduce (a1 ⊗ b0 + timesξ (a5 ⊗ b2 + a4 ⊗ b3)),
    reduce (a2 ⊗ b0 + a0 ⊗ b2 + timesξ (a5 ⊗ b3)),
    reduce (a3 ⊗ b0 + a1 ⊗ b2 + a0 ⊗ b3),
    reduce (a4 ⊗ b0 + a2 ⊗ b2 + a1 ⊗ b3),
    reduce (a5 ⊗ b0 + a3 ⊗ b2 + a2 ⊗ b3)⟩

/-- `a ^ (p ^ 6)`, for which `w` becomes `-w`. -/
def conj (a : Fp12) : Fp12 := ⟨a.c0, -a.c1, a.c2, -a.c3, a.c4, -a.c5⟩

/-- `ξ ^ ((p - 1) / 6)`. This is the short way to it, since `ξ² = 2 * i`. -/
def γ : Fp2 := let g := Fp.pow 2 ((p - 7) / 12); ⟨g, -g⟩

/-- `a ^ p`, for which `w` becomes `γ * w`, and the coefficients their conjugates. -/
def frobenius (a : Fp12) : Fp12 :=
  let γ2 := γ * γ
  let γ3 := γ2 * γ
  ⟨a.c0.conj, a.c1.conj * γ, a.c2.conj * γ2, a.c3.conj * γ3, a.c4.conj * (γ2 * γ2), a.c5.conj * (γ2 * γ3)⟩

def inverse (a : Fp12) : Fp12 :=
  -- In the product of `a` and its conjugate there are only even powers of `w`. So it's a cubic polynomial in `w²`, which has this inverse.
  let ⟨n0, _, n1, _, n2, _⟩ := a * a.conj
  let t0 := reduce (n0.square - timesξ (n1 ⊗ n2))
  let t1 := reduce (timesξ n2.square - n0 ⊗ n1)
  let t2 := reduce (n1.square - n0 ⊗ n2)
  let i := Field.inverse (n0 * t0 + timesξ (n2 * t1 + n1 * t2))
  a.conj * ⟨t0 * i, 0, t1 * i, 0, t2 * i, 0⟩

/-- `a * a`, if `a ^ (p⁴ - p² + 1) = 1`. In "Faster squaring in the cyclotomic subgroup of sixth degree extensions", Granger and Scott show
that then the coefficients of the square depend on fewer products. -/
def cyclotomicSquare : Fp12 → Fp12
  | ⟨a0, a1, a2, a3, a4, a5⟩ => ⟨
    reduce (3 • (a0.square + timesξ a3.square) - 2 • a0),
    reduce (6 • timesξ (a2 ⊗ a5) + 2 • a1),
    reduce (3 • (a1.square + timesξ a4.square) - 2 • a2),
    reduce (6 • (a0 ⊗ a3) + 2 • a3),
    reduce (3 • (a2.square + timesξ a5.square) - 2 • a4),
    reduce (6 • (a1 ⊗ a4) + 2 • a5)⟩

end Fp12
end IC.Bls12381

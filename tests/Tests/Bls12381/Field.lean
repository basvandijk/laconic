/-
The fields of the signatures of subnets: what has to hold for all of their elements, tried with random ones.
-/
import Tests.Bls12381.Basic

namespace Tests.Bls12381
open IC.Bls12381

/-- What holds in every field. -/
def field (F : Type) [Field F] [Random F] [Inhabited F] : Gen (Option String) := do
  let a : F ← Random.any
  let b : F ← Random.any
  let c : F ← Random.any
  unless a + b == b + a && (a + b) + c == a + (b + c) && a - b == a + -b && a - a == 0 && 3 • a == a + a + a do return "a sum"
  unless a * b == b * a && (a * b) * c == a * (b * c) && (a + b) * c == a * c + b * c && a * 1 == a && a * 0 == 0 do return "a product"
  unless reduce (a ⊗ b + c) == a * b + c && reduce a == a do return "a product without its remainder"
  if a == b || a == a + 1 then return "different elements that are equal"
  unless a * inverse a == 1 do return "an inverse"
  let root := sqrt? (a * a)
  unless root == some a || root == some (-a) do return "the root of a square"
  if let some root := sqrt? b then unless root * root == b do return "a root"
  return none

#guard inverse (0 : Fp) == 0 && sqrt? (0 : Fp) == some 0 && sqrt? (Field.ofNat p : Fp) == some 0
#guard inverse (0 : Fp2) == 0 && sqrt? (0 : Fp2) == some 0 && sqrt? (Field.ofNat p : Fp2) == some 0

/-! ## Fp -/

def fp : Gen (Option String) := do
  if let some wrong ← field Fp then return wrong
  let a : Fp ← Random.any
  -- -1 is no square, so one of the two is.
  unless (sqrt? a).isSome != (sqrt? (-a)).isSome do return "neither a nor -a is a square, or both are"
  unless (sqrt? a).isSome == (a.pow ((p - 1) / 2) == 1) do return "Euler's criterion for squares"
  unless Curve.isLarger a != Curve.isLarger (-a) && Curve.isLarger a == (a.toNat > (-a).toNat) do return "the larger one of a and -a"
  unless a.toNat < p && (Fp.mk a.toNat) == a && a == ⟨a.int + 5 * p⟩ && a == ⟨a.int - 5 * p⟩ do return "a remainder"
  return none

#guard !Curve.isLarger (1 : Fp) && Curve.isLarger (-1 : Fp) && !Curve.isLarger (0 : Fp)
#guard !Curve.isLarger (Fp.mk ((p - 1) / 2)) && Curve.isLarger (Fp.mk ((p + 1) / 2))

/-! ## Fp2 -/

private def ξ : Fp2 := (1 : Fp2).timesξ
private def i : Fp2 := ⟨0, 1⟩
#guard i * i == -1 && ξ == 1 + i

def fp2 : Gen (Option String) := do
  if let some wrong ← field Fp2 then return wrong
  let a : Fp2 ← Random.any
  let b : Fp ← Random.any
  unless a.timesξ == a * ξ do return "a product with ξ"
  unless reduce a.square == a * a do return "a square"
  unless a.scale b == a * ⟨b, 0⟩ do return "a product with a number of Fp"
  unless a.conj == ladder p (fun b => b * b) (· * a) a do return "the conjugate, which is the power p"
  -- ξ is no square, so one of the two is.
  unless (sqrt? a).isSome != (sqrt? (a * ξ)).isSome do return "neither a nor a * ξ is a square, or both are"
  unless Curve.isLarger a != Curve.isLarger (-a) && Curve.isLarger a == Curve.isLarger a.im do return "the larger one of a and -a"
  -- In these cases the formula for roots could divide by zero.
  let real : Fp2 := ⟨b, 0⟩
  let imaginary : Fp2 := ⟨0, b⟩
  unless (sqrt? real).any fun root => root * root == real do return "the root of a number of Fp, which always has one"
  unless (sqrt? imaginary).all fun root => root * root == imaginary do return "the root of a multiple of i"
  unless (sqrt? (imaginary * imaginary)).any fun root => root == imaginary || root == -imaginary do return "the root of the square of a multiple of i"
  unless Curve.isLarger real == Curve.isLarger b do return "the larger one of two without i"
  return none

/-! ## Fp12 -/

private def w : Fp12 := ⟨0, 1, 0, 0, 0, 0⟩
private def power (a : Fp12) (n : Nat) : Fp12 := ladder n (fun b => b * b) (· * a) a
private def add (a b : Fp12) : Fp12 := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4, a.c5 + b.c5⟩
#guard power w 6 == ⟨ξ, 0, 0, 0, 0, 0⟩
#guard Fp12.γ == ladder ((p - 1) / 6) (fun b => b * b) (· * ξ) ξ

def fp12 : Gen (Option String) := do
  let a : Fp12 ← Random.any
  let b : Fp12 ← Random.any
  let c : Fp12 ← Random.any
  unless a * b == b * a && (a * b) * c == a * (b * c) && a * 1 == a && !(a * b == a) do return "a product"
  let coefficients := [a.c4, a.c3, a.c2, a.c1, a.c0].map fun c => (⟨c, 0, 0, 0, 0, 0⟩ : Fp12)
  unless coefficients.foldl (fun b c => add (b * w) c) ⟨a.c5, 0, 0, 0, 0, 0⟩ == a do return "a polynomial in w"
  unless a * add b c == add (a * b) (a * c) do return "a product with a sum"
  unless a.square == a * a do return "a square"
  unless a.mulSparse b.c0 b.c2 b.c3 == a * ⟨b.c0, 0, b.c2, b.c3, 0, 0⟩ do return "a product with a sparse one"
  unless a * a.inverse == 1 do return "an inverse"
  unless a.frobenius == power a p do return "the power p"
  unless a.conj == a.frobenius.frobenius.frobenius.frobenius.frobenius.frobenius do return "the power p ^ 6"
  let d := a.conj * a.inverse
  let d := d.frobenius.frobenius * d
  unless d.cyclotomicSquare == d * d && d.conj == d.inverse do return "a square in the cyclotomic subgroup"
  return none

end Tests.Bls12381

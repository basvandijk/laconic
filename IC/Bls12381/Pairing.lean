import IC.Bls12381.Curve

/-!
The pairing of `G1` and `G2`: for points `P` and `Q` of these groups, a number `e(P, Q)` of `Fp12` with `e(m * P, n * Q) = e(P, Q) ^ (m * n)`.
-/

namespace IC.Bls12381
open Curve

/-! ## Lines -/

/-- A line. The point `(x, y)` of `G2` stands for `(x / w², y / w³)`, which is on the same curve as `G1`, but over `Fp12`. There the line is where
`a * z + b * x * w² + c * y * w³` is zero. -/
structure Line where
  (a b c : Fp2)
  deriving Inhabited

/-- The tangent of the curve at a point. -/
def G2.tangent (P : G2) : Line :=
  ⟨reduce (P.y.square - 3 • Curve.timesB P.z.square), -(3 • P.x * P.x), 2 • P.y * P.z⟩

/-- The line through two different points. -/
def G2.chord (P Q : G2) : Line :=
  let s := reduce (P.y ⊗ Q.z - Q.y ⊗ P.z)
  let t := reduce (P.x ⊗ Q.z - Q.x ⊗ P.z)
  ⟨reduce (s ⊗ Q.x - t ⊗ Q.y), -s * Q.z, t * Q.z⟩

/-- The lines that Miller's algorithm needs for a point, which must not be infinity: those with which `seed * Q` is calculated. -/
def G2.lines (Q : G2) : Array Line :=
  (ladder seed (fun (T, lines) => (T.double, lines.push (tangent T))) (fun (T, lines) => (T + Q, lines.push (chord T Q))) (Q, #[])).2

/-! ## The pairing -/

/-- Miller's algorithm, for several pairs at once: the product of what it gives for each. A pair is a point of `G1`, and the lines of one of `G2`. -/
def miller (pairs : List (G1 × Array Line)) : Fp12 :=
  let step (f : Fp12) (i : Nat) := pairs.foldl (init := f) fun f (P, lines) =>
    let line := lines[i]!
    f.mulSparse (line.a.scale P.z) (line.b.scale P.x) (line.c.scale P.y)
  (ladder seed (fun (f, i) => (step f.square i, i + 1)) (fun (f, i) => (step f i, i + 1)) (1, 0)).1.conj

/-- The power `3 * (p¹² - 1) / r`. The usual pairing has it without the 3, but this one takes less time, and is as good. -/
def finalExponentiation (f : Fp12) : Fp12 :=
  -- First to the power `(p⁶ - 1) * (p² + 1)`. After that, the conjugate is the inverse.
  let f := f.conj * f.inverse
  let f := f.frobenius.frobenius * f
  -- What is left is `3 * (p⁴ - p² + 1) / r = (seed + 1)² * (p - seed) * (seed² + p² - 1) + 3`.
  let pow (f : Fp12) := ladder seed Fp12.cyclotomicSquare (· * f) f
  let a := pow f * f
  let a := pow a * a
  let a := a.frobenius * (pow a).conj
  let a := pow (pow a) * a.frobenius.frobenius * a.conj
  a * f.cyclotomicSquare * f

example : 3 * (p ^ 4 - p ^ 2 + 1) = ((seed + 1) ^ 2 * (p - seed) * (seed ^ 2 + p ^ 2 - 1) + 3) * r := by decide

/-- The product of the pairings of all pairs. -/
def pairing (pairs : List (G1 × Array Line)) : Fp12 := finalExponentiation (miller pairs)

end IC.Bls12381

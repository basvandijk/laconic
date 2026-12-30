/-
From messages to points of the group: the vectors of RFC 9380, and what has to hold for the map between the two curves.
-/
import Tests.Bls12381.Curve
import Tests.Bls12381.Rfc9380

namespace Tests.Bls12381
open IC IC.Curve IC.Bls12381 Signatures

/-! ## The vectors of the RFC -/

/-- The affine coordinates of a point, for comparing them with those of the RFC. -/
private def coordinates (P : G1) : Option (Nat × Nat) := P.affine?.map fun (x, y) => (x.toNat, y.toNat)

/-- The point of the curve for a number, before the cofactor is cleared. -/
private def pointFor (u : Nat) : G1 := let (x, y) := Isogeny.map ⟨u⟩; Isogeny.isogeny x y

#guard Rfc9380.expanded.length == 10 && Rfc9380.expanded.all fun (message, size, result) =>
  expandMessage message.toUTF8 "QUUX-V01-CS02-with-expander-SHA256-128".toUTF8 size == result
#guard Rfc9380.randomOracle.length == 5 && Rfc9380.randomOracle.all fun v =>
  let domain := "QUUX-V01-CS02-with-BLS12381G1_XMD:SHA-256_SSWU_RO_".toUTF8
  let bytes := expandMessage v.message.toUTF8 domain 128
  v.u == [number bytes 0 64 % p, number bytes 64 128 % p] && v.Q.map some == v.u.map (coordinates <| pointFor ·) &&
    coordinates (hashToG1 v.message.toUTF8 domain) == some v.P
#guard Rfc9380.nonUniform.length == 5 && Rfc9380.nonUniform.all fun v =>
  let u := number (expandMessage v.message.toUTF8 "QUUX-V01-CS02-with-BLS12381G1_XMD:SHA-256_SSWU_NU_".toUTF8 64) 0 64 % p
  v.u == [u] && v.Q.map some == [coordinates (pointFor u)] && coordinates ((pointFor u).mul (seed + 1)) == some v.P

/-! ## The other curve -/

private def isOnOtherCurve : Fp × Fp → Bool | (x, y) => y * y == (x * x + Isogeny.a) * x + Isogeny.b

/-- The sum of two points of the other curve that have different x-coordinates. -/
private def add : Fp × Fp → Fp × Fp → Fp × Fp
  | (x1, y1), (x2, y2) => let s := (y2 - y1) * inverse (x2 - x1); let x := s * s - x1 - x2; (x, s * (x1 - x) - y1)

private def toCurve : Fp × Fp → G1 | (x, y) => Isogeny.isogeny x y

/-- The value for `x` of one of the four polynomials in the RFC that make up the isogeny. -/
private def polynomial (i : Nat) (x : Fp) : Fp := Rfc9380.isogeny[i]!.foldr (fun c sum => sum * x + Field.ofNat c) 0

def isogeny : Gen (Option String) := do
  let P := Isogeny.map (← Random.any)
  let Q := Isogeny.map (← Random.any)
  unless isOnOtherCurve P && isOnOtherCurve (add P Q) do return "a point of the other curve"
  unless isOnCurve (toCurve P) && !(toCurve P == .infinity) do return "a point of the curve"
  unless toCurve (add P Q) == toCurve P + toCurve Q do return "the image of a sum"
  let (x, y) := P
  unless toCurve P == ⟨polynomial 0 x * inverse (polynomial 1 x), y * polynomial 2 x * inverse (polynomial 3 x), 1⟩ do return "the isogeny of the RFC"
  return none

-- The points that become infinity: five pairs of them.
#guard Isogeny.kernel.length == 5 && Isogeny.kernel.all fun (x, _, _) => (Isogeny.y? x).any fun y =>
  toCurve (x, y) == .infinity && toCurve (x, -y) == .infinity && polynomial 1 x == 0

-- The numbers for which the formula would divide by zero: zero itself, and the roots of `-1 / 11` if there are any.
#guard ([0, ⟨p⟩] ++ match sqrt? (-inverse (11 : Fp)) with | some u => [u, -u] | none => []).all fun u =>
  let (x, y) := Isogeny.map u
  isOnOtherCurve (x, y) && x == Isogeny.b * inverse (11 • Isogeny.a) && y.toNat % 2 == u.toNat % 2

end Tests.Bls12381

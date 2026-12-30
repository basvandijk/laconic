import IC.Curve.Field

/-!
Points of the curves `y² = x³ + a * x + b`. Those of BLS12-381, secp256k1 and secp256r1 are like this.
-/

namespace IC

/-- The curve `y² = x³ + a * x + b` over the field `F`. It has to have an odd number of points. -/
class Curve (F : Type) extends Curve.Field F where
  /-- `none` stands for zero, which it is for most of these curves. -/
  a : Option F := none
  /-- The product with `b`, as it comes. -/
  timesB : F → F
  /-- What an encoding has instead of `y`: one bit, which tells it from `-y`. -/
  sign : F → Bool

namespace Curve

/-- A point in projective coordinates: it is at `(x / z, y / z)`. For the neutral element, which is at infinity, `z` is zero. -/
structure Point (F : Type) where
  (x y z : F)
  deriving Inhabited

namespace Point
variable [Curve F]

def infinity : Point F := ⟨0, 1, 0⟩

/-- The sum with `a * x`. -/
@[inline] private def plusA (sum x : F) : F := match (Curve.a : Option F) with | some a => sum + a ⊗ x | none => sum

@[specialize] instance : BEq (Point F) := ⟨fun P Q => P.x * Q.z == Q.x * P.z && P.y * Q.z == Q.y * P.z⟩
@[always_inline] instance : Neg (Point F) := ⟨fun P => ⟨P.x, -P.y, P.z⟩⟩

/-- The formulas of Renes, Costello and Batina ("Complete addition formulas for prime order elliptic curves"). They are right for all points of
a curve with an odd number of them, also for equal ones and for the one at infinity. -/
@[specialize] def add (P Q : Point F) : Point F :=
  let xx := P.x * Q.x
  let yy := P.y * Q.y
  let zz := P.z * Q.z
  let xy := reduce (P.x ⊗ Q.y + P.y ⊗ Q.x)
  let xz := reduce (P.x ⊗ Q.z + P.z ⊗ Q.x)
  let yz := reduce (P.y ⊗ Q.z + P.z ⊗ Q.y)
  let u := plusA (3 • timesB zz) xz
  let v := plusA (3 • xx) zz
  let w := plusA (3 • timesB xz) (xx - plusA 0 zz)
  ⟨reduce (xy ⊗ (yy - u) - yz ⊗ w), reduce ((yy + u) ⊗ (yy - u) + v ⊗ w), reduce (yz ⊗ (yy + u) + v ⊗ xy)⟩

@[always_inline] instance : Add (Point F) := ⟨add⟩

/-- `P + P`. If `a` is zero, there is a shorter way to it than `add`. -/
@[specialize] def double (P : Point F) : Point F :=
  if (Curve.a : Option F).isSome then add P P else
  let yy := P.y * P.y
  let zz := 3 • timesB (P.z * P.z)
  let yy8 := 8 • yy
  let d := yy - 3 • zz
  ⟨2 • (P.x * P.y) * d, reduce (d ⊗ (yy + zz) + yy8 ⊗ zz), yy8 * (P.y * P.z)⟩

/-- `n` times a point. How long this takes depends on `n`, so it must not be a secret. -/
@[specialize] def mul (n : Nat) (P : Point F) : Point F := if n == 0 then infinity else ladder n double (· + P) P

/-- The coordinates `(x / z, y / z)`. The point at infinity has none. -/
@[specialize] def affine? (P : Point F) : Option (F × F) := if P.z == 0 then none else let i := inverse P.z; some (P.x * i, P.y * i)

/-- The point with this `x`, and with the `y` that has this sign. -/
@[specialize] def ofX? (x : F) (sign : Bool) : Option (Point F) := do
  let y ← sqrt? (plusA (x * x * x + timesB 1) x)
  return ⟨x, if Curve.sign y == sign then y else -y, 1⟩

end Point
end Curve
end IC

import IC.Bls12381.Field

/-!
The curves of BLS12-381, and in them the groups `G1` and `G2`, which have `r` elements each. The curves have more points than these, so what
comes from others has to be checked (`decompress?`).
-/

namespace IC.Bls12381

/-! ## Points -/

/-- The curve `y² = x³ + b` over the field `F`. -/
class Curve (F : Type) extends Field F where
  /-- The product with `b`, as it comes. -/
  timesB : F → F
  /-- Whether `a` is the larger one of `a` and `-a`, by which their encodings differ. -/
  isLarger : F → Bool

export Curve (timesB)

/-- A point in projective coordinates: it is at `(x / z, y / z)`. For the neutral element, which is at infinity, `z` is zero. -/
structure Point (F : Type) where
  (x y z : F)
  deriving Inhabited

namespace Point
variable [Curve F]

def infinity : Point F := ⟨0, 1, 0⟩

@[specialize] instance : BEq (Point F) := ⟨fun P Q => P.x * Q.z == Q.x * P.z && P.y * Q.z == Q.y * P.z⟩
@[always_inline] instance : Neg (Point F) := ⟨fun P => ⟨P.x, -P.y, P.z⟩⟩

/-- The formulas of Renes, Costello and Batina ("Complete addition formulas for prime order elliptic curves"). They are right for all points of
a curve with an odd number of them, also for equal ones and for the one at infinity, and both curves are like that. -/
@[specialize] def add (P Q : Point F) : Point F :=
  let xx := 3 • (P.x * Q.x)
  let yy := P.y * Q.y
  let zz := 3 • timesB (P.z * Q.z)
  let xy := reduce (P.x ⊗ Q.y + P.y ⊗ Q.x)
  let xz := reduce (P.x ⊗ Q.z + P.z ⊗ Q.x)
  let yz := reduce (P.y ⊗ Q.z + P.z ⊗ Q.y)
  let bxz := 3 • timesB xz
  ⟨reduce (xy ⊗ (yy - zz) - yz ⊗ bxz), reduce ((yy + zz) ⊗ (yy - zz) + xx ⊗ bxz), reduce (yz ⊗ (yy + zz) + xx ⊗ xy)⟩

@[always_inline] instance : Add (Point F) := ⟨add⟩

/-- `P + P`. -/
@[specialize] def double (P : Point F) : Point F :=
  let yy := P.y * P.y
  let zz := 3 • timesB (P.z * P.z)
  let yy8 := 8 • yy
  let d := yy - 3 • zz
  ⟨2 • (P.x * P.y) * d, reduce (d ⊗ (yy + zz) + yy8 ⊗ zz), yy8 * (P.y * P.z)⟩

/-- `n` times a point. How long this takes depends on `n`, so it must not be a secret. -/
@[specialize] def mul (n : Nat) (P : Point F) : Point F := if n == 0 then infinity else ladder n double (· + P) P

/-- The coordinates `x` and `y` themselves. -/
@[specialize] def affine? (P : Point F) : Option (F × F) := if P.z == 0 then none else let i := inverse P.z; some (P.x * i, P.y * i)

/-- The point with this `x`, and with the larger or the smaller `y`. -/
@[specialize] def ofX? (x : F) (larger : Bool) : Option (Point F) := do
  let y ← sqrt? (x * x * x + timesB 1)
  return ⟨x, if Curve.isLarger y == larger then y else -y, 1⟩

end Point

/-! ## Encodings -/

/-- The number that the bytes from `start` to `stop` are, the highest first. -/
def number (bytes : ByteArray) (start stop : Nat) : Nat := bytes.foldl (fun n byte => n <<< 8 ||| byte.toNat) 0 start stop

/-- A number of `size` bytes, the highest first. -/
def numberBytes (n size : Nat) : ByteArray := ⟨Array.ofFn fun i : Fin size => (n >>> (8 * (size - 1 - i))).toUInt8⟩

def Fp.ofNat? (n : Nat) : Option Fp := if n < p then some ⟨n⟩ else none

/-- The first three bits of an encoded point: whether it is compressed, which it has to be, whether it is infinity, which is refused here, and
whether `y` is the larger one of two. -/
def larger? (flags : Nat) : Option Bool := if flags == 0b100 then some false else if flags == 0b101 then some true else none

/-! ## G1 -/

abbrev G1 := Point Fp

/-- `y² = x³ + 4`. -/
@[always_inline] instance : Curve Fp where
  timesB a := 4 • a
  isLarger a := p < 2 * a.toNat

namespace G1

def generator : G1 where
  x := 0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb
  y := 0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1
  z := 1

/-- `β³ = 1`, but `β` is not 1. -/
def β : Fp := Fp.pow 2 ((p - 1) / 3)

/-- Whether a point of the curve is in the group. It is if `(β * x, y)` is `-seed²` times `(x, y)`: call this map `φ`, then `φ² + φ + 1 = 0`,
hence `(seed⁴ - seed² + 1) * P = r * P = 0`. In the group the map is such a multiple. -/
def isMember (P : G1) : Bool := Point.mk (β * P.x) P.y P.z == -((P.mul seed).mul seed)

/-- A point of the group from its 48 bytes, but not infinity. -/
def decompress? (bytes : ByteArray) : Option G1 := do
  guard (bytes.size == 48)
  let n := number bytes 0 48
  let P : G1 ← Point.ofX? (← Fp.ofNat? (n % 2 ^ 381)) (← larger? (n >>> 381))
  if P.isMember then some P else none

end G1

/-! ## G2 -/

abbrev G2 := Point Fp2

/-- `y² = x³ + 4 * ξ`. -/
@[always_inline] instance : Curve Fp2 where
  timesB a := 4 • a.timesξ
  isLarger a := if a.im == 0 then Curve.isLarger a.re else Curve.isLarger a.im

namespace G2

def generator : G2 where
  x := ⟨0x024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8,
    0x13e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e⟩
  y := ⟨0x0ce5d527727d6e118cc9cdc6da2e351aadfd9baa8cbdd3a76d429a695160d12c923ac9cc3baca289e193548608b82801,
    0x0606c4a02ea734cc32acd2b02bc28b99cb3e287e85a763af267492ab572e99ab3f370d275cec1da1aaa9075ff05f79be⟩
  z := 1

/-- `(x, y) ↦ (x ^ p, y ^ p)` on the curve over `Fp12` where `(x / w², y / w³)` stands for the point `(x, y)` of this curve. -/
def ψ (P : G2) : G2 := ⟨P.x.conj * inverse (Fp12.γ * Fp12.γ), P.y.conj * inverse (Fp12.γ * Fp12.γ * Fp12.γ), P.z.conj⟩

/-- Whether a point of the curve is in the group. It is if `ψ P = -seed * P`: since `ψ² - (1 - seed) * ψ + p = 0`, it follows that
`(p + seed) * P = 0`. The common divisor of `p + seed` and the number of points of the curve is `r`. In the group `ψ` is such a multiple. -/
def isMember (P : G2) : Bool := P.ψ == -P.mul seed

/-- A point of the group from its 96 bytes, but not infinity. -/
def decompress? (bytes : ByteArray) : Option G2 := do
  guard (bytes.size == 96)
  let im := number bytes 0 48
  let P : G2 ← Point.ofX? ⟨← Fp.ofNat? (number bytes 48 96), ← Fp.ofNat? (im % 2 ^ 381)⟩ (← larger? (im >>> 381))
  if P.isMember then some P else none

end G2
end IC.Bls12381

import IC.Bls12381.Field
import IC.Curve.Point

/-!
The curves of BLS12-381, and in them the groups `G1` and `G2`, which have `r` elements each. The curves have more points than these, so what
comes from others has to be checked (`decompress?`).
-/

namespace IC.Bls12381
open Curve

/-- The sign of `y` from the first three bits of an encoded point. They say whether it is compressed, which it has to be, whether it is infinity, which
is refused here, and whether `y` is the larger one of two. -/
def signOf? (flags : Nat) : Option Bool := if flags == 0b100 then some false else if flags == 0b101 then some true else none

/-! ## G1 -/

abbrev G1 := Point Fp

/-- `y² = x³ + 4`. -/
@[always_inline] instance : Curve Fp where
  timesB a := 4 • a
  sign a := p < 2 * a.toNat

namespace G1

def generator : G1 where
  x := 0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb
  y := 0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1
  z := 1

/-- `β³ = 1`, but `β` is not 1. -/
def β : Fp := Residue.pow 2 ((p - 1) / 3)

/-- Whether a point of the curve is in the group. It is if `(β * x, y)` is `-seed²` times `(x, y)`: call this map `φ`, then `φ² + φ + 1 = 0`,
hence `(seed⁴ - seed² + 1) * P = r * P = 0`. In the group the map is such a multiple. -/
def isMember (P : G1) : Bool := Point.mk (β * P.x) P.y P.z == -((P.mul seed).mul seed)

/-- A point of the group from its 48 bytes, but not infinity. -/
def decompress? (bytes : ByteArray) : Option G1 := do
  guard (bytes.size == 48)
  let n := number bytes 0 48
  let P : G1 ← Point.ofX? (← Residue.ofNat? (n % 2 ^ 381)) (← signOf? (n >>> 381))
  if P.isMember then some P else none

end G1

/-! ## G2 -/

abbrev G2 := Point Fp2

/-- `y² = x³ + 4 * ξ`. -/
@[always_inline] instance : Curve Fp2 where
  timesB a := 4 • a.timesξ
  sign a := if a.im == 0 then sign a.re else sign a.im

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
  let P : G2 ← Point.ofX? ⟨← Residue.ofNat? (number bytes 48 96), ← Residue.ofNat? (im % 2 ^ 381)⟩ (← signOf? (im >>> 381))
  if P.isMember then some P else none

end G2
end IC.Bls12381

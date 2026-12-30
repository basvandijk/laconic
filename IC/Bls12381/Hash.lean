import IC.Bls12381.Curve
import IC.Sha256

/-!
From messages to points of `G1`, as RFC 9380 ("Hashing to Elliptic Curves") defines it for the suite `BLS12381G1_XMD:SHA-256_SSWU_RO_`.
-/

namespace IC.Bls12381
open Curve

/-- `expand_message_xmd` of the RFC with SHA-256: `size` bytes that look random. The domain has at most 255 bytes. -/
def expandMessage (message domain : ByteArray) (size : Nat) : ByteArray := Id.run do
  let domain := domain.push domain.size.toUInt8
  let first := sha256 (Sha256.zeros ++ message ++ ⟨#[(size >>> 8).toUInt8, size.toUInt8, 0]⟩ ++ domain)
  let mut last : ByteArray := ⟨.replicate 32 0⟩
  let mut result := .empty
  for i in [1 : (size + 31) / 32 + 1] do
    last := sha256 ((ByteArray.mk (first.data.zipWith (· ^^^ ·) last.data)).push i.toUInt8 ++ domain)
    result := result ++ last
  return result.extract 0 size

namespace Isogeny

/-! ## The other curve

Numbers are first mapped to points of a curve `y² = x³ + a * x + b` for which there is a simple map, and from there to that of `G1`. -/

def a : Fp := 0x144698a3b8e9433d693a02c96d4982b0ea985383ee66a8d8e8981aefd881ac98936f8da0e0f97f5cf428082d584c1d
def b : Fp := 0x12e2908d11688030018b12e8753eee3b2016c1f0f24f4070a0b9c14fcef35ef55a23215a316ceaa5d1cc48e98e172be0

/-- The y-coordinate of a point with this x-coordinate, if there is one. -/
def y? (x : Fp) : Option Fp := sqrt? ((x * x + a) * x + b)

/-- A point of that curve for any number: `map_to_curve_simple_swu` of the RFC, with its `Z = 11`. -/
def map (u : Fp) : Fp × Fp :=
  let t := 11 • u * u
  let d := t * t + t
  let x := -b * inverse a * (if d == 0 then -inverse 11 else 1 + inverse d)
  -- If there is no point with this x-coordinate, then there is one with the other.
  let (x, y) := match y? x with
    | some y => (x, y)
    | none => (t * x, (y? (t * x)).getD 0)
  (x, if y.toNat % 2 == u.toNat % 2 then y else -y)

/-- Five points of order 11, which with their negatives and infinity are the ones that `isogeny` maps to infinity. For each there is
its x-coordinate `q`, and the numbers `2 * (3 * q² + a)` and `4 * (q³ + a * q + b)`. -/
def kernel : List (Fp × Fp × Fp) := [
    0x10ef325dd1e98bdf0d97a4c6b7f968ed7f31f2fbff088acb39d5319cfc261ea18773405f325612742f0c5d90634bcf4,
    0x1665a9c648e78314490a94f654d9b1039ab85847223bfaed9aa54f0f07736d122d1ceca1ac0e9123e753fde16e97c3d7,
    0x105249b4cac630ce5aa18e6c1189a18c82019b4e12e491fbac012c259ca3a67f638560b8bb416af02a4724385ed0fc8e,
    0x140d41735b10ce710727cd9356905701a2b866b803baa468948b7f423ddcc560c9a8f1cd5f8ed4297c37464fb8bfe4a7,
    0x0d7f2d0d03ae035321eed4c1479d13251abf0e9a96479623eb5380b575e319851fb5e5a8b43b9c1a46880f54bf2b2f7c
  ].map fun q => (q, 2 • (3 • q * q + a), 4 • ((q * q + a) * q + b))

/-- The map to the curve of `G1`. Appendix E.2 of the RFC has 53 coefficients for it. But such a map follows from its kernel, by the formulas
of Vélu: `x` becomes `x + ∑ (t / (x - q) + u / (x - q)²)`, and `y` becomes `y * (1 - ∑ (t / (x - q)² + 2 * u / (x - q)³))`, where the sums are
over the points `(q, t, u)` of `kernel`. The one of the RFC then divides the coordinates by 11² and 11³. -/
def isogeny (x y : Fp) : G1 :=
  let product (qs : List (Fp × Fp × Fp)) : Fp := qs.foldl (fun h (q, _) => h * (x - q)) 1
  -- This is the common denominator, or a root of it.
  let h := product kernel
  let (x', d) := kernel.foldl (init := (x * h * h, h * h * h)) fun (x', d) (q, t, u) =>
    let m := product (kernel.filter (·.1 != q))
    (x' + m * (t * h + u * m), d - m * m * (t * h + 2 • u * m))
  ⟨11 • x' * h, y * d, 1331 • h * h * h⟩

end Isogeny

/-- The point of `G1` for a message. The domain keeps apart the messages of different protocols. -/
def hashToG1 (message domain : ByteArray) : G1 :=
  let bytes := expandMessage message domain 128
  let point (start : Nat) : G1 := let (x, y) := Isogeny.map ⟨number bytes start (start + 64) % p⟩; Isogeny.isogeny x y
  (point 0 + point 64).mul (seed + 1)

end IC.Bls12381

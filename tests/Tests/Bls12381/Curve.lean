/-
The curves of the signatures of subnets, and the groups in them: laws, tried with random points, and encodings.
-/
import Tests.Bls12381.Basic

namespace Tests.Bls12381
open IC IC.Bls12381

/-- A group with the curve that it is in. -/
structure Group (F : Type) [Curve F] where
  generator : Point F
  isMember : Point F → Bool
  /-- How many points the curve has, divided by `r`. -/
  cofactor : Nat
  /-- Small prime divisors of the cofactor. -/
  divisors : List Nat
  compress : Point F → ByteArray
  decompress? : ByteArray → Option (Point F)

def g1 : Group Fp where
  generator := G1.generator
  isMember := G1.isMember
  cofactor := (seed + 1) ^ 2 / 3
  divisors := [3, 11, 10177, 859267, 52437899]
  compress := compressG1
  decompress? := G1.decompress?

def g2 : Group Fp2 where
  generator := G2.generator
  isMember := G2.isMember
  cofactor := (seed ^ 8 + 4 * seed ^ 7 + 5 * seed ^ 6 - 4 * seed ^ 4 - 6 * seed ^ 3 - 4 * seed ^ 2 + 4 * seed + 13) / 9
  divisors := [13, 23, 2713, 11953, 262069]
  compress := compressG2
  decompress? := G2.decompress?

/-! ## Laws -/

section
variable [Curve F] [Random F] [Inhabited F]

def isOnCurve (P : Point F) : Bool := P.y * P.y * P.z == P.x * P.x * P.x + Curve.timesB 1 * P.z * P.z * P.z

/-- What holds for all points of the curve, also for those outside of the group. -/
def curve (g : Group F) : Gen (Option String) := do
  let zero : Point F := .infinity
  let P : Point F ← anyPoint
  let Q : Point F ← anyPoint
  let R : Point F ← anyPoint
  let (m, n) := (← below (2 ^ 256), ← below (2 ^ 64))
  unless isOnCurve P && isOnCurve (P + Q) && isOnCurve P.double && !(P == Q) && !(P + Q == P) do return "points of the curve"
  unless P + Q == Q + P && (P + Q) + R == P + (Q + R) && P + zero == P && zero + P == P && P + -P == zero do return "a sum"
  unless P.double == P + P do return "a double"
  unless P.mul 0 == zero && P.mul 1 == P && P.mul 3 == P + P + P && P.mul (m + n) == P.mul m + P.mul n && (P.mul m).mul n == P.mul (m * n) do
    return "a multiple"
  unless P.mul (g.cofactor * r) == zero do return "the number of points of the curve"
  let some (x, y) := P.double.affine? | return "a point without coordinates"
  unless P.double == ⟨x, y, 1⟩ && y * y == x * x * x + Curve.timesB 1 do return "the coordinates of a point"
  return none

private def isRight (g : Group F) : Bool :=
  let zero : Point F := .infinity
  zero + zero == zero && zero.double == zero && zero == -zero && zero.affine?.isNone && isOnCurve zero &&
    isOnCurve g.generator && g.isMember g.generator && !(g.generator == zero) && g.generator.mul r == zero
#guard isRight g1 && isRight g2

/-! ## Who is in the group -/

/-- A point with this order, which is a prime number that divides the cofactor once or twice. -/
partial def anyPointOfOrder (g : Group F) (q : Nat) : Gen (Point F) := do
  let n := g.cofactor * r
  let P := (← anyPoint).mul (if n % (q * q) == 0 then n / (q * q) else n / q)
  if P == .infinity then anyPointOfOrder g q else return if P.mul q == .infinity then P else P.mul q

/-- The quick check whether a point is in the group must say the same as the definition: whether `r` times the point is infinity. -/
def membership (g : Group F) : Gen (Option String) := do
  let P : Point F ← anyPoint
  if g.isMember P || P.mul r == .infinity || (g.decompress? (g.compress P)).isSome then return "a point of the curve that is not in the group"
  let member := P.mul g.cofactor
  unless g.isMember member && member.mul r == .infinity && !(member == .infinity) do return "a point of the group"
  let bytes := g.compress member
  let reads (P : Point F) (bytes : ByteArray) := (g.decompress? bytes).any (· == P)
  unless reads member bytes && reads (-member) (g.compress (-member)) && bytes != g.compress (-member) do return "the encoding of a point of the group"
  -- Those that are nearly in it: what is wrong with them has a small order.
  let q ← pick g.divisors.toArray
  let P ← anyPointOfOrder g q
  unless P.mul q == .infinity && !(P == .infinity) && isOnCurve P do return s!"a point of the order {q}"
  for wrong in [P, P + member, member + -P] do
    if g.isMember wrong || (g.decompress? (g.compress wrong)).isSome then return s!"a point that is not in the group because of the order {q}"
  return none

/-! ## Encodings -/

/-- With flags for something else, and with other sizes, nothing can be read. -/
private def refusesOthers (g : Group F) : Bool :=
  let bytes := g.compress g.generator
  let reads (P : Point F) (bytes : ByteArray) := (g.decompress? bytes).any (· == P)
  let zeros : ByteArray := ⟨.replicate bytes.size 0⟩
  -- The first three bits.
  ((List.range 8).all fun flags =>
    let changed := bytes.set! 0 (bytes[0]! % 32 + 32 * flags.toUInt8)
    if flags == 0b100 then reads g.generator changed else if flags == 0b101 then reads (-g.generator) changed else (g.decompress? changed).isNone) &&
  -- The first of these is infinity.
  [zeros.set! 0 0xc0, zeros, zeros.set! 0 0x80, zeros.set! 0 0xa0, zeros.set! 0 0xe0, ⟨.replicate bytes.size 0xff⟩, .empty, bytes.push 0, ⟨#[0]⟩ ++ bytes,
    bytes.extract 1 bytes.size, bytes.extract 0 (bytes.size - 1), bytes ++ bytes, bytes.extract 0 (bytes.size / 2)].all (g.decompress? · |>.isNone)
#guard refusesOthers g1 && refusesOthers g2
end

-- The generators as many documents have them.
#guard compressG1 G1.generator == hex! "97f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb"
#guard compressG2 G2.generator == hex! "93e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8"

/-- Coordinates have only one encoding: with `p` added to them they are refused, also if they still have 381 bits. -/
private def refusesLargeCoordinates : Bool := Id.run do
  let add (bytes : ByteArray) (start : Nat) :=
    bytes.extract 0 start ++ numberBytes (number bytes start (start + 48) + p) 48 ++ bytes.extract (start + 48) bytes.size
  let fits (bytes : ByteArray) (start : Nat) := number bytes start (start + 48) % 2 ^ 381 + p < 2 ^ 381
  let mut found := (0, 0, 0)
  for n in [1:60] do
    let P := compressG1 (G1.generator.mul n)
    let Q := compressG2 (G2.generator.mul n)
    if (G1.decompress? P).isNone || (G2.decompress? Q).isNone then return false
    if fits P 0 then
      found := (found.1 + 1, found.2)
      if (G1.decompress? (add P 0)).isSome then return false
    -- The imaginary part of x, and the real one.
    if fits Q 0 then
      found := (found.1, found.2.1 + 1, found.2.2)
      if (G2.decompress? (add Q 0)).isSome then return false
    if fits Q 48 then
      found := (found.1, found.2.1, found.2.2 + 1)
      if (G2.decompress? (add Q 48)).isSome then return false
    -- Only the first part has flags.
    if (G2.decompress? (Q.set! 48 (Q[48]! ||| 0x80))).isSome then return false
  return found.1 > 0 && found.2.1 > 0 && found.2.2 > 0
#guard refusesLargeCoordinates

end Tests.Bls12381

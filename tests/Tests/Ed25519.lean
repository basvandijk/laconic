/-
Signatures of Ed25519: the vectors of RFC 8032, of Wycheproof and of ZIP 215, and signatures by random keys. And SHA-512, which these signatures need.
-/
import IC.Ed25519
import Tests.Signatures

namespace Tests.Ed25519
open IC IC.Curve IC.Ed25519 Signatures

/-! ## SHA-512 -/

#guard sha512 .empty == hex! "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e"
-- The examples of FIPS 180: a message of one block, and one whose padding needs a second one.
#guard sha512 "abc".toUTF8 == hex! "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"
#guard sha512 "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu".toUTF8 ==
  hex! "8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909"

/-- Hashes a message of each size below `n`: the hash of the one before it, cut off or with more bytes after it. -/
def chain (n : Nat) : ByteArray := (List.range n).foldl (init := .empty) fun hash i =>
  sha512 ((hash ++ ⟨Array.ofFn fun k : Fin i => (7 * k.val + i).toUInt8⟩).extract 0 i)
-- Python's `hashlib` says this.
#guard chain 400 == hex! "6e7dfb790d8380a64b7e46c4c1728b872d9e5cd78d18ed60a6aba02acc6d0be73d99cacd6556e4482a9945c25596ea4e5fba8e472e36bae4d82aa1cdf60773d7"

-- And this of 10,000 letters.
#guard sha512 ⟨.replicate 10000 'a'.toUInt8⟩ == hex! "0593036f4f479d2eb8078ca26b1d59321a86bdfcb04cb40043694f1eb0301b8acd20b936db3c916ebcc1b609400ffcf3fa8d569d7e39293855668645094baf0e"

/-! ## The curve -/

-- 2 is no square.
def field : Gen (Option String) := residues p 2

/-- A number in bytes, the lowest one first. -/
def lowFirst (n size : Nat) : ByteArray := ⟨(numberBytes n size).data.reverse⟩

/-- A random point of the curve. There is one for about every other y-coordinate. -/
partial def anyPoint : Gen Point := do
  match Point.decompress? (← anyBytes 32) with
  | some P => return P
  | none => anyPoint

/-- `n` times a point. -/
def mul (n : Nat) (P : Point) : Point := sumOfMultiples .zero Point.double Point.add n P 0 .zero

/-- The point in 32 bytes. -/
def compress (P : Point) : ByteArray :=
  let (x, y) := (P.x * inverse P.z, P.y * inverse P.z)
  lowFirst (y.toNat + 2 ^ 255 * (x.toNat % 2)) 32

private def isOnCurve (P : Point) : Bool :=
  let (xx, yy, zz) := (P.x * P.x, P.y * P.y, P.z * P.z)
  (yy - xx) * zz == zz * zz + d * xx * yy && P.t * P.z == P.x * P.y && !(P.z == 0)

def curve : Gen (Option String) := do
  if let some wrong ← group .zero .double mul (8 * n) anyPoint then return wrong
  let P ← anyPoint
  let Q ← anyPoint
  unless isOnCurve P && isOnCurve (P + Q) && isOnCurve P.double && isOnCurve .zero do return "points of the curve"
  if P == ⟨P.x, -P.y, P.z, -P.t⟩ then return "points that are equal, although y is not"
  let bytes := compress (P + Q)
  unless Point.decompress? bytes == some (P + Q) && Point.decompress? (flip bytes 255) == some (-(P + Q)) do return "a point and its negative"
  for wrong in [bytes.push 0, bytes.extract 0 31, .empty] do if (Point.decompress? wrong).isSome then return s!"a point of {wrong.size} bytes"
  return none

#guard isOnCurve base && mul n base == .zero && 5 • base.y == 4 && base.x.toNat % 2 == 0

/-! ## Vectors -/

-- "TEST SHA(abc)" in RFC 8032. The other ones of the RFC are the cases 80 to 83 of Wycheproof.
#guard verify (hex! "ec172b93ad5e563bf4932c70e1245034c35467ef2efd4d64ebf819683467e2bf") (sha512 "abc".toUTF8) <|
  hex! "dc2a4459e7369633a52b1bf277839a00201009a3efbf3ecb69bea2186c26b58909351fc9ac90b3ecfdfbc7c66431e0303dca179c138ac17ad9bef1177331a704"

/-- "acceptable" are signatures by keys that have a part of small order. ZIP 215 accepts them, and number 151 too, whose `R` is the neutral element in an
unusual form. -/
def wycheproof : IO Unit := do
  let table ← table "ed25519.csv"
  for line in table do
    let index :: key :: message :: signature :: result :: comment := line | throw (.userError s!"a line is wrong: {line}")
    unless verify (unhex key) (unhex message) (unhex signature) == (result != "invalid" || index == "151") do
      throw (.userError s!"case {index} ({",".intercalate comment}), which is {result}")
  let results := table.map (·[4]!)
  unless (results.count "valid", results.count "acceptable", results.count "invalid") == (117, 29, 64) do throw (.userError "there are other cases than there were")

/-- The points whose order divides 8, in all forms that there are for them. -/
private def small : List ByteArray := [
  -- `y = 1`, the neutral element. It has `x = 0`, and so no sign, but there can be one here.
  hex! "0100000000000000000000000000000000000000000000000000000000000000",
  hex! "0100000000000000000000000000000000000000000000000000000000000080",
  hex! "eeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f",
  hex! "eeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
  -- `y = -1`, of the order 2, which has `x = 0` too.
  hex! "ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f",
  hex! "ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
  -- `y = 0`: two points of the order 4.
  hex! "0000000000000000000000000000000000000000000000000000000000000000",
  hex! "0000000000000000000000000000000000000000000000000000000000000080",
  hex! "edffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f",
  hex! "edffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
  -- Four points of the order 8.
  hex! "26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc05",
  hex! "26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc85",
  hex! "c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac037a",
  hex! "c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac03fa"]

/-- The test of Zcash for ZIP 215, which the replica has too: with each of these points as the key and as `R`, zero is a right `s`, for every message. -/
def zip215 : IO Unit := do
  for key in small do for R in small do
    unless verify key "Zcash".toUTF8 (R ++ numberBytes 0 32) do throw (.userError s!"the key {key} with {R}")
    -- `n` would be right for these points as well, but `s` has to be less.
    if verify key "Zcash".toUTF8 (R ++ lowFirst n 32) then throw (.userError s!"the key {key} with {R}, and with n for s")

/-! ## Signatures by random keys -/

def publicKey (secret : Nat) : ByteArray := compress (mul secret base)

/-- RFC 8032 takes `secret` and `nonce` from hashes. This is not for secrets: how long it takes depends on them. -/
def sign (secret nonce : Nat) (message : ByteArray) : ByteArray :=
  let R := compress (mul nonce base)
  let k := numberLowFirst (sha512 (R ++ publicKey secret ++ message)) 0 64
  R ++ lowFirst ((nonce + k * secret) % n) 32

/-- A signature is right for one key and one message. -/
def signing : Gen (Option String) := do
  let secret := (← below (n - 2)) + 1
  let nonce := (← below (n - 1)) + 1
  let message ← anyBytes (← below 200)
  let (key, right) := (publicKey secret, sign secret nonce message)
  unless verify key message right do return s!"{right} of {message} by {key}"
  if verify (publicKey (secret + 1)) message right || verify (flip key 255) message right then return s!"another key than {key}"
  if verify key (message.push 0) right || verify key (⟨#[0]⟩ ++ message) right then return s!"another message than {message}"
  let (R, s) := (right.extract 0 32, numberLowFirst right 32 64)
  for wrong in [R ++ lowFirst (s + n) 32, R ++ lowFirst (n - s) 32, flip R 255 ++ lowFirst s 32, right.push 0, right.extract 0 63, sign secret nonce (message.push 0)] do
    if verify key message wrong then return s!"another signature than {right}: {wrong}"
  return none

def damagedSignature : IO Unit := do
  let (secret, nonce, message) := (0x0123456789abcdef0fedcba987654321, 0xfedcba98765432100123456789abcdef, "a message".toUTF8)
  damaged verify (publicKey secret) message (sign secret nonce message)

end Tests.Ed25519

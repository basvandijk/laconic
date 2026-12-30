/-
ECDSA signatures over the curves secp256k1 and secp256r1: the vectors of Wycheproof, and signatures by random keys.
-/
import IC.Secp256k1
import IC.Secp256r1
import Tests.Signatures

namespace Tests.Ecdsa
open IC IC.Curve Signatures

/-- A curve with its check of signatures. -/
structure Ecdsa (p : Nat) [Curve (Residue p)] where
  generator : Point (Residue p)
  /-- The number of points. -/
  n : Nat
  verify : (publicKey hash signature : ByteArray) → Bool
  /-- Whether of the two numbers `s` and `n - s` only the smaller one is right. -/
  onlySmaller : Bool

def k1 : Ecdsa Secp256k1.p where
  generator := Secp256k1.generator
  n := Secp256k1.n
  verify := Secp256k1.verifyEcdsa
  onlySmaller := true

def r1 : Ecdsa Secp256r1.p where
  generator := Secp256r1.generator
  n := Secp256r1.n
  verify := Secp256r1.verifyEcdsa
  onlySmaller := false

variable {p : Nat} [Curve (Residue p)] (c : Ecdsa p)

/-! ## The curves -/

/-- For both curves -1 is no square. -/
def field (_ : Ecdsa p) : Gen (Option String) := residues p (-1)
def curve : Gen (Option String) := Signatures.curve (Residue p) c.n

private def isRight : Bool := isOnCurve c.generator && c.generator.mul c.n == .infinity && !(c.generator == .infinity)
#guard isRight k1 && isRight r1

/-- What can be read, and what not. -/
def encodings (_ : Ecdsa p) : Gen (Option String) := do
  let P : Point (Residue p) ← anyPoint
  let bytes := compress P
  let read (bytes : ByteArray) : Option (Point (Residue p)) := decompress? bytes
  unless read bytes == some P && read (bytes.set! 0 (bytes[0]! ^^^ 1)) == some (-P) do return "a point and its negative"
  for first in [0, 1, 4, 5, 6, 7, 0x82, 0x83] do if (read (bytes.set! 0 first)).isSome then return s!"a point that begins with {first}"
  for wrong in [bytes.push 0, ⟨#[0]⟩ ++ bytes, bytes.extract 1 33, bytes.extract 0 32, .empty] do
    if (read wrong).isSome then return s!"a point of {wrong.size} bytes"
  -- Coordinates have only one encoding: there are points with small ones, but not with these plus `p`.
  let x := (← below 1000) + 1
  let small := ⟨#[2]⟩ ++ numberBytes x 32
  if (read small).isSome != (Point.ofX? (⟨x⟩ : Residue p) false).isSome || (read (⟨#[2]⟩ ++ numberBytes (p + x) 32)).isSome then return s!"x = {x}, and p + {x}"
  return none

/-! ## Vectors -/

/-- Wycheproof accepts both, `s` and `n - s`. Its table has so many cases, and so many of them are valid. -/
def wycheproof (file : String) (cases valid : Nat) : IO Unit := do
  let table ← table file
  let mut (accepted, larger) := (0, 0)
  for line in table do
    let index :: key :: message :: signature :: result :: comment := line | throw (.userError s!"a line is wrong: {line}")
    let what := s!"case {index} ({",".intercalate comment}), which is {result}"
    let (key, hash, signature) := (unhex key, sha256 (unhex message), unhex signature)
    if result == "valid" then
      let s := number signature 32 64
      let other := signature.extract 0 32 ++ numberBytes (c.n - s) 32
      unless c.verify key hash signature == (s ≤ c.n / 2 || !c.onlySmaller) do throw (.userError what)
      unless c.verify key hash other == (c.n / 2 < s || !c.onlySmaller) do throw (.userError s!"{what}, with n - s")
      accepted := accepted + 1
      if c.n / 2 < s then larger := larger + 1
    else if c.verify key hash signature then throw (.userError what)
  unless (table.length, accepted) == (cases, valid) && 0 < larger && larger < valid do
    throw (.userError s!"{table.length} cases, {accepted} valid, {larger} with the larger s")

/-! ## Signatures by random keys -/

/-- This is not for secrets: how long it takes depends on them. `s` is the smaller one of two numbers. -/
def sign (secret nonce : Nat) (hash : ByteArray) : ByteArray :=
  let r := ((c.generator.mul nonce).affine?.get!).1.toNat % c.n
  let s := ((⟨number hash 0 32 + r * secret⟩ : Residue c.n) * inverse ⟨nonce⟩).toNat
  numberBytes r 32 ++ numberBytes (min s (c.n - s)) 32

def publicKey (secret : Nat) : ByteArray := compress (c.generator.mul secret)

-- A test of the replica has this key and this signature.
#guard k1.verify (publicKey k1 0x8f44c8e5da21a3e2933fbf732519a604891b4731f19045f078e6ce57893c1f2a) (sha256 "abc".toUTF8) <|
  hex! "d8bdb0ddfc8ebb8be42649048e92edc8547d1587b2a8f721738a2ecc0733401c70e86d3042ebbb50dccfbfbdf6c0462c7be45bcd0208d33e34efec273a86eab9"

/-- With these keys, `generator` and its negative, the check has to add equal and opposite points. -/
private def nearGenerator : Bool := [1, c.n - 1].all fun secret => (List.range 5).all fun i =>
  let hash := sha256 ⟨#[i.toUInt8]⟩
  c.verify (publicKey c secret) hash (sign c secret (i + 1) hash)
#guard nearGenerator k1 && nearGenerator r1

/-- A hash can be larger than `n`. It can also begin with zeros, which are part of it, and so can `s`. -/
private def unusual : Bool :=
  let key := publicKey c 7
  let hashes := [c.n + 1, 2 ^ 256 - 1, 9].all fun hash =>
    let hash := numberBytes hash 32
    let right := sign c 7 8 hash
    c.verify key hash right && (hash[0]! != 0 || !c.verify key (hash.extract 1 32) right)
  -- With this hash `s` is 5.
  let r := (c.generator.mul 8).affine?.get!.1.toNat % c.n
  let hash := numberBytes (⟨5 * 8 - r * 7⟩ : Residue c.n).toNat 32
  hashes && [31, 32].all fun size => c.verify key hash (numberBytes r 32 ++ numberBytes 5 size) == (size == 32)
#guard unusual k1 && unusual r1

/-- All of these hashes stand for the number 0, but only one of them has the right size. -/
private def sizes : Bool :=
  let right := sign c 7 8 (numberBytes 0 32)
  [0, 20, 31, 32, 33, 48, 64].all fun size => c.verify (publicKey c 7) (numberBytes 0 size) right == (size == 32)
#guard sizes k1 && sizes r1

-- Over secp256r1 there are points with `x = 0`, and over secp256k1 there are none.
#guard (Point.ofX? 0 false : Option (Point Secp256r1.Fp)).isSome && (Point.ofX? 0 false : Option (Point Secp256k1.Fp)).isNone

/-- A signature is right for one key and one hash. -/
def signing : Gen (Option String) := do
  let secret := (← below (c.n - 2)) + 1
  let nonce := (← below (c.n - 1)) + 1
  let hash ← anyBytes 32
  let (key, right) := (publicKey c secret, sign c secret nonce hash)
  unless c.verify key hash right do return s!"{right} of {hash} by {key}"
  let (r, s, zero) := (right.extract 0 32, number right 32 64, numberBytes 0 32)
  unless c.verify key hash (r ++ numberBytes (c.n - s) 32) == !c.onlySmaller do return s!"{right} of {hash} by {key}, with n - s"
  for wrong in [r ++ zero, zero ++ right.extract 32 64, right.push 0, right.extract 0 63, sign c secret nonce (sha256 hash)] do
    if c.verify key hash wrong then return s!"another signature than {right}: {wrong}"
  for wrong in [publicKey c (secret + 1), key.set! 0 (key[0]! ^^^ 1), key.extract 1 33] do if c.verify wrong hash right then return s!"another key than {key}: {wrong}"
  for wrong in [sha256 hash, hash.push 0, ⟨#[0]⟩ ++ hash, hash.extract 0 31, .empty] do if c.verify key wrong right then return s!"another hash than {hash}: {wrong}"
  return none

def damagedSignature : IO Unit := do
  let (secret, nonce, hash) := (0x0123456789abcdef0fedcba987654321, 0xfedcba98765432100123456789abcdef, sha256 "a message".toUTF8)
  damaged c.verify (publicKey c secret) hash (sign c secret nonce hash)

end Tests.Ecdsa

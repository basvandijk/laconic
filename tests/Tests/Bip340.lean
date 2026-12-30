/-
Schnorr signatures over the curve secp256k1: the vectors of BIP 340, and signatures by random keys.
-/
import IC.Secp256k1
import Tests.Signatures

namespace Tests.Bip340
open IC IC.Curve IC.Secp256k1 Signatures

/-- The table of BIP 340. Its keys have 32 bytes. With one more byte before them, 2 or 3, the answers have to be the same. -/
def vectors : IO Unit := do
  let table ← table "bip340.csv"
  unless table.length == 19 do throw (.userError s!"there are {table.length} vectors")
  for line in table do
    let index :: _ :: key :: _ :: message :: signature :: result :: _ := line | throw (.userError s!"a line is wrong: {line}")
    for first in ["", "02", "03"] do
      unless verifySchnorr (unhex (first ++ key)) (unhex message) (unhex signature) == (result == "TRUE") do
        throw (.userError s!"vector {index} with the key {first}{key} should be {result}")

/-- This is not for secrets: how long it takes depends on them. BIP 340 calls `secret` `d'` and `nonce` `k'`. -/
def sign (secret nonce : Nat) (message : ByteArray) : ByteArray :=
  let even (secret : Nat) : Nat × ByteArray :=
    let (x, y) := (generator.mul secret).affine?.get!
    (if Curve.sign y then n - secret else secret, numberBytes x.toNat 32)
  let ((d, key), (k, R)) := (even secret, even nonce)
  let tag := sha256 "BIP0340/challenge".toUTF8
  let e := number (sha256 (tag ++ tag ++ R ++ key ++ message)) 0 32
  R ++ numberBytes ((k + e * d) % n) 32

def publicKey (secret : Nat) : ByteArray := compress (generator.mul secret)

-- With these keys, `generator` and its negative, the check has to add equal and opposite points.
#guard [1, n - 1].all fun secret => (List.range 5).all fun i => verifySchnorr (publicKey secret) ⟨#[i.toUInt8]⟩ (sign secret (i + 1) ⟨#[i.toUInt8]⟩)

-- Here `s` begins with a zero, which is part of it.
#guard
  let (key, message) := (publicKey 7, "40".toUTF8)
  let right := sign 7 8 message
  right[32]! == 0 && verifySchnorr key message right && !verifySchnorr key message (right.extract 0 32 ++ right.extract 33 64)

/-- A signature is right for one key and one message. -/
def signing : Gen (Option String) := do
  let secret := (← below (n - 2)) + 1
  let nonce := (← below (n - 1)) + 1
  let message ← anyBytes (← below 200)
  let (key, right) := (publicKey secret, sign secret nonce message)
  unless verifySchnorr key message right && verifySchnorr (key.extract 1 33) message right do return s!"{right} of {message} by {key}"
  if verifySchnorr (publicKey (secret + 1)) message right || verifySchnorr key (message.push 0) right then return s!"another key than {key}, or another message than {message}"
  let s := number right 32 64
  for wrong in [right.extract 0 32 ++ numberBytes (n - s) 32, right.push 0, right.extract 0 63, sign secret nonce (message.push 0)] do
    if verifySchnorr key message wrong then return s!"another signature than {right}: {wrong}"
  -- A key of 32 bytes without its first byte, or with another one before it.
  let x := key.extract 1 33
  for wrong in [x.extract 1 32, ⟨#[0]⟩ ++ x, ⟨#[1]⟩ ++ x, ⟨#[4]⟩ ++ x, x.push 0, key.push 0] do
    if verifySchnorr wrong message right then return s!"a key with other bytes than {key}: {wrong}"
  return none

def damagedSignature : IO Unit := do
  let (secret, nonce, message) := (0x0123456789abcdef0fedcba987654321, 0xfedcba98765432100123456789abcdef, "a message".toUTF8)
  damaged verifySchnorr ((publicKey secret).extract 1 33) message (sign secret nonce message)

end Tests.Bip340

/-!
A strict reader of CBOR (RFC 8949), as far as certificates need it.

A number has to be as short as possible, the size of everything known when it begins, no key may occur twice in a map, and nothing may come after the
end. Other encodings are errors, and so are the kinds of values that certificates do not have.
-/

namespace IC

inductive Cbor where
  | nat (n : Nat)
  | bytes (contents : ByteArray)
  | text (contents : String)
  | array (items : List Cbor)
  /-- The keys are texts. -/
  | map (entries : List (String × Cbor))
  | tagged (tag : Nat) (value : Cbor)
  deriving Inhabited

namespace Cbor

/-- Code that reads bytes from a position on. -/
private abbrev Reader := ReaderT ByteArray (StateT Nat (Except String))

private def take (size : Nat) : Reader ByteArray := do
  let bytes ← read
  let start ← get
  if start + size > bytes.size then throw "the CBOR ends too early"
  set (start + size)
  return bytes.extract start (start + size)

/-- What a value begins with: its type, and a number. -/
private def head : Reader (Nat × Nat) := do
  let first := (← take 1)[0]!.toNat
  let (type, n) := (first / 32, first % 32)
  if n < 24 then return (type, n)
  if n > 27 then throw s!"the CBOR has something without a size, or a head that does not exist: {first}"
  let size := 2 ^ (n - 24)
  let n := (← take size).foldl (fun n byte => n <<< 8 ||| byte.toNat) 0
  if n < (if size == 1 then 24 else 2 ^ (4 * size)) then throw s!"the CBOR has {n} in {size} bytes, which are more than it takes"
  return (type, n)

/-- Reads a value. There is a limit to how many can be in each other, since a message must not be able to exhaust the stack. -/
private def value : (depth : Nat) → Reader Cbor
  | 0 => throw "the CBOR has too many values in each other"
  | depth + 1 => do
    match ← head with
    | (0, n) => return .nat n
    | (2, n) => return .bytes (← take n)
    | (3, n) => match String.fromUTF8? (← take n) with
      | some string => return .text string
      | none => throw "the CBOR has a text that is not UTF-8"
    | (4, n) =>
      let mut items := #[]
      for _ in [0:n] do items := items.push (← value depth)
      return .array items.toList
    | (5, n) =>
      -- Each key is compared with all others, so there may not be many.
      if n > 100 then throw s!"the CBOR has a map with {n} keys"
      let mut entries : Array (String × Cbor) := #[]
      for _ in [0:n] do
        let .text key ← value depth | throw "the CBOR has a key that is not a text"
        if entries.any (·.1 == key) then throw s!"the CBOR has the key {key} twice"
        entries := entries.push (key, ← value depth)
      return .map entries.toList
    | (6, tag) => return .tagged tag (← value depth)
    | (type, _) => throw s!"the CBOR has a value of type {type}, which certificates do not have"

/-- Reads a value that takes all of the bytes. The tag that says that this is CBOR (55799) can come first, and is left out. Subnets and this library
write it, and some canisters do not. -/
def decode (bytes : ByteArray) : Except String Cbor := do
  -- The hash trees of subnets are at most 128 deep, and that of a `CertifiedMap` has up to nine levels for each byte of a key.
  let (result, stop) ← (value 1000).run bytes |>.run 0
  if stop != bytes.size then throw s!"after the CBOR there are {bytes.size - stop} more bytes"
  return match result with
    | .tagged 55799 value | value => value

end Cbor

end IC

/-
The reader of CBOR: the examples of RFC 8949, encodings that it has to refuse, and random values.
-/
import IC.Cbor
import IC.Principal
import Tests.Random

namespace Tests.Cbor
open IC

deriving instance BEq for IC.Cbor

/-- Writes a value in the only way in which it can be read. -/
partial def encode : IC.Cbor → ByteArray
  | .nat n => head 0 n
  | .bytes contents => head 2 contents.size ++ contents
  | .text contents => head 3 contents.utf8ByteSize ++ contents.toUTF8
  | .array items => items.foldl (fun bytes item => bytes ++ encode item) (head 4 items.length)
  | .map entries => entries.foldl (fun bytes (key, value) => bytes ++ encode (.text key) ++ encode value) (head 5 entries.length)
  | .tagged tag value => head 6 tag ++ encode value
where
  head (type n : Nat) : ByteArray :=
    let bytes (n size : Nat) : ByteArray := ⟨Array.ofFn fun i : Fin size => (n >>> (8 * (size - 1 - i))).toUInt8⟩
    if n < 24 then bytes (32 * type + n) 1 else
    let k := if n < 2 ^ 8 then 0 else if n < 2 ^ 16 then 1 else if n < 2 ^ 32 then 2 else 3
    bytes (32 * type + 24 + k) 1 ++ bytes n (2 ^ k)

/-- Whether something is refused for this reason. -/
def refusedFor (reason : String) : Except String α → Bool
  | .ok _ => false
  | .error message => message.contains reason

/-- Whether every beginning of the bytes is refused. -/
def refusesBeginnings (bytes : ByteArray) : Bool :=
  (List.range bytes.size).all fun size => refusedFor "ends too early" (IC.Cbor.decode (bytes.extract 0 size))

/-- The examples of RFC 8949, Appendix A, with the kinds of values that are supported. The others are in `refused`. -/
private def examples : List (ByteArray × IC.Cbor) := [
  (hex! "00", .nat 0), (hex! "01", .nat 1), (hex! "0a", .nat 10), (hex! "17", .nat 23), (hex! "1818", .nat 24), (hex! "1819", .nat 25),
  (hex! "1864", .nat 100), (hex! "1903e8", .nat 1000), (hex! "1a000f4240", .nat 1000000), (hex! "1b000000e8d4a51000", .nat 1000000000000),
  (hex! "1bffffffffffffffff", .nat 18446744073709551615), (hex! "c249010000000000000000", .tagged 2 (.bytes (hex! "010000000000000000"))),
  (hex! "c349010000000000000000", .tagged 3 (.bytes (hex! "010000000000000000"))),
  (hex! "c074323031332d30332d32315432303a30343a30305a", .tagged 0 (.text "2013-03-21T20:04:00Z")), (hex! "c11a514b67b0", .tagged 1 (.nat 1363896240)),
  (hex! "d74401020304", .tagged 23 (.bytes (hex! "01020304"))), (hex! "d818456449455446", .tagged 24 (.bytes (hex! "6449455446"))),
  (hex! "d82076687474703a2f2f7777772e6578616d706c652e636f6d", .tagged 32 (.text "http://www.example.com")),
  (hex! "40", .bytes .empty), (hex! "4401020304", .bytes (hex! "01020304")), (hex! "60", .text ""), (hex! "6161", .text "a"), (hex! "6449455446", .text "IETF"),
  (hex! "62225c", .text "\"\\"), (hex! "62c3bc", .text "ü"), (hex! "63e6b0b4", .text "水"), (hex! "64f0908591", .text "𐅑"),
  (hex! "80", .array []), (hex! "83010203", .array [.nat 1, .nat 2, .nat 3]),
  (hex! "8301820203820405", .array [.nat 1, .array [.nat 2, .nat 3], .array [.nat 4, .nat 5]]),
  (hex! "98190102030405060708090a0b0c0d0e0f101112131415161718181819", .array ((List.range 25).map fun n => .nat (n + 1))),
  (hex! "a0", .map []), (hex! "a26161016162820203", .map [("a", .nat 1), ("b", .array [.nat 2, .nat 3])]),
  (hex! "826161a161626163", .array [.text "a", .map [("b", .text "c")]]),
  (hex! "a56161614161626142616361436164614461656145",
    .map [("a", .text "A"), ("b", .text "B"), ("c", .text "C"), ("d", .text "D"), ("e", .text "E")])]
#guard examples.length == 35 && examples.all fun (bytes, value) =>
  (IC.Cbor.decode bytes).toOption == some value && encode value == bytes && refusesBeginnings bytes

/-- What is refused, for each reason. -/
private def refused : List (String × List ByteArray) := [
  ("ends too early", [hex! "", hex! "18", hex! "19ff", hex! "1affffff", hex! "1bffffffffffffff", hex! "44010203", hex! "41", hex! "5bffffffffffffffff", hex! "61",
    hex! "7bffffffffffffffff", hex! "8201", hex! "81", hex! "9bffffffffffffffff00", hex! "a1", hex! "a16161", hex! "bb0000000000", hex! "d9d9f7"]),
  ("more bytes", [hex! "0000", hex! "a000", hex! "4000", hex! "83010203ff"]),
  -- 0, 23, 24, 255, 256, 65535, 65536 and 4294967295, then sizes of all kinds of values, tags, and numbers with a fraction.
  ("more than it takes", [hex! "1800", hex! "1817", hex! "190018", hex! "1900ff", hex! "1a00000100", hex! "1a0000ffff", hex! "1b0000000000010000",
    hex! "1b00000000ffffffff", hex! "5803010203", hex! "780161", hex! "980100", hex! "b801616100", hex! "d80000", hex! "d90000", hex! "da0000d9f700",
    hex! "f90000", hex! "f90001"]),
  ("twice", [hex! "a2616100616101", hex! "a3616100616200616100"]),
  ("not a text", [hex! "a10000", hex! "a1416100", hex! "a18000", hex! "a1a000", hex! "a201020304"]),
  -- A byte that never occurs, characters without their end, zero in two bytes, half a character of UTF-16, and one that is too large.
  ("not UTF-8", [hex! "61ff", hex! "62c328", hex! "61c3", hex! "62c080", hex! "63eda080", hex! "64f4908080", hex! "a161ff00"]),
  -- Negative numbers, false, true, null, undefined, simple values, and numbers with a fraction.
  ("a value of type", [hex! "20", hex! "29", hex! "3863", hex! "3903e7", hex! "3bffffffffffffffff", hex! "f4", hex! "f5", hex! "f6", hex! "f7", hex! "f0",
    hex! "f8ff", hex! "81f6", hex! "a16161f5", hex! "f98000", hex! "f93c00", hex! "f93e00", hex! "f97bff", hex! "f90400", hex! "f9c400", hex! "f97c00",
    hex! "f97e00", hex! "f9fc00", hex! "fa47c35000", hex! "fa7f7fffff", hex! "fa7f800000", hex! "fa7fc00000", hex! "faff800000", hex! "fb3ff199999999999a",
    hex! "fb7e37e43c8800759c", hex! "fbc010666666666666", hex! "fb7ff0000000000000", hex! "fb7ff8000000000000", hex! "fbfff0000000000000",
    hex! "c1fb41d452d9ec200000"]),
  -- Bytes, a text, an array and a map in parts, and an end.
  ("without a size", [hex! "5f42010243030405ff", hex! "5fff", hex! "7f657374726561646d696e67ff", hex! "9fff", hex! "9f0102ff", hex! "bfff", hex! "bf616101ff",
    hex! "ff", hex! "9f018202039f0405ffff", hex! "9f01820203820405ff", hex! "83018202039f0405ff", hex! "83019f0203ff820405",
    hex! "9f0102030405060708090a0b0c0d0e0f101112131415161718181819ff", hex! "bf61610161629f0203ffff", hex! "826161bf61626163ff",
    hex! "bf6346756ef563416d7421ff"])]
#guard refused.all fun (reason, encodings) => encodings.all fun bytes => refusedFor reason (IC.Cbor.decode bytes)
-- After these heads there are enough bytes for any size that one could think they have.
#guard (List.range 256).all fun first => first % 32 < 28 || refusedFor "without a size" (IC.Cbor.decode (⟨#[first.toUInt8]⟩ ++ ⟨.replicate 1000 1⟩))

-- 1000 values can be in each other, but no more.
private def nested (depth : Nat) : ByteArray := ⟨.replicate (depth - 1) 0x81 ++ #[0]⟩
#guard (IC.Cbor.decode (nested 1000)).toOption.isSome && refusedFor "in each other" (IC.Cbor.decode (nested 1001))
#guard refusedFor "in each other" (IC.Cbor.decode (nested 1_000_000))
-- A map can have 100 keys.
private def map (size : Nat) : ByteArray := encode (.map ((List.range size).map fun n => (toString n, .nat n)))
#guard (IC.Cbor.decode (map 100)).toOption.isSome && refusedFor "101 keys" (IC.Cbor.decode (map 101))
-- The tag that says that this is CBOR is left out, but only at the beginning, and only once.
#guard [(hex! "d9d9f700", .nat 0), (hex! "d9d9f7d9d9f700", .tagged 55799 (.nat 0)), (hex! "81d9d9f700", .array [.tagged 55799 (.nat 0)]),
  (hex! "d9d9f600", IC.Cbor.tagged 55798 (.nat 0))].all fun (bytes, value) => (IC.Cbor.decode bytes).toOption == some value

/-- A random value with at most so many levels. -/
private partial def anyValue (depth : Nat) : Gen IC.Cbor := do
  match ← below (if depth == 0 then 3 else 6) with
  | 0 => return .nat (← anyNat 64)
  | 1 => return .bytes ⟨(← times (← below 300) (return (← below 256).toUInt8)).toArray⟩
  | 2 => return .text (← anyText)
  | 3 => return .array (← times (← below 30) (anyValue (depth - 1)))
  | 4 => return .map (← (← times (← below 10) anyText).eraseDups.mapM fun key => return (key, ← anyValue (depth - 1)))
  | _ => return .tagged (← below 55799) (← anyValue (depth - 1))
where anyText : Gen String := return String.ofList (← times (← below 30) (return Char.ofNat (← below 1000)))

def values : Gen (Option String) := do
  let value ← anyValue 3
  let bytes := encode value
  unless (IC.Cbor.decode bytes).toOption == some value do return s!"{bytes} is read as something else"
  if bytes.size < 300 then unless refusesBeginnings bytes do return s!"a beginning of {bytes} is accepted"
  return none

end Tests.Cbor

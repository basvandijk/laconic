/-!
Base64 (RFC 4648, with padding), in which PocketIC's JSON has bytes.
-/

namespace IC.Base64

private def alphabet : ByteArray := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toUTF8

/-- What a character stands for, or 255. -/
private def values : ByteArray := Id.run do
  let mut table := ByteArray.mk (Array.replicate 256 255)
  for i in [0:64] do table := table.set! (alphabet.get! i).toNat i.toUInt8
  return table

/-- Four characters stand for three bytes. If bytes are missing in the last group, a `=` stands for each. -/
def encode (bytes : ByteArray) : String := Id.run do
  let byte (i : Nat) : UInt32 := if h : i < bytes.size then bytes[i].toUInt32 else 0
  let digit (v : UInt32) : UInt8 := alphabet.get! (v &&& 63).toNat
  let mut out := ByteArray.emptyWithCapacity ((bytes.size + 2) / 3 * 4)
  for i in [0:bytes.size:3] do
    let v := (byte i <<< 16) ||| (byte (i + 1) <<< 8) ||| byte (i + 2)
    out := (((out.push (digit (v >>> 18))).push (digit (v >>> 12))).push (digit (v >>> 6))).push (digit v)
  let missing := (3 - bytes.size % 3) % 3
  return (String.fromUTF8! (out.extract 0 (out.size - missing))).pushn '=' missing

/-- The bytes that a text stands for, or `none` if it is not base64. -/
def decode? (text : String) : Option ByteArray := do
  let missing := if text.endsWith "==" then 2 else if text.endsWith "=" then 1 else 0
  let text := text.toUTF8
  guard (text.size % 4 == 0)
  let digit (i : Nat) : UInt32 := if i < text.size - missing then (values.get! (text.get! i).toNat).toUInt32 else 0
  let mut out := ByteArray.emptyWithCapacity (text.size / 4 * 3)
  for i in [0:text.size:4] do
    let (a, b, c, d) := (digit i, digit (i + 1), digit (i + 2), digit (i + 3))
    guard ((a ||| b ||| c ||| d) < 64)
    let v := (a <<< 18) ||| (b <<< 12) ||| (c <<< 6) ||| d
    out := ((out.push (v >>> 16).toUInt8).push (v >>> 8).toUInt8).push v.toUInt8
  return out.extract 0 (out.size - missing)

end IC.Base64

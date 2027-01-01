/-!
Addresses: how a value is written in one, and how it is read again. `html!` and `url!` write addresses in this way (`IC.Meta.Html`).
-/

namespace IC.Http

/-- The segments of a path, decoded: `["users", "ada"]` for `/users/ada`, `[""]` for `/`, and `["docs", ""]` for `/docs/`. -/
abbrev Path := List String

namespace Path

private def digit? (c : UInt8) : Option UInt8 :=
  if 48 ≤ c && c ≤ 57 then some (c - 48) else if 65 ≤ c && c ≤ 70 then some (c - 55) else if 97 ≤ c && c ≤ 102 then some (c - 87) else none

/-- Decodes `%41`. A `%` without two digits after it stays as it is, as in gateways. With `plus`, a `+` stands for a space, as in forms. If the bytes are
no text, this gives `none`. -/
def decode? (text : String) (plus := false) : Option String := Id.run do
  let bytes := text.toUTF8
  let mut out := ByteArray.emptyWithCapacity bytes.size
  let mut i := 0
  while i < bytes.size do
    let c := bytes[i]!
    if c == 37 then
      if let (some a, some b) := (bytes[i + 1]?.bind digit?, bytes[i + 2]?.bind digit?) then
        out := out.push (16 * a + b)
        i := i + 3
        continue
    out := out.push (if plus && c == 43 then 32 else c)
    i := i + 1
  return String.fromUTF8? out

private def percent (c : UInt8) : String :=
  let digit (n : UInt8) : Char := Char.ofNat (if n < 10 then 48 + n.toNat else 55 + n.toNat)
  ("%".push (digit (c >>> 4))).push (digit (c &&& 15))

private def encodeWith (special : UInt8 → Option String) (text : String) : String :=
  text.toUTF8.foldl (init := "") fun out c =>
    let char := Char.ofNat c.toNat
    if c < 128 && (char.isAlphanum || "-._~".contains char) then out.push char else out ++ (special c).getD (percent c)

/-- A value as it is written beside other text in a part of a path, as in `/pictures/{name}-small`, and otherwise like `encode`. -/
def encodeBeside (value : String) : String :=
  -- With another dot beside it, as in `{name}.{ending}`, this could become a part that a browser takes out.
  if value == "." || value == ".." then value.replace "." "%252E"
  else encodeWith (fun c => if c == 47 then some "%252F" else if c == 37 then some "%2525" else none) value

/-- A value as it is written between two `/` of an address of this canister. Gateways decode a path before they divide it at each `/`, so a `/` in the value
is encoded twice, and who reads the value decodes it once more, with `Path.value`. -/
def encode (value : String) : String :=
  match value with
  -- Gateways drop an empty segment, and `//name` is the address of another host. They make `%` of this, which no other value becomes.
  | "" => "%25"
  -- In the hash tree of a page, these have a meaning of their own.
  | "<*>" => "%253C*%3E"
  | "<$>" => "%253C$%3E"
  -- A browser takes `.` and `..` out of the path, also if they are encoded once.
  | _ => encodeBeside value

/-- A value as it is written behind the `?` of an address, and beside other text in the path of another site. -/
def encodeQuery (value : String) : String := encodeWith (fun _ => none) value

/-- A value as it is written between two `/` of an address of another site, which decodes it once. A browser takes `.` and `..` out of a path, and there is no
way to write them. So with one of these the address leads to no page, and not to another one. -/
def encodeElsewhere (value : String) : String := if value == "." || value == ".." then encode value else encodeQuery value

/-- The text of an address between its values, in which only what cannot stand there is encoded, such as `ü` and spaces. -/
def encodeText (text : String) : String :=
  text.toUTF8.foldl (init := "") fun out c =>
    if 33 ≤ c && c < 127 && !"\"<>\\^`{|}".toUTF8.toList.contains c then out.push (Char.ofNat c.toNat) else out ++ percent c

/-- The segments of the path in an address, without what comes after a `?`. Gateways see them in the same way: they decode the path first, and then drop
empty segments, but not one at the end. -/
def ofText? (path : String) : Option Path := do
  let path ← decode? path
  let segments := path.splitToList (· == '/')
  return segments.filter (· != "") ++ (if path.endsWith "/" || path.isEmpty then [""] else [])

/-- The value that a segment of a path stands for, which `encode` has written. -/
def value (segment : String) : String := if segment == "%" then "" else (decode? segment).getD segment

/-- The address of this path as it stands in a link, for messages. -/
def toText (path : Path) : String := "/" ++ "/".intercalate (path.map encodeQuery)

/-- A page has at most so many segments in its path, if it is to have a proof. -/
def maxDepth : Nat := 32
/-- And so many bytes. Strangers choose which pages are asked for, and the proof of a 404 shows the paths next to it, in a header. -/
def maxSize : Nat := 1_024

/-- Whether gateways can find a page here. A browser changes `.` and `..`, a `/` divides a segment into two, and an empty one is dropped unless it is the
last one. -/
def isValid (path : Path) : Bool :=
  !path.isEmpty && path.length ≤ maxDepth && path.foldl (· + ·.utf8ByteSize) 0 ≤ maxSize && path.dropLast.all (· != "") &&
    path.all fun s => !["<$>", "<*>", ".", ".."].contains s && !s.contains '/'

/-- An address of `url!`, which `export_canister` compares with the pages. The program does not have it twice. -/
@[inline] def withLink (_note : String) (address : String) : String := address

end Path
end IC.Http

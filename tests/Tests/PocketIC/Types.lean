/-
Values of all types, between a canister and DFINITY's specification of Candid. `tests/Tests/Candid.lean` compares `IC.Candid` with the
specification in depth. This shows that it works in a canister, and that the `.did` file says what the canister speaks.

`IC.Candid` writes and reads no message here on the side of the test: `ask`, `send` and `message` leave that to the specification. If
`IC.Candid` were on both sides of a call, a mistake that it makes alike in writing and in reading would cancel out.
-/
import IC.Test
import Tests.Random
open IC IC.Test
open _root_.Candid (Value Slot TypeTable leb128)
open Tests (Gen below pick times)

import_canister Types from Types (untyped := true)
import_canister ManyFields from ManyFields (untyped := true)

/-! ## Random values -/

/-- A number of so many bits: any, the least one or the largest. -/
def natural (bits : Nat) : Gen Nat := do pick #[← below (2 ^ bits), 0, 2 ^ bits - 1]
/-- The bits of an integer: any, those of the least one, or those of -1. -/
def integer (bits : Nat) : Gen Nat := do pick #[← below (2 ^ bits), 2 ^ (bits - 1), 2 ^ bits - 1]
def principal : Gen (List UInt8) := do times (← below 30) do return (← below 256).toUInt8
def texts := #["a", "", "héllo", "日本語", "😀", "two\nlines", "\"quoted\"\\", "\x00"]

/-- A value of a type in the table `T`. -/
partial def value (T : TypeTable) (depth : Nat) : Slot → Gen Value
  | .primitive p => do match p with
    | .null | .reserved | .empty => return .null
    | .bool => return .bool ((← below 2) == 1)
    | .text => return .text (String.join (.replicate (1 + (← below 3)) (← pick texts)))
    | .principal => return .principal (← principal)
    | .nat => return .nat (← below (2 ^ (← pick #[1, 7, 8, 32, 64, 200, 1000])))
    | .int => return .int ((← pick #[1, -1]) * (← below (2 ^ (← pick #[1, 6, 7, 32, 64, 200]))))
    | .nat8 => return .nat8 (← natural 8).toUInt8
    | .nat16 => return .nat16 (← natural 16).toUInt16
    | .nat32 => return .nat32 (← natural 32).toUInt32
    | .nat64 => return .nat64 (← natural 64).toUInt64
    | .int8 => return .int8 (← integer 8).toUInt8.toInt8
    | .int16 => return .int16 (← integer 16).toUInt16.toInt16
    | .int32 => return .int32 (← integer 32).toUInt32.toInt32
    | .int64 => return .int64 (← integer 64).toUInt64.toInt64
    -- Of the many values for "not a number" there is only one: Lean has no others.
    | .float32 => return .float32 (← pick #[.ofBits (← below (2 ^ 32)).toUInt32, 0, -0.0, 1 / 0, 0 / 0, 1.5] : Float32).toBits
    | .float64 => return .float64 (← pick #[.ofBits (← below (2 ^ 64)).toUInt64, 0, -0.0, 1 / 0, 0 / 0, 1.5] : Float).toBits
  | .ref i => do
    let inside := value T (depth + 1)
    -- Values that are too deep have no elements, nothing in options, and the first alternative.
    let below (n : Nat) : Gen Nat := if depth > 4 then return 0 else below n
    match T.raw.entries[i]! with
    | .opt t => if (← below 3) == 0 then return .null else return .opt (← inside t)
    | .vec t => return .vec (← times (← below 5) (inside t))
    | .record fields => return .record (← (Candid.sortById fields).mapM fun (id, t) => return (id, ← inside t))
    | .variant fields => let (id, t) := (Candid.sortById fields)[← below fields.length]!; return .variant id (← inside t)
    | .func .. => return .func (← principal) (← pick (texts.erase ""))
    | .service _ => return .service (← principal)
    | .future .. => return .null

/-- So many lists of arguments for a method, the same ones every time. -/
def arguments (method : Method) (count : Nat) : List (List Value) :=
  (times count (method.arguments.mapM (value method.table 0))).run' (mkStdGen 12345)

/-! ## To and fro -/

/-- The methods that give back what they get. One that is added has to do that, or is named here. -/
def echoes := (methodsOf Types).filter fun { name, .. } => !name.startsWith "costOf" &&
  name ∉ ["units", "nothing", "set", "map", "shown", "shadowed", "known", "readNest", "nulls", "wide"]

/-- What chance could leave out. Of numbers these are the last one that fits into so many bytes, or into 64 bits, and the first one that does not. A byte has
7 bits of a number, and an `int` needs one of all bits for its sign. -/
def edges : (method : String) → List (List Value)
  | "nat" => [0, 7, 31, 63, 64, 70].flatMap fun bits => [2 ^ bits - 1, 2 ^ bits].map ([.nat ·])
  | "int" => [0, 6, 30, 31, 62, 63, 64, 69].flatMap fun bits => [2 ^ bits - 1, 2 ^ bits, -2 ^ bits, -2 ^ bits - 1].map ([.int ·])
  | "text" => texts.toList.map ([.text ·])
  | "blob" => [[.vec []]]
  | "principal" => [[.principal []], [.principal (.replicate 29 255)]]
  | _ => []

test "values of all types come back as they were" do
  check echoes.length ≥ 19
  let types ← deploy Types
  for method in echoes do step method.name do
    for sent in arguments method 25 ++ edges method.name do check (← ask types method.name sent) == sent

/-- Levels that each have the one below them twice, and the first two of them a third time. -/
def level : Nat → Value
  | 0 => .nat 7
  | i + 1 => let below := level i; .recordOf [("first", below), ("second", below), ("third", if i < 2 then .opt below else .null)]

def manyFields (program : Program) (addressBits : Nat) : TestM Unit := do
  check (← program.addressBits) == addressBits
  -- The network refuses a module with a function that is too complex, so that this can be installed says the most.
  let c ← deploy ManyFields (program := program)
  for name in ["options", "mixed"] do
    let some method := (methodsOf ManyFields).find? (·.name == name) | fail s!"there is no method `{name}`"
    for sent in arguments method 5 do check (← ask c name sent) == sent
  let numbers (last : Nat) := [.recordOf ((List.range 59 ++ [last]).mapIdx fun i n => (s!"f{i}", .nat n))]
  check (← ask c "numbers" (numbers 59)) == numbers 59
  expectReject "x: f59 < 1000 does not hold" (ask c "numbers" (numbers 1000))
  -- The sender may leave out what is optional, and send more.
  let other := message "(record { f7 : nat; f198 : nat; f200 : text })" [.recordOf [("f7", .nat 7), ("f198", .nat 198), ("f200", .text "more")]]
  check (← send c "options" other) == [.recordOf ((List.range 200).map fun i => (s!"f{i}", if i ∈ [7, 198] then .opt (.nat i) else .null))]
  check (← ask c "levels" [level 12]) == [level 12]
  check (← ask c "nested" [level 12]) == [level 12]
  let events := (List.range 64).map fun i => .variantOf s!"event{i}"
    (.recordOf [("number", .nat i), ("text", .text s!"{i}"), ("other", if i % 2 = 1 then .opt (.nat i) else .null)])
  check (← ask c "events" [.vec events]) == [.vec events]
  -- All cases, and for each the numbers next to its own, which the type does not have unless they are those of other cases.
  let colors := (List.range 300).map (Candid.hashFieldName s!"color{·}")
  let ids := (colors.flatMap fun id => [id - 1, id, id + 1]).eraseDups
  let colored := message s!"(vec opt variant \{ {"; ".intercalate (ids.map toString)} })" [.vec (ids.map (.opt <| .variant · .null))]
  check (← send c "colors" colored) == [.vec (ids.map fun id => if id ∈ colors then .opt (.variant id .null) else .null)]

test "types with many fields, levels or alternatives, in a canister with 32-bit addresses" do manyFields ManyFields.wasm32 32
test "types with many fields, levels or alternatives, in a canister with 64-bit addresses" do manyFields ManyFields.wasm64 64

test "maps and sets" do
  let types ← deploy Types
  let account (name : String) (subaccount : Value := .null) := .recordOf [("owner", .principalOf (user name)), ("subaccount", subaccount)]
  let subaccount := .opt (.blob ⟨.replicate 32 0⟩)
  check (← ask types "map" [.vec [.tuple [.text "b", account "1" subaccount], .tuple [.text "a", account "1"], .tuple [.text "b", account "1"]]]) ==
    [.vec [.tuple [.text "a", account "1"], .tuple [.text "b", account "1"]]]
  check (← ask types "set" [.vec [.nat 5, .nat 1, .nat 5, .nat 3]]) == [.vec [.nat 1, .nat 3, .nat 5]]
  -- Many entries: in the order of their keys, as a canister sends them, and with one that is twice there, or late.
  let entries := (List.range 1000).map fun i => .tuple [.text ((toString (10_000 + i)).drop 1).toString, account s!"{i % 7}"]
  for sent in [entries, entries.reverse, entries.insertIdx 700 entries[699]!, entries.eraseIdx 3 ++ [entries[3]!]] do
    check (← ask types "map" [.vec sent]) == [.vec entries]

/-! ## Costs -/

/-- The instructions that a method has taken to read a message. -/
def cost (types : Types) (method : String) (message : ByteArray) : TestM Nat := do
  let [.nat read] ← ask types method [.blob message] | fail s!"`{method}` does not give a number"
  return read

/-- Those to read a message, and those to write the same one. -/
def costs (types : Types) (method : String) (message : ByteArray) : TestM (Nat × Nat) := do
  let [.record [(_, .nat read), (_, .nat write)]] ← ask types method [.blob message] | fail s!"`{method}` does not give two numbers"
  return (read, write)

test "elements that come in their order are not searched for their place" do
  let types ← deploy Types
  let elements := (List.range 10_000).map Value.nat
  let ascending ← cost types "costOfSet" (message "(vec nat)" [.vec elements])
  let descending ← cost types "costOfSet" (message "(vec nat)" [.vec elements.reverse])
  check 3 * ascending < descending

test "the types of references are compared once" do
  let types ← deploy Types
  let nulls (n : Nat) := String.join (.replicate n ", null")
  let method : Value := .func [] "m"
  /- The instructions for each byte of a message. -/
  let perByte (name type : String) (value : Value) (definitions := "") : TestM Nat := do
    let message := message s!"({type})" [value] definitions
    return (← cost types name message) / message.size
  check (← perByte "costOfMethod" s!"vec func (nat{nulls 10_000}) -> (nat) query" (.vec (.replicate 10_000 method))) < 4000
  check (← perByte "costOfPages" "vec Page" (.vec (.replicate 5000 (.recordOf [("items", .vec []), ("next", .opt method)])))
    (definitions := "type Page = record { items : vec nat; next : opt func (nat) -> (Page) query };")) < 4000
  -- Methods with different types, which have one with 5,000 fields in common.
  let account := s!"type Account = record \{ owner : principal; subaccount : opt blob; {String.join ((List.range 5000).map (s!"{·} : null; "))}};"
  let methods := (List.range 200).map fun i =>
    s!"type Methods{i + 1} = record \{ method : func (Account{nulls i}) -> (nat) query; more : opt Methods{i} };"
  let value := (List.range 200).foldl (fun more _ => .recordOf [("method", method), ("more", if more == .null then .null else .opt more)]) .null
  check (← perByte "costOfMethods" "Methods200" value (definitions := "\n".intercalate (account :: "type Methods0 = null;" :: methods))) < 4000

test "a type that another one represents costs as much as that" do
  let types ← deploy Types
  let message := message "(vec nat)" [.vec ((List.range 10_000).map .nat)]
  let numbers ← costs types "costOfNumbers" message
  /- How many times as much it takes, to read or to write. -/
  let times (method : String) : TestM Float := do
    let (read, write) ← costs types method message
    return max (read.toFloat / numbers.1.toFloat) (write.toFloat / numbers.2.toFloat)
  check (← times "costOfUsers") < 1.05
  -- Here the function that reads one of them is called for each.
  check (← times "costOfUserIds") < 2

/-! ## What is not there, or not known -/

/-- What the `.did` file says. -/
def did : String := (Canister.program Types).did

test "parameters without a name, or with that of another one" do
  let types ← deploy Types
  check did.contains "units : (null, reserved, x : nat) -> "
  check did.contains "shadowed : (nat, bool, y : nat) -> "
  check (← ask types "shadowed" [.nat 1, .bool true, .nat 5]) == [.nat 5]

test "a parameter whose name has a space, without the marks that Lean needs around it" do
  let types ← deploy Types
  check did.contains "spaced : (\"a b\" : nat) -> "
  expectReject "arguments cannot be read: a b: " (send types "spaced" (message "(text)" [.text "x"]))

test "values that say nothing" do
  let types ← deploy Types
  check (← ask types "units" [.null, .null, .nat 5]) == [.nat 5]
  check (← send types "units" (message "(null, text, nat)" [.null, .text "anything at all", .nat 5])) == [.nat 5]
  check (← ask types "nothing" []) == []

test "long vectors that the canister does not know" do
  let types ← deploy Types
  let kinds : List (String × Value) := [("nat", .nat 1), ("nat8", .nat8 1), ("opt bool", .opt (.bool true)), ("record { nat; text }", .tuple [.nat 1, .text "a"]),
    ("variant { a; b : nat }", .variantOf "b" (.nat 1)), ("vec nat", .vec [.nat 1, .nat 2])]
  for (type, value) in kinds do
    let long := .recordOf [("known", .nat 7), ("more", .vec (.replicate 200_000 value))]
    check (← send types "known" (message s!"(record \{ known : nat; more : vec {type} })" [long])) == [.nat 7]

/-! ## Memory, for messages that are made by hand -/

def bytes (parts : List UInt8) : ByteArray := ⟨parts.toArray⟩
def magic : List UInt8 := "DIDL".toUTF8.toList

/-- A message of so many bytes, which has zeros after these. -/
def padded (start : ByteArray) (size : Nat := 1_900_000) : ByteArray := start ++ ⟨.replicate (size - start.size) 0⟩

/-- For a canister whose heap can have so many MiB. -/
def limit (mebibytes : Nat) : Management.CanisterSettings := { wasm_memory_limit := some (mebibytes * 2 ^ 20) }

/-- The start of a message for `readNest`: `levels` arrays in one another, each of which claims to have `claim` elements. -/
def nest (levels claim : Nat) : ByteArray :=
  let empty := message "(Nest)" [.recordOf [("inside", .vec [])]] (definitions := "type Nest = record { inside : vec Nest };")
  empty.extract 0 (empty.size - 1) ++ bytes (List.replicate levels (leb128 claim)).flatten

test "a message gets memory for no more values than it has bytes" do
  -- Room for 500,000 values takes 4 MB. The rest of the message is zeros, which are as many empty arrays. With them the heap has up to 26 MiB.
  -- The message could be longer. But the program makes something small for each value and frees it again. If a page of the memory manager is full just
  -- then, it takes a new one for each of them and gives it back. That is chance, and takes about eight times as many instructions.
  let atTheEnd := "500000: LEB128 runs past the end of the input"
  for (claim, error) in [(32, "64018: 435982 bytes after the last value"), (1022, atTheEnd), (8190, atTheEnd), (500_000, atTheEnd)] do
    let types ← deploy Types (settings := limit 36)
    check (← ask types "readNest" [.blob (padded (nest 2000 claim) (size := 500_000))]) == [.text s!"malformed Candid at byte {error}"]

/-- A message of 1.9 MB: `count` arrays of 1,022 elements, and then a text that the method does not know. `types` are entries of the type table,
of which the last is the type of these arrays, and `element` has the bytes of an element. -/
def arrays (count : Nat) (types : List (List UInt8)) (element : List UInt8) : ByteArray :=
  let n := types.length.toUInt8
  let array := leb128 1022 ++ (List.replicate 1022 element).flatten
  let start := bytes (magic ++ [n + 1] ++ types.flatten ++ [0x6d, n - 1, 2, n, 0x71] ++ leb128 count ++ (List.replicate count array).flatten)
  padded (start ++ bytes (leb128 (1_900_000 - start.size - 3)))

test "nulls get no more memory than if they had a byte" do
  let types ← deploy Types (settings := limit 50)
  let nulls (count : Nat) := send types "nulls" (arrays count [[0x6d, 0x7f]] [])
  check (← nulls 1990) == [.nat 1990]
  expectReject "more values than the limit" (nulls 2000)

test "fields that the sender leaves out cannot fill the heap" do
  let types ← deploy Types (settings := limit 150)
  -- Records with one byte, in a field that the method does not know.
  let wide (count : Nat) := send types "wide" (arrays count [[0x6c, 1, 0, 0x7e], [0x6d, 0]] [1])
  check (← wide 960) == [.nat 960]
  expectReject "more values than the limit" (wide 970)

test "types take no more memory than they need" do
  let many (byte : UInt8) := leb128 511 ++ .replicate 511 byte
  /- Sends 3,600 such types to a canister whose heap can have so many MiB. -/
  let types (mebibytes : Nat) (type : List UInt8) : TestM (List Value) := do
    let start := leb128 3602 ++ [0x6d, 0x7f, 0x6d, 0]
    send (← deploy Types (settings := limit mebibytes)) "nulls" (bytes (magic ++ start ++ (List.replicate 3600 type).flatten ++ [1, 1, 0]))
  -- Functions with 511 arguments take 60 MiB. An array that has grown to that size has room for 1,022, and then it would be 76.
  check (← types 68 ([0x6a] ++ many 0x7f ++ [0, 0])) == [.nat 0]
  -- With as many annotations it is 24 MiB, and would be 44. A function can have only one, but that is checked after all types have been read.
  expectReject "the type table is not well formed" (types 34 ([0x6a, 0, 0] ++ many 1))

test "values that are 7,200 levels deep" do
  -- This must not become less. Otherwise a new version of a canister could not read the state of the old one.
  let nest := nest 7200 1
  check (← ask (← deploy Types) "readNest" [.blob (padded nest (nest.size + 1))]) == [.text "a nest"]

test "sizes and indices with a million digits" do
  let types ← deploy Types
  /- To count down from such a number, or to write it into the error, would take more than the 5 billion instructions of a query.
  `start` comes before the number, `last` is its last digit, and `after` comes after it, again and again. -/
  let refuses (method : String) (start : List UInt8) (error : String) (last : UInt8 := 1) (after : Array UInt8 := #[0]) : TestM Unit := do
    let number := bytes (magic ++ start) ++ ⟨.replicate 900_000 255⟩ ++ bytes [last]
    expectReject error (send types method ((number ++ ⟨(Array.replicate 1_000_000 after).flatten⟩).extract 0 1_900_000))
  refuses "text" [0, 1, 0x71] ": about 2^6300000 bytes run past the end"
  refuses "blob" [1, 0x6d, 0x7b, 1, 0] "at byte 1900000: 1 bytes run past the end"
  refuses "principal" [0, 1, 0x68, 1] "a principal of about 2^6300000 bytes"
  -- The field `more`, which the canister does not know, comes before `known`.
  let known := message "(record { known : nat; more : vec nat })" [.recordOf [("known", .nat 7), ("more", .vec [])]]
  refuses "known" (known.toList.drop 4).dropLast.dropLast "at byte 1900000: LEB128 runs past the end"
  refuses "error" [1, 0x6b, 1, 5, 0x7f, 1, 0] "variant index about 2^6300000 "
  refuses "lists" [1, 0x6d, 0x7c, 2, 0, 0] "at byte 1900000: SLEB128 runs past the end"
  -- In the header: the numbers of types, of values and of fields, two opcodes, and the id of a field.
  refuses "nat" [] "at byte 1900000: SLEB128 runs past the end" (after := #[0x6e, 0x7d])
  refuses "nat" [0] "at byte 1900000: SLEB128 runs past the end"
  refuses "nat" [1, 0x6c] "at byte 1900000: SLEB128 runs past the end" (after := #[0, 0x7f])
  refuses "nat" [0, 1] "opcode about -2^6300000 where" (last := 0x7e)
  refuses "nat" [1] "opcode about 2^6300000 is"
  refuses "nat" [1, 0x6c, 1] "field id about 2^6300000 "

/-! ## What the values are -/

test "an upgrade needs no default values and no texts of conditions or parameters" do
  -- The types of `strict`, `below`, `beside`, `chain` and `tokens` in `canisters/Types.lean` have some that panic.
  let types ← deploy Types
  upgrade types
  check (← ask types "nat" [.nat 7]) == [.nat 7]

test "the values are the same in Lean" do
  -- The other tests do not see a mistake that the canister makes alike in reading and in writing. This one does.
  let types ← deploy Types
  let shows (integers : List Value) (text : String) : TestM Unit := do
    let numbers := .recordOf (["n8", "n16", "n32", "n64", "i8", "i16", "i32", "i64"].zip integers ++
      [("f32", .float32 (0.5 : Float32).toBits), ("f64", .float64 (-1.25 : Float).toBits), ("nat", .nat (10 ^ 30)), ("int", .int (-10 ^ 30)), ("bool", .bool true)])
    let error := .variantOf "GenericError" (.recordOf [("error_code", .nat 7), ("message", .text "why")])
    let account := .recordOf [("owner", .principalOf (principal! "ryjl3-tyaaa-aaaaa-aaaba-cai")), ("subaccount", .opt (.blob (hex! "01ab")))]
    let [.text shown] ← ask types "shown" [numbers, error, account] | fail "there is no text"
    check " ".intercalate (shown.splitToList (·.isWhitespace) |>.filter (!·.isEmpty)) ==
      s!"\{ {text}, f32 := 0.500000, f64 := -1.250000, nat := 1000000000000000000000000000000, int := -1000000000000000000000000000000, bool := true } " ++
      "TransferError.GenericError 7 \"why\" { owner := principal! \"ryjl3-tyaaa-aaaaa-aaaba-cai\", subaccount := some hex! \"01ab\" }"
  shows [.nat8 255, .nat16 65535, .nat32 4294967295, .nat64 18446744073709551615, .int8 (-128), .int16 (-32768), .int32 (-2147483648), .int64 (-9223372036854775808)]
    "n8 := 255, n16 := 65535, n32 := 4294967295, n64 := 18446744073709551615, i8 := -128, i16 := -32768, i32 := -2147483648, i64 := -9223372036854775808"
  -- All bytes of these differ, so that their order shows.
  shows [.nat8 0x12, .nat16 0x1234, .nat32 0x12345678, .nat64 0x123456789abcdef0, .int8 (-0x12), .int16 (-0x1234), .int32 (-0x12345678), .int64 (-0x123456789abcdef0)]
    s!"n8 := {0x12}, n16 := {0x1234}, n32 := {0x12345678}, n64 := {0x123456789abcdef0}, i8 := {-0x12}, i16 := {-0x1234}, i32 := {-0x12345678}, i64 := {-0x123456789abcdef0}"

test "a message that does not fit is refused, and says where" do
  let types ← deploy Types
  expectReject "arguments cannot be read…x: …record" (send types "account" (message "(text)" [.text "x"]))
  expectReject "arguments cannot be read…owner" (send types "account" (message "(record { owner : text })" [.recordOf [("owner", .text "x")]]))
  expectReject "not a Candid message" (send types "account" (bytes [1, 2, 3]))

/-! ## DFINITY's library for JavaScript -/

test "messages of DFINITY's library for JavaScript, with which web pages write them" do
  -- Each line of the file has a method, and a message in base64 with random values, which the method has to give back. `IDL.encode` of `@icp-sdk/core` 6.1.4
  -- has written these messages. If a method gets other types, its lines have to go, or new ones from there take their place.
  let types ← deploy Types
  let lines ← IO.FS.lines "Tests/PocketIC/messages.txt"
  check lines.size == 155
  for line in lines do
    let [method, text] := line.splitOn " " | fail s!"this is not a message: {line}"
    let some message := Base64.decode? text | fail s!"this is not base64: {line}"
    let call := send types method message
    check some (← call) == (call.decode message).toOption

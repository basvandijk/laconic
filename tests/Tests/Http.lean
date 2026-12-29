/-
The HTTP client with which `IC.PocketIC` speaks to its server, against a server that says exactly what the test wants.
-/
import IC.PocketIC.Http
import Std.Async.TCP
import Std.Async.Timer
import Std.Sync.CancellationToken

namespace Tests.Http

open IC.PocketIC Std.Async Std.Net

/-! ## A server -/

/-- What the server does when it has a request. -/
inductive Answer where
  /-- Sends these parts, with a short pause after each. -/
  | parts (parts : List ByteArray)
  /-- Sends this, and closes the connection. -/
  | last (part : ByteArray)
  /-- Nothing, not even receiving, until the test is over. -/
  | silence

/-- A request, once it is complete, or what has come before the connection was closed, or before it is `over`. -/
private partial def receive (socket : TCP.Socket.Client) (over : Std.CancellationToken) (found : ByteArray := .empty) : Async String := do
  let text := (String.fromUTF8? found).getD ""
  if let head :: body :: _ := text.splitOn "\r\n\r\n" then
    -- Node.js does not say that there is no body.
    let size := (head.splitOn "content-length: ")[1]?.bind fun rest => ((rest.splitOn "\r\n").headD "").toNat?
    if body.utf8ByteSize == size.getD 0 then return text
  match ← Selectable.one #[.case (socket.recvSelector 65536) fun bytes? => return bytes?, .case over.selector fun _ => return none] with
  | some bytes => receive socket over (found ++ bytes)
  | none => return text

/-- Runs a server that takes at most as many connections as there are lists, one after another, and gives at most these answers on each. Gives the
result of `act`, which gets the port, and all requests. (In any case it waits until the server is done, since a program never ends if one of its
threads still waits then.) -/
def serve (connections : List (List Answer)) (act : UInt16 → IO α) : IO (α × Array String) := do
  let server ← TCP.Socket.Server.mk
  server.bind (.v4 { addr := .ofParts 127 0 0 1, port := 0 })
  server.listen 16
  let over ← Std.CancellationToken.new
  let requests ← IO.asTask (prio := .dedicated) <| Async.block do
    let mut requests := #[]
    for answers in connections do
      let socket? ← Selectable.one #[.case server.acceptSelector fun socket => return some socket, .case over.selector fun _ => return none]
      let some socket := socket? | break
      socket.noDelay
      for answer in answers do
        let request ← if answer matches .silence then Selectable.one #[.case over.selector fun _ => return ""] else receive socket over
        if request.isEmpty then break
        requests := requests.push request
        match answer with
        | .parts parts => for part in parts do socket.send part; sleep 1
        | .last part => socket.send part; socket.shutdown
        | .silence => break
    return requests
  let result ← (act (← server.getSockName).port).toBaseIO
  over.cancel
  let requests ← IO.wait requests
  return (← IO.ofExcept result, ← IO.ofExcept requests)

/-! ## Answers -/

/-- An answer, and what the client should see in it. -/
structure Case where
  answer : String
  status : Nat := 200
  /-- One of its headers. -/
  header : Option (String × String) := none
  body : String := ""

def cases : List Case := [
  { answer := "HTTP/1.1 200 OK\r\nX-Time:  12:30 \r\nContent-Length: 5\r\n\r\nhello", header := some ("x-time", "12:30"), body := "hello" },
  { answer := "HTTP/1.1 409 Conflict\r\ncontent-length: 0\r\n\r\n", status := 409 },
  -- In chunks, whose sizes are hexadecimal, with what may stand after a size, and headers at the end.
  { answer := "HTTP/1.1 200 OK\r\nTransfer-Encoding: Chunked\r\n\r\n5\r\nhello\r\n0B ;a=b\r\n, wide\r\nwor\r\n2\r\nld\r\n0\r\nX-Last: 1\r\n\r\n", body := "hello, wide\r\nworld" },
  -- It has no body, and does not say so. Before it comes one that only says that there will be another.
  { answer := "HTTP/1.1 100 Continue\r\nx: y\r\n\r\nHTTP/1.1 204 No Content\r\n\r\n", status := 204 },
  -- This one has none either, but says how large it would be.
  { answer := "HTTP/1.1 304 Not Modified\r\ncontent-length: 5\r\n\r\n", status := 304 }]

/-- What is wrong with a response, if something is. -/
private def Case.compare (c : Case) (response : Http.Response) : Option String :=
  if response.status == c.status && response.text == c.body && c.header.all fun (name, value) => response.header? name == some value then none
  else some s!"for {c.answer.quote} the client gives {response.status}, {response.headers} and {response.text.quote}"

/-- Connects. After half a minute without what it waits for, the client has not understood an answer. -/
private def patient (port : UInt16) : IO Http.Connection := do
  let start ← IO.monoMsNow
  let whileWaiting : IO Unit := do if (← IO.monoMsNow) > start + 30000 then throw (.userError "the client waits for more than the server has sent")
  (Http.connect port whileWaiting).block

/-- The bytes of a text, in two parts. -/
private def cut (text : String) (i : Nat) : List ByteArray := let bytes := text.toUTF8; [bytes.extract 0 i, bytes.extract i bytes.size]

/-- The text of the error that `act` ends with. -/
private def errorOf (act : IO α) : IO String := do
  match ← act.toBaseIO with
  | .ok _ => return "no error"
  | .error e => return toString e

/-- The text of the error if `act` is all that the client does with a server that gives this answer. -/
private def errorFor (answer : Answer) (whileWaiting : IO Unit := return) (body : ByteArray := .empty) : IO String :=
  return (← serve [[answer]] fun port => errorOf do (← (Http.connect port whileWaiting).block).request "GET" "/" (body := body) |>.block).1

/-- Cut at any place, one answer after another on the same connection. -/
def inTwoParts (c : Case) : IO Unit := do
  let places := List.range (c.answer.utf8ByteSize + 1)
  discard <| serve [places.map fun i => .parts (cut c.answer i)] fun port => do
    let mut connection ← patient port
    for _ in places do
      let (response, next) ← (connection.request "GET" "/").block
      connection := next
      if let some wrong := c.compare response then throw (.userError wrong)

/-- If the connection ends before the answer does, that is an error at any place. -/
def broken (c : Case) : IO Unit := do
  for i in [0:c.answer.utf8ByteSize] do
    let error ← errorFor (.last (c.answer.toUTF8.extract 0 i))
    unless error.contains "closed the connection" do throw (.userError s!"if only {i} bytes of {c.answer.quote} come: {error}")

def wrong : List (String × String) := [
  ("HTTP/1.1 200 OK\r\n\r\n", "without a length"),
  ("SSH-2.0-OpenSSH\r\n", "not HTTP"),
  ("\r\n", "not HTTP"),
  ("HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n-5\r\n", "not the size of a chunk"),
  ("HTTP/1.1 " ++ "".pushn 'x' 70000, "a line without an end")]

def refused : IO Unit := do
  for (answer, expected) in wrong do
    let error ← errorFor (.last answer.toUTF8)
    unless error.contains expected do throw (.userError s!"for {(answer.take 100).toString.quote} the error should say \"{expected}\", but it is: {error}")

/-- A body of 5 MB comes in many parts. -/
def large : IO Unit := do
  let body : ByteArray := ⟨(Array.range 5_000_000).map (· * 7 |>.toUInt8)⟩
  let answer := .parts [s!"HTTP/1.1 200 OK\r\ncontent-length: {body.size}\r\n\r\n".toUTF8, body]
  let ((response, _), _) ← serve [[answer]] fun port => do ((← patient port).request "GET" "/").block
  unless response.body == body do throw (.userError s!"of 5 MB the client gives {response.body.size} bytes, or others")

/-- What the server gets. After a HEAD, its answer only says how large the body would be. -/
def requests : IO Unit := do
  let answer (size : Nat) := Answer.parts [s!"HTTP/1.1 200 OK\r\ncontent-length: {size}\r\n\r\n".toUTF8]
  let (_, found) ← serve [[answer 0, answer 5, answer 0]] fun port => do
    let connection ← patient port
    let (_, connection) ← (connection.request "POST" "/a?b" #[("host", "x"), ("content-type", "y")] "é\r\n".toUTF8).block
    let (_, connection) ← (connection.request "HEAD" "/").block
    discard <| (connection.request "GET" "/").block
  let empty := " / HTTP/1.1\r\ncontent-length: 0\r\n\r\n"
  unless found == #["POST /a?b HTTP/1.1\r\nhost: x\r\ncontent-type: y\r\ncontent-length: 4\r\n\r\né\r\n", "HEAD" ++ empty, "GET" ++ empty] do
    throw (.userError s!"the server got {found}")

/-- If nothing comes, or if the server does not take what it is sent, the client asks each second whether to wait any longer, until that is an
error. -/
def silence (size : Nat) : IO Unit := do
  let asked ← IO.mkRef 0
  let whileWaiting := do if (← asked.modifyGet fun n => (n + 1, n + 1)) ≥ 2 then throw (.userError "enough")
  let error ← errorFor .silence whileWaiting ⟨.replicate size 0⟩
  unless error == "enough" && (← asked.get) == 2 do throw (.userError s!"without an answer to {size} bytes, asked {← asked.get} times: {error}")

def client : IO Unit := do
  let tasks ← (cases.map inTwoParts ++ cases.map broken ++ [refused, large, requests, silence 0, silence 20_000_000]).mapM (IO.asTask (prio := .dedicated) ·)
  let results ← tasks.mapM (IO.wait ·)
  for result in results do IO.ofExcept result

end Tests.Http

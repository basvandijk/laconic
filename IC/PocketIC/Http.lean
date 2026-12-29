import Std.Async.TCP
import Std.Async.Timer

/-!
A small HTTP/1.1 client for `http://` addresses, on the sockets of `Std.Async`.

It is for servers on this computer: PocketIC, and its HTTP gateway.
-/

namespace IC.PocketIC.Http

open Std.Async Std.Net

/-- What a server has answered. -/
structure Response where
  status : Nat
  /-- With names in lower case. -/
  headers : Array (String × String)
  body : ByteArray

/-- The first header with this name. -/
def Response.header? (r : Response) (name : String) : Option String := (r.headers.find? (·.1 == name.toLower)).map (·.2)
/-- The body as a text, or "(not text)" if it is not UTF-8. -/
def Response.text (r : Response) : String := String.fromUTF8? r.body |>.getD "(not text)"

/-- A connection to a server, for one request after another. -/
structure Connection where
  socket : TCP.Socket.Client
  /-- What was received and not used yet. -/
  rest : ByteArray := .empty
  /-- This is done each second while one waits for the server. If it throws, that ends the waiting. -/
  whileWaiting : IO Unit

/-- Waits, and does `whileWaiting` each second until then. -/
private partial def waitFor (event : Selector α) (whileWaiting : IO Unit) : Async α := do
  let result? ← Selectable.one #[.case event fun a => return some a, .case (← Selector.sleep 1000) fun _ => return none]
  match result? with
  | some a => return a
  | none => whileWaiting; waitFor event whileWaiting

/-- That a task has finished. -/
private def finished (task : Task α) : Selector α where
  tryFn := do if ← IO.hasFinished task then return some task.get else return none
  registerFn waiter := discard <| IO.mapTask (t := task) fun a => waiter.race (return ()) (·.resolve (.ok a))
  unregisterFn := return

/-- Does something that waits for the server. -/
private def watched (act : Async α) (whileWaiting : IO Unit) : Async α := do
  Async.ofExcept (← waitFor (finished (← act.toIO)) whileWaiting)

/-- Connects to the server at this port of this computer. -/
def connect (port : UInt16) (whileWaiting : IO Unit := return) : Async Connection := do
  let socket ← TCP.Socket.Client.mk
  let reach : Async Unit := do
    try socket.connect (.v4 { addr := .ofParts 127 0 0 1, port })
    catch error => throw (.userError s!"the server at port {port} cannot be reached, so it has probably ended: {error}")
  watched reach whileWaiting
  socket.noDelay
  return { socket, whileWaiting }

private def chunkSize : UInt64 := 1024 * 1024

/-- Receives at most `size` bytes. -/
private def Connection.receive (c : Connection) (size : UInt64) : Async ByteArray := do
  let some bytes ← waitFor (c.socket.recvSelector size) c.whileWaiting | throw (.userError "the server has closed the connection")
  return bytes

/-- Where `\r\n` is, from `i`. -/
private partial def lineEnd? (bytes : ByteArray) (i : Nat) : Option Nat :=
  if h : i + 1 < bytes.size then if bytes[i] == 13 && bytes[i + 1] == 10 then some i else lineEnd? bytes (i + 1) else none

/-- A line, without its end. `searched`: so many bytes have no end of a line. -/
private partial def Connection.line (c : Connection) (searched : Nat := 0) : Async (String × Connection) := do
  match lineEnd? c.rest searched with
  | some i => return (String.fromUTF8? (c.rest.extract 0 i) |>.getD "", { c with rest := c.rest.extract (i + 2) c.rest.size })
  | none =>
    if c.rest.size > 65536 then throw (.userError "the server sends a line without an end")
    Connection.line { c with rest := c.rest ++ (← c.receive chunkSize) } (c.rest.size - 1)

private partial def Connection.headers (c : Connection) (found : Array (String × String) := #[]) : Async (Array (String × String) × Connection) := do
  let (line, c) ← c.line
  if line.isEmpty then return (found, c)
  match line.splitOn ":" with
  | name :: value => c.headers (found.push (name.trimAscii.toString.toLower, (":".intercalate value).trimAscii.toString))
  | [] => c.headers found

/-- `size` bytes. -/
private partial def Connection.bytes (c : Connection) (size : Nat) : Async (ByteArray × Connection) := do
  if c.rest.size == size then return (c.rest, { c with rest := .empty })
  if c.rest.size > size then return (c.rest.extract 0 size, { c with rest := c.rest.extract size c.rest.size })
  -- One array, with room for everything.
  let mut body := (ByteArray.emptyWithCapacity size) ++ c.rest
  while body.size < size do body := body ++ (← c.receive (min chunkSize (size - body.size).toUInt64))
  return (body, { c with rest := .empty })

private def hexadecimal (text : String) : Option Nat :=
  if text.isEmpty then none else text.foldl (init := some 0) fun n? c => do
    let n ← n?
    let c := c.toLower
    if c.isDigit then some (16 * n + (c.toNat - '0'.toNat)) else if 'a' ≤ c && c ≤ 'f' then some (16 * n + (c.toNat - 'a'.toNat + 10)) else none

private partial def Connection.chunks (c : Connection) (body : ByteArray := .empty) : Async (ByteArray × Connection) := do
  let (line, c) ← c.line
  let some size := hexadecimal (line.splitOn ";").head!.trimAscii.toString | throw (.userError s!"not the size of a chunk: {line}")
  if size == 0 then let (_, c) ← c.headers; return (body, c)
  let (bytes, c) ← c.bytes size
  let (_, c) ← c.line
  c.chunks (body ++ bytes)

/-- The status and headers of a response, after those that only say that it will come (1xx). -/
private partial def Connection.head (c : Connection) : Async (Nat × Array (String × String) × Connection) := do
  let (line, c) ← c.line
  let _ :: code :: _ := line.splitOn " " | throw (.userError s!"not HTTP: {line}")
  let some status := code.toNat? | throw (.userError s!"not HTTP: {line}")
  let (headers, c) ← c.headers
  if status / 100 == 1 then c.head else return (status, headers, c)

/-- Sends a request, and gives the response and the connection for the next one. It adds only the header `content-length`. The gateway also needs a
`host`, such as `<canister id>.localhost:<port>`. -/
def Connection.request (c : Connection) (method path : String) (headers : Array (String × String) := #[]) (body : ByteArray := .empty) :
    Async (Response × Connection) := do
  let mut head := s!"{method} {path} HTTP/1.1\r\n"
  for (name, value) in headers do head := head ++ s!"{name}: {value}\r\n"
  head := head ++ s!"content-length: {body.size}\r\n\r\n"
  let send : Async (Option IO.Error) := do
    try c.socket.sendAll (if body.isEmpty then #[head.toUTF8] else #[head.toUTF8, body]); return none
    catch e => return some e
  let failed? ← watched send c.whileWaiting
  -- A server that refuses a large request answers before it has all of it, and closes the connection.
  let (status, found, c) ← try c.head catch e => throw (failed?.getD e)
  let response : Response := { status, headers := found, body := .empty }
  if method == "HEAD" || status == 204 || status == 304 then return (response, c)
  if (response.header? "transfer-encoding").any (·.toLower == "chunked") then
    let (body, c) ← c.chunks
    return ({ response with body }, c)
  let some size := (response.header? "content-length").bind (·.toNat?) | throw (.userError "a response without a length")
  let (body, c) ← c.bytes size
  return ({ response with body }, c)

end IC.PocketIC.Http

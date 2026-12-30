import IC.Base64
import IC.Cbor
import IC.Management
import IC.PocketIC.Http
import IC.Sha256
import Lean.Data.Json
import Std.Sync.Mutex

/-!
A client for [PocketIC](https://github.com/dfinity/pocketic), a small Internet Computer in one program, for tests. It is modeled on DFINITY's
Rust crate `pocket-ic`: a program starts a server, makes instances on it, and calls the canisters that it installs there.

    let server ← PocketIC.Server.start
    let pic ← PocketIC.new server
    let greeter : Greeter := ⟨← pic.createCanister⟩
    let wasm ← IO.FS.readBinFile ".lake/build/canister/Main/main.wasm"
    pic.installCode greeter.canister wasm
    pic.update (greeter.setGreeting "Good morning")
    IO.println (← pic.query (greeter.greet "Lean"))
    server.stop

[The guide](https://basvandijk.github.io/laconic/guide.html#tests) has the rest of this program: where the type `Greeter` comes from, and how Lake
runs it.

If a canister or the network refuses a call, `status` and the functions whose names begin with `try` give the error, and the others throw it. That
a canister is not there, for example because it was deleted, is such an error too. All of them throw if the reply has another type, if an update
call is too large, or if an id belongs to no subnet of the instance. (For queries PocketIC has no limit.) A user has no cycles to send and sets no
time limit, so `withCycles` and `boundedWait` do nothing here.

Several tasks can use a server or an instance at the same time. Wait for all of them, with `IO.wait`, before you look at the first result, or end
the program with `IO.Process.exit`: if one still waits for an answer when the program is over, Lean 4.35 waits for ever, and does not even show the
error with which it has ended.
-/

namespace IC
namespace PocketIC

open Lean (Json ToJson toJson)

/-! ## The program -/

/-- The version for which this client was made, and which `install` installs, with its hashes. -/
private def release : String := include_str "../pocket-ic/release.json"

/-- The version for which this client was made. -/
def version : String := ((Json.parse release).bind (·.getObjValAs? String "version")).toOption.getD ""

/-- Installs PocketIC in Laconic's cache (`~/.cache/laconic` on Linux), unless it is there already, and gives the path of the program. This needs
Node.js. A `release` is the contents of a file like `pocket-ic/release.json` in Laconic's repository. Without one this installs `version`. -/
def install (release : String := release) : IO String := do
  let script := (include_str "../pocket-ic/install.mjs") ++
    s!"install({release}).then(console.log, error => \{ console.error(error.message); process.exitCode = 1; });"
  let child ← IO.Process.spawn { cmd := "node", args := #["--input-type=module", "--eval", script], stdin := .null, stdout := .piped }
  let program := (← child.stdout.readToEnd).trimAscii.toString
  if (← child.wait) != 0 then
    throw <| .userError s!"PocketIC could not be installed (see above). Put `pocket-ic` {version} in the PATH, or its place in POCKET_IC_BIN"
  return program

/-- What a program says about its version, or why it does not run. -/
private def versionOf (program : String) : BaseIO (Except String String) := do
  match ← (IO.Process.output { cmd := program, args := #["--version"] }).toBaseIO with
  | .ok { exitCode := 0, stdout, .. } => return .ok stdout.trimAscii.toString
  | .ok output => return .error output.stderr.trimAscii.toString
  | .error e => return .error (toString e)

/-- Whether this client can use a program that says this about its version. The interface can change with the first number. -/
private def fits (found : String) : Bool := found.startsWith s!"pocket-ic-server {(version.splitOn ".").head!}."

/-! ## The server -/

private abbrev guardStdio : IO.Process.StdioConfig := { stdin := .piped, stdout := .null, stderr := .null }

/-- Runs a server until this script gets a line, or its input is closed. The latter happens if the program that started it is killed. A server
that has failed may ignore a friendly signal, so a second one follows. When the server has ended, in this way or by itself, the file `ended` says
so. Then the script waits for one more line, or the end of its input, and removes the server's directory, which is `$0`. (It has no child any more
when it reads that line: dash 0.5.13 can wait for ever if one ends at that time.) If a part of the server crashes, it leaves no core dump. -/
private def guardScript := "
ulimit -c 0
exec 3<&0
\"$@\" </dev/null >/dev/null 2>>\"$0/stderr\" 3<&- & server=$!
(read -r line <&3; kill \"$server\"; sleep 3; kill -9 \"$server\") & killer=$!
wait \"$server\"; kill \"$killer\"; wait \"$killer\"; : >\"$0/ended\"
read -r line <&3
rm -rf \"$0\""

/-- A PocketIC server: a process that runs any number of instances. -/
structure Server where
  port : UInt16
  /-- Connections that no request uses. -/
  idle : Std.Mutex (Array Http.Connection)
  /-- Not the server itself, but a script that ends it and removes its files. None if another process has started the server. -/
  guard? : Option (IO.Process.Child guardStdio)
  /-- What belongs to this server: its port, the state of its instances, and its log. -/
  directory : System.FilePath
  /-- So many bytes of the log are older than the instance that this value is for. What failed then does not matter to it. -/
  old : Nat := 0

private def logFile (directory : System.FilePath) : System.FilePath := directory / "stderr"

private def logOf (directory : System.FilePath) (old : Nat := 0) : BaseIO String := do
  let .ok bytes ← (IO.FS.readBinFile (logFile directory)).toBaseIO | return ""
  let bytes := bytes.extract old bytes.size
  return (String.fromUTF8? bytes).getD (String.fromUTF8! ⟨bytes.data.map fun byte => if byte < 128 then byte else '?'.toUInt8⟩)

/-- What the canisters of all instances have printed, with their ids and the time, and what the server says about itself. -/
def Server.log (server : Server) : BaseIO String := logOf server.directory

/-- The first panic in the log, and what follows it there. One kind does not count: an instance that is deleted while an HTTP request of a canister is
on its way can leave it behind, and it harms nobody. -/
private def Server.panic? (server : Server) : BaseIO (Option String) := do
  let lines := (← logOf server.directory server.old).splitOn "\n"
  let first? := (lines.zip lines.tail).findIdx? fun (line, next) =>
    line.startsWith "thread '" && line.contains "panicked at" && !next.startsWith "The sender was dropped before sending the message"
  let some first := first? | return none
  let panic := "\n".intercalate ((lines.drop first).take 10)
  unless panic.contains "SUN_LEN" do return some panic
  return some s!"{panic}\nThe name of {server.directory} is too long for the sockets that PocketIC makes there (see TMPDIR)."

/-- Ends a server, and removes its directory. This throws nothing, since that could hide the error because of which somebody stops the server. -/
private def stopGuard (guard : IO.Process.Child guardStdio) (directory : System.FilePath) : BaseIO Unit := do
  discard (do guard.stdin.putStr "stop\nstop\n"; guard.stdin.flush : IO Unit).toBaseIO
  -- An error means that this was done before.
  let .ok _ ← guard.wait.toBaseIO | return
  -- Now all is gone, unless somebody has killed the script.
  discard guard.kill.toBaseIO
  discard (IO.FS.removeDirAll directory).toBaseIO

/-- Starts a server: the program that `POCKET_IC_BIN` names, or `pocket-ic` in the `PATH` if the first number of its version is that of `version`,
or else the one that `install` gives. -/
def Server.start : IO Server := do
  let program ← match ← IO.getEnv "POCKET_IC_BIN" with
    | none | some "" => if (← versionOf "pocket-ic").toOption.any fits then pure "pocket-ic" else install
    | some program => pure program
  match ← versionOf program with
  | .ok found => unless fits found do IO.eprintln s!"Laconic's client was made for PocketIC {version}, and {program} is {found}"
  | .error e => throw (.userError s!"{program} does not run, or is not PocketIC (POCKET_IC_BIN can name another one): {e}")
  -- Lean 4.35 crashes in `createTempDir` if this directory is not there.
  let place := (← ["TMPDIR", "TMP", "TEMP", "TEMPDIR"].findSomeM? fun name => (IO.getEnv name : IO _)).getD "/tmp"
  unless ← System.FilePath.isDir place do throw (.userError s!"PocketIC needs a directory for its files, and there is no {place} (see TMPDIR)")
  let directory ← try IO.FS.createTempDir
    catch e => throw (.userError s!"PocketIC needs a directory for its files, and none can be made in {place} (see TMPDIR): {e}")
  IO.FS.createDir (directory / "state")
  let portFile := directory / "port"
  let guard ← IO.Process.spawn {
    toStdioConfig := guardStdio
    -- Then the Ctrl-C that is for this program does not reach it.
    setsid := true
    env := #[("TMPDIR", some (directory / "state").toString)]
    cmd := "sh"
    -- The script ends the server. If somebody kills the script, the server ends after a month without requests. (Otherwise after a minute.)
    args := #["-c", guardScript, directory.toString, program, "--port-file", portFile.toString, "--ttl", "2592000"]
  }
  for _ in [0:6000] do
    if ← portFile.pathExists then
      let text ← IO.FS.readFile portFile
      if text.endsWith "\n" then if let some port := text.trimAscii.toNat? then
        return { port := port.toUInt16, idle := ← Std.Mutex.new #[], guard? := some guard, directory }
    if ← (directory / "ended").pathExists then break
    IO.sleep 10
  let log ← logOf directory
  stopGuard guard directory
  let why := if log.trimAscii.isEmpty then s!"It has not said why. Perhaps there is no room in {directory}." else (log.drop (log.length - 4000)).toString
  throw (.userError s!"PocketIC did not start.\n{why}")

/-- Ends the server, and removes what belongs to it, also its log. If nobody does this, the server ends with the program, or already after the last
use of this value. So a program that starts a server for others has to do this when they are done. -/
def Server.stop (server : Server) : IO Unit := do
  if let some guard := server.guard? then stopGuard guard server.directory

/-- A server that another process has started, and will end. -/
def Server.attach (port : UInt16) (directory : System.FilePath) : BaseIO Server := return { port, idle := ← Std.Mutex.new #[], guard? := none, directory }

/-- Sends a request, on a connection that is free. `whileWaiting` is done each second until the answer is there; if it throws, that ends the
waiting. -/
def Server.request (server : Server) (method path : String) (body : ByteArray := .empty) (whileWaiting : IO Unit := return) : IO Http.Response := do
  -- With this time the server answers when it is done, and not before.
  let headers := #[("host", "127.0.0.1"), ("processing-timeout-ms", "3600000")] ++ if body.isEmpty then #[] else #[("content-type", "application/json")]
  let free ← server.idle.atomically (modifyGet fun idle => (idle.back?, idle.pop))
  let connection ← match free with
    | some connection => pure { connection with whileWaiting }
    | none => (Http.connect server.port whileWaiting).block
  let (response, connection) ← (connection.request method path headers body).block
  -- After another error than 409, "busy", the server may close the connection.
  if response.status < 400 || response.status == 409 then server.idle.atomically (modify (·.push connection))
  return response

/-! ## Instances -/

/-- A group of nodes, all of which run the same canisters. -/
structure Subnet where
  id : Principal
  /-- `Application`, `NNS` or `II`. -/
  kind : String
  deriving Inhabited

/-- How many nodes PocketIC gives to a subnet of this kind. -/
def Subnet.nodes (subnet : Subnet) : Nat := match subnet.kind with
  | "NNS" => 40
  | "II" | "Fiduciary" | "SNS" => 34
  | _ => 13

end PocketIC

/-- An instance of the Internet Computer. -/
structure PocketIC where
  server : PocketIC.Server
  id : Nat
  /-- The subnets that it began with, in no particular order. PocketIC can add others, for canisters that get a certain id: `subnetsNow` has all
  of them. -/
  subnets : Array PocketIC.Subnet
  /-- What to do before each request, and at least each second until its answer is there, given its path, such as `/update/tick`. If this throws,
  nobody waits for the answer any more. `delete` does not do this, but has a `limit`. -/
  whileWaiting : String → IO Unit := fun _ => return

namespace PocketIC

open Lean (Json ToJson toJson)

/-- Why a call has no reply. -/
structure RejectResponse where
  /-- One of a few names, such as `CanisterError`. -/
  rejectCode : String
  rejectMessage : String
  /-- A name that says more, such as `CanisterCalledTrap`. -/
  errorCode : String
  /-- Whether the nodes of the subnet have agreed on this. They have not if the call is a query, or if it was refused when it was sent. -/
  certified : Bool
  deriving Repr, Inhabited

/-- The name of the error and its message, without the general advice that the replica puts after it. -/
instance : ToString RejectResponse where
  toString r :=
    let lines := (r.rejectMessage.splitOn "\n").filter fun line => (line.splitOn "See documentation: https://").length == 1
    s!"{r.errorCode}: {"\n".intercalate lines}"

private def field [Lean.FromJson α] (json : Json) (name : String) : IO α := IO.ofExcept (json.getObjValAs? α name)

/-- A JSON object as bytes. -/
private def bytesOf (json : Json) : ByteArray := json.compress.toUTF8

/-- As `Server.ask`, for an answer of any kind. -/
private def Server.respond (server : Server) (method path : String) (body : ByteArray := .empty) (whileWaiting : IO Unit := return) : IO Http.Response := do
  let looked ← IO.mkRef (← IO.monoMsNow)
  let whileWaiting := do
    whileWaiting
    -- An operation that has panicked is never finished, and no answer says so, only the log. But the panic can also be that of another instance.
    -- So this only looks for one after 10 seconds, and then every 10 seconds.
    let now ← IO.monoMsNow
    if now > (← looked.get) + 10000 then
      looked.set now
      if (← server.panic?).isSome then throw (.userError "PocketIC does not answer")
  let attempt := do whileWaiting; server.request method path body whileWaiting
  let response ← try
      let mut response ← attempt
      while response.status == 409 do
        -- Not longer: between the calls of another task, the instance can be free for only a moment.
        IO.sleep 2
        response ← attempt
      pure response
    catch e =>
      -- If the server has ended, a new connection says so. (One that hangs may take no more connections. Then the error stays as it is.)
      let e := match ← ((Http.connect server.port (throw e)).block).toBaseIO with | .ok _ => e | .error e => e
      let some panic ← server.panic? | throw e
      throw (.userError s!"{e}\nSomething in PocketIC has failed:\n{panic}")
  unless response.status == 200 || response.status == 201 do throw <| .userError s!"PocketIC {method} {path}: HTTP {response.status} {response.text}"
  return response

/-- Sends a request, again and again as long as the instance does something else. If the server refuses it, this throws. `whileWaiting` is as in
`Server.request`, and also done before each attempt. -/
def Server.ask (server : Server) (method path : String) (body : ByteArray := .empty) (whileWaiting : IO Unit := return) : IO Json := do
  let response ← server.respond method path body whileWaiting
  if response.body.isEmpty then return .null
  IO.ofExcept (Json.parse response.text)

/-- Sends a POST request to this instance. This is for what has no function here, such as `/update/add_cycles`. In `dfinity/ic`, the file
`rs/pocket_ic_server/src/state_api/routes.rs` has all paths, and `packages/pocket-ic/src/common/rest.rs` what one sends there. Ids and bytes are in
base64 (`IC.Base64.encode`). -/
def post (pic : PocketIC) (path : String) (body : Json := .mkObj []) : IO Json :=
  pic.server.ask "POST" s!"/instances/{pic.id}{path}" (bytesOf body) (pic.whileWaiting path)
/-- Sends a GET request to this instance. This is for what has no function here, such as `/read/topology`. -/
def get (pic : PocketIC) (path : String) : IO Json := pic.server.ask "GET" s!"/instances/{pic.id}{path}" (whileWaiting := pic.whileWaiting path)

private def subnetSpec : Json := .mkObj [("state_config", "New"), ("instruction_config", "Production")]

/-- What an instance has. If you say nothing, that is one subnet for applications. -/
structure Config where
  /-- How many subnets for applications. -/
  applicationSubnets : Nat := 1
  /-- Also an empty subnet for the system's own canisters, such as the ICP ledger. -/
  nns := false
  /-- Also the subnet that has threshold keys with the name `key_1`. Canisters on other subnets can use them too. -/
  ii := false
  /-- Also what the real network does not have yet. -/
  betaFeatures := false

private def subnetsIn (topology : Json) : IO (Array Subnet) := do
  let .ok (.obj subnets) := topology.getObjVal? "subnet_configs" | throw (.userError s!"no topology: {topology.compress}")
  subnets.toArray.mapM fun (id, config) => do
    let some id := Principal.ofText? id | throw (.userError s!"not a principal: {id}")
    return { id, kind := (config.getObjValAs? String "subnet_kind").toOption.getD "" : Subnet }

/-- The subnets that there are now, in no particular order. -/
def subnetsNow (pic : PocketIC) : IO (Array Subnet) := do subnetsIn (← pic.get "/read/topology")

/-- The public key of the root subnet, with which clients check certificates (`IC.Certificate.publicKey` reads it). The real network has another
one, `IC.Certificate.mainnetKey`. -/
def rootKey (pic : PocketIC) : IO ByteArray := do
  let path := "/api/v2/status"
  let response ← pic.server.respond "GET" s!"/instances/{pic.id}{path}" (whileWaiting := pic.whileWaiting path)
  if let .ok (.map entries) := Cbor.decode response.body then if let some (.bytes key) := entries.lookup "root_key" then return key
  throw (.userError "PocketIC does not say what its root key is")

/-- Makes an instance. Its clock begins at a time in May 2021. Unless somebody moves it, it moves by a nanosecond in each round. `whileWaiting` is
that of the instance (see `PocketIC.whileWaiting`), and is also done until there is one, for the path `/instances`. -/
def new (server : Server) (config : Config := {}) (whileWaiting : String → IO Unit := fun _ => return) : IO PocketIC := do
  let server := { server with old := match ← (logFile server.directory).metadata.toBaseIO with | .ok data => data.byteSize.toNat | .error _ => 0 }
  let answer ← server.ask "POST" "/instances" (whileWaiting := whileWaiting "/instances") <| bytesOf <| .mkObj [
    -- The real network makes canisters wait that are installed again and again.
    ("icp_config", .mkObj <| ("canister_execution_rate_limiting", "Disabled") :: if config.betaFeatures then [("beta_features", "Enabled")] else []),
    ("subnet_config_set", .mkObj <|
    [("system", .arr #[]), ("cloud_engine", .arr #[]), ("verified_application", .arr #[]), ("application", .arr (.replicate config.applicationSubnets subnetSpec))] ++
    (if config.nns then [("nns", subnetSpec)] else []) ++ (if config.ii then [("ii", subnetSpec)] else []))]
  match answer.getObjVal? "Created" with
  | .ok created =>
    return { server, id := ← field created "instance_id", subnets := ← subnetsIn (← field created "topology"), whileWaiting }
  | .error _ => throw (.userError s!"PocketIC made no instance: {answer.compress}")

/-- Ends the instance. This waits for what is on its way: up to 10 seconds for a page in its gateway and, after `makeLive`, up to 30 for an HTTP
request of a canister. Meanwhile PocketIC makes no other instance, and once somebody has asked for one, all instances wait. An instance that has
failed may never end, so after `limit` milliseconds this throws an error. -/
def delete (pic : PocketIC) (limit : Nat := 40000) : IO Unit := do
  let start ← IO.monoMsNow
  let ask (method path : String) : IO Unit := discard <| pic.server.ask method s!"/instances/{pic.id}{path}"
    (whileWaiting := do if (← IO.monoMsNow) > start + limit then throw (.userError "the instance does not end"))
  -- The deletion does this too. But if an HTTP request of a canister is on its way then, all of PocketIC 16 often stands still for five minutes.
  -- (With 16 such deletions at the same time it still does, since each of them blocks one of its 16 threads.)
  ask "POST" "/stop_progress"
  ask "DELETE" ""

/-! ### Messages -/

private def base64 (bytes : ByteArray) : Json := .str (Base64.encode bytes)

/-- What a user has attached to a message, and the canister that has signed it. `callerInfo` gives both to the callee. -/
structure SenderInfo where
  signer : Principal
  info : ByteArray

/-- Who sends a message, and what comes with it. If you name nobody, that is the anonymous user. A test can make up others:
`(Principal.ofBytes? ⟨#[1]⟩).get!` is one. -/
structure Sender where
  principal : Principal := .anonymous
  info? : Option SenderInfo := none

/-- A user who does not say who they are. -/
def Sender.anonymous : Sender := {}
/-- A principal can be given as the sender. -/
instance : Coe Principal Sender := ⟨({ principal := · })⟩

/-- Where a message to the management canister goes. This is only needed if its argument has no field `canister_id`. -/
inductive Effective where
  | subnet (id : Principal)
  | canister (id : Principal)

private def Effective.json : Effective → Json
  | .subnet id => .mkObj [("SubnetId", base64 id.bytes)]
  | .canister id => .mkObj [("CanisterId", base64 id.bytes)]

private def message (canister : Principal) (method : String) (argument : ByteArray) (sender : Sender) (effective? : Option Effective := none) : Json :=
  .mkObj <| [("sender", base64 sender.principal.bytes), ("canister_id", base64 canister.bytes), ("method", .str method), ("payload", base64 argument),
    ("effective_principal", (effective?.map (·.json)).getD "None")] ++
    sender.info?.toList.map fun info => ("sender_info", .mkObj [("info", base64 info.info), ("signer", base64 info.signer.bytes)])

private def result (json : Json) : IO (Except RejectResponse Json) := do
  match json.getObjVal? "Ok" with
  | .ok value => return .ok value
  | .error _ =>
    let .ok error := json.getObjVal? "Err" | throw (.userError s!"unexpected: {json.compress}")
    let rejectMessage ← field error "reject_message"
    let certified ← field error "certified"
    return .error { rejectMessage, certified, rejectCode := (error.getObjValAs? String "reject_code").toOption.getD "", errorCode := (error.getObjValAs? String "error_code").toOption.getD "" }

private def replyBytes (json : Json) : IO ByteArray := do
  let some bytes := json.getStr?.toOption.bind Base64.decode? | throw (.userError "a reply that is not base64")
  return bytes

/-- A message that was sent and whose answer will be of type `α`. -/
structure Message (α : Type) where
  id : Json
  decode : ByteArray → Except String α

private def decoderOf (call : Call α) (reply : ByteArray) : Except String α :=
  (call.decode reply).mapError (s!"the reply of `{call.method}` is not what was expected: {·}")

private def decoded (decode : ByteArray → Except String α) (reply : Except RejectResponse Json) : IO (Except RejectResponse α) := do
  match reply with
  | .error e => return .error e
  | .ok json => return .ok (← IO.ofExcept (decode (← replyBytes json)))

/-- Sends an update call, and does not wait for its answer. Gives the error if the network does not take it. -/
def trySubmit (pic : PocketIC) (call : Call α) (sender : Sender := {}) (effective? : Option Effective := none) : IO (Except RejectResponse (Message α)) := do
  let sent ← result (← pic.post "/update/submit_ingress_message" (message call.callee call.method call.argument sender effective?))
  return sent.map fun id => { id, decode := decoderOf call }

/-- The answer to a message, if there is one already. -/
def status (pic : PocketIC) (m : Message α) : IO (Option (Except RejectResponse α)) := do
  match ← pic.post "/read/ingress_status" (.mkObj [("raw_message_id", m.id)]) with
  | .null => return none
  | json => return some (← decoded m.decode (← result json))

/-- Whether time and rounds pass by themselves, as after `makeLive`. -/
def isLive (pic : PocketIC) : IO Bool := return (← pic.get "/auto_progress") == .bool true

/-- Waits for the answer to a message, and makes the rounds that this needs. After 100 rounds it throws an error, and one can wait again. In a
live instance it waits for up to 15 minutes. -/
def tryAwait (pic : PocketIC) (m : Message α) : IO (Except RejectResponse α) := do
  let start ← IO.monoMsNow
  try decoded m.decode (← result (← pic.post "/update/await_ingress_message" m.id))
  catch e =>
    unless (toString e).contains "after 100 rounds" do throw e
    -- In a live instance they are over before a web server can answer. But there others follow by themselves.
    unless ← pic.isLive do throw e
    while (← IO.monoMsNow) < start + 15 * 60 * 1000 do
      if let some answer ← pic.status m then return answer
      IO.sleep 20
    throw e

/-- Sends an update call, and waits for its answer. Gives the error if the call is refused. -/
def tryUpdate (pic : PocketIC) (call : Call α) (sender : Sender := {}) (effective? : Option Effective := none) : IO (Except RejectResponse α) := do
  match ← pic.trySubmit call sender effective? with
  | .ok m => pic.tryAwait m
  | .error e => return .error e

/-- Sends a query call. Gives the error if it is refused. -/
def tryQuery (pic : PocketIC) (call : Call α) (sender : Sender := {}) : IO (Except RejectResponse α) := do
  decoded (decoderOf call) (← result (← pic.post "/read/query" (message call.callee call.method call.argument sender)))

private def orThrow [ToString ε] : Except ε α → IO α
  | .ok a => return a
  | .error e => throw (.userError (toString e))

/-- Sends an update call, and does not wait for its answer. Throws if the network does not take it. -/
def submit (pic : PocketIC) (call : Call α) (sender : Sender := {}) (effective? : Option Effective := none) : IO (Message α) := do orThrow (← pic.trySubmit call sender effective?)
/-- Waits for the answer to a message, as `tryAwait`. Also throws if the call is refused. -/
def await (pic : PocketIC) (m : Message α) : IO α := do orThrow (← pic.tryAwait m)
/-- Sends an update call, and waits for its answer. Throws if the call is refused. This is also for those functions of `IC.Management` that users
may call: `pic.update (Management.stopCanister { canister_id := c })`. But `fetchCanisterLogs` and `canisterInfo` need `query`. -/
def update (pic : PocketIC) (call : Call α) (sender : Sender := {}) (effective? : Option Effective := none) : IO α := do orThrow (← pic.tryUpdate call sender effective?)
/-- Sends a query call. Throws if it is refused. -/
def query (pic : PocketIC) (call : Call α) (sender : Sender := {}) : IO α := do orThrow (← pic.tryQuery call sender)

/-! ### Time -/

/-- One round: the network works on messages, and on the timers that are due. An update call that somebody waits for has its rounds by itself. -/
def tick (pic : PocketIC) : IO Unit := discard <| pic.post "/update/tick"
/-- The time of the instance, in nanoseconds since 1970. -/
def time (pic : PocketIC) : IO Nat := do field (← pic.get "/read/get_time") "nanos_since_epoch"
/-- Sets the clock (an earlier time is an error). Then `tick`: only after that queries see the new time, and timers run that are due. If the clock
moves by more than 5 minutes, a message that had no round yet is lost. So is an answer that is there already, even if `status` has shown it:
`await` it first. -/
def setTime (pic : PocketIC) (nanos : Nat) : IO Unit := discard <| pic.post "/update/set_time" (.mkObj [("nanos_since_epoch", toJson nanos)])
/-- Moves the clock on: `pic.advanceTime (days 1)`. Then `tick`, as after `setTime`. -/
def advanceTime (pic : PocketIC) (nanos : Nat) : IO Unit := do pic.setTime ((← pic.time) + nanos)

/-! ### Canisters -/

/-- How many cycles a canister has. -/
def cycles (pic : PocketIC) (canister : Principal) : IO Nat := do field (← pic.post "/read/get_cycles" (.mkObj [("canister_id", base64 canister.bytes)])) "cycles"

/-- The whole stable memory. -/
def stableMemory (pic : PocketIC) (canister : Principal) : IO ByteArray := do
  replyBytes (← field (← pic.post "/read/get_stable_memory" (.mkObj [("canister_id", base64 canister.bytes)])) "blob")

/-- Makes a canister. Unless `settings` name other controllers, its only one is the `sender`. If you name none, that is the anonymous user, whom
`requireController` then lets pass. A certain id (`id?`) has to be one of mainnet, and no other canister may have it. Such an id belongs to one
subnet, so do not name another. If that is the NNS, as for the ICP ledger, the instance needs `nns := true`. PocketIC adds all others by itself. -/
def createCanister (pic : PocketIC) (cycles : Nat := 1_000_000_000_000_000) (settings : Option Management.CanisterSettings := none) (sender : Sender := {})
    (subnet? id? : Option Principal := none) : IO Principal := do
  let call := Management.provisionalCreateCanisterWithCycles { amount := some cycles, settings, specified_id := id? }
  return (← pic.update call sender (subnet?.map .subnet)).canister_id

/-- As `installCode`, but gives the error if this is refused. -/
def tryInstallCode (pic : PocketIC) (canister : Principal) (wasm : ByteArray) (arg : ByteArray := encodeCandid ()) (mode : Management.CanisterInstallMode := .install)
    (sender : Sender := {}) : IO (Except RejectResponse Unit) := ExceptT.run do
  let send {α : Type} (call : Call α) : ExceptT RejectResponse IO α := pic.tryUpdate call sender (some (.canister canister))
  -- A message has at most 2 MiB. A larger module goes in pieces.
  if wasm.size + arg.size < 2_000_000 then send (Management.installCode { mode, canister_id := canister, wasm_module := wasm, arg }) else
  send (Management.clearChunkStore { canister_id := canister })
  let piece := 1024 * 1024
  let chunk_hashes_list ← (Array.range ((wasm.size + piece - 1) / piece)).mapM fun i =>
    send (Management.uploadChunk { canister_id := canister, chunk := wasm.extract (i * piece) ((i + 1) * piece) })
  send (Management.installChunkedCode { mode, target_canister := canister, chunk_hashes_list, wasm_module_hash := sha256 wasm, arg })

/-- Installs a module, which can be a compressed one. `arg` is for `canister_init` or `post_upgrade`: `encodeCandid settings`, or
`encodeCandid args(a, b)` for two values. The `sender` has to be a controller. -/
def installCode (pic : PocketIC) (canister : Principal) (wasm : ByteArray) (arg : ByteArray := encodeCandid ()) (mode : Management.CanisterInstallMode := .install)
    (sender : Sender := {}) : IO Unit := do orThrow (← pic.tryInstallCode canister wasm arg mode sender)

/-! ### HTTP requests of canisters -/

/-- Which nodes make an HTTP request. -/
inductive Replication where
  /-- All, and they have to agree on the response. -/
  | full
  /-- One. -/
  | single
  /-- So many nodes. The canister gets at least `min` of their responses, and at most `max`. -/
  | flexible (nodes min max : Nat)
  deriving Repr, BEq

/-- An HTTP request that a canister has made and that nobody has answered yet. -/
structure Outcall where
  subnet : Principal
  requestId : Json
  url : String
  method : String
  headers : Array (String × String)
  body : ByteArray
  maxResponseBytes : Option Nat
  replication : Replication

private def replicationOf (json : Json) : IO Replication := do
  match json with
  | .str "FullyReplicated" => return .full
  | .str "NonReplicated" => return .single
  | _ =>
    let flexible : Json ← field json "Flexible"
    return .flexible (← field flexible "total_requests") (← field flexible "min_responses") (← field flexible "max_responses")

/-- The HTTP requests that wait for an answer. That of a canister is there after two rounds. Its method has no reply before somebody has answered,
so `update` would wait in vain:

    let sent ← pic.submit shop.price
    pic.tick; pic.tick
    for outcall in ← pic.outcalls do
      pic.answer outcall #[.reply "12.50".toUTF8]
    let price ← pic.await sent
-/
def outcalls (pic : PocketIC) : IO (Array Outcall) := do
  let .arr requests ← pic.get "/read/get_canister_http" | throw (.userError "no list of HTTP requests")
  requests.mapM fun r => do
    let headers ← (← field (α := Array Json) r "headers").mapM fun h => return (← field h "name", ← field h "value")
    let body ← replyBytes (← field r "body")
    let some subnet := Principal.ofBytes? (← replyBytes (← field (← field (α := Json) r "subnet_id") "subnet_id")) | throw (.userError "a request of no subnet")
    let requestId ← field r "request_id"
    let url ← field r "url"
    let method ← field (α := String) r "http_method"
    let replication ← replicationOf (← field r "replication")
    return { subnet, requestId, url, method, headers, body, replication, maxResponseBytes := (r.getObjValAs? Nat "max_response_bytes").toOption }

/-- What a node gets from a web server. -/
inductive HttpResponse where
  /-- What the server has sent. If this is larger than the request's `maxResponseBytes`, or than 2 MB if it has none, the request fails, as it does on
  the network. -/
  | reply (body : ByteArray := .empty) (status : Nat := 200) (headers : Array (String × String) := #[])
  /-- Nothing, for example because the server cannot be reached. -/
  | reject (message : String)
  deriving Inhabited

/-- A response to this request, as PocketIC takes it. PocketIC does not look at the size: a canister would get what is a little too large, and with much
more the whole instance would fail. So this does what a node of the network does then, with the same words. -/
private def HttpResponse.json (request : Outcall) : HttpResponse → Json
  | reply body status headers =>
    let limit := request.maxResponseBytes.getD 2_000_000
    let size := headers.foldl (fun size (name, value) => size + name.utf8ByteSize + value.utf8ByteSize) 0
    -- `SYS_FATAL`
    if size > limit then rejected 1 s!"Header size exceeds specified response size limit {limit}"
    else if size + body.size > limit then rejected 1 s!"Http body exceeds size limit of {limit} bytes."
    else .mkObj [("CanisterHttpReply", .mkObj [("status", toJson status), ("body", base64 body),
      ("headers", .arr (headers.map fun (name, value) => .mkObj [("name", .str name), ("value", .str value)]))])]
  -- `SYS_TRANSIENT`, as if there was no connection.
  | reject message => rejected 2 message
where
  rejected (code : Nat) (message : String) : Json := .mkObj [("CanisterHttpReject", .mkObj [("reject_code", code), ("message", .str message)])]

/-- Gives PocketIC the responses to a request. -/
private def mock (pic : PocketIC) (path : String) (request : Outcall) (responses : List (String × Json)) : IO Unit := do
  try discard <| pic.post path <| .mkObj <|
    [("subnet_id", .mkObj [("subnet_id", base64 request.subnet.bytes)]), ("request_id", request.requestId)] ++ responses
  catch e =>
    unless (toString e).contains "InvalidCanisterHttpRequestId" do throw e
    throw (.userError s!"the canister does not wait for an answer to {request.method} {request.url} any more. Either it has one, or the request has \
      timed out, which it does after a minute by the instance's clock")

/-- Answers a request with the response that each node gets: one for all, or as many as the subnet has nodes. If they differ too much, the
request fails. The canister goes on in the second round after the answer. `await` makes these rounds; if a timer made the request, `tick` twice. -/
def answer (pic : PocketIC) (request : Outcall) (responses : Array HttpResponse) : IO Unit := do
  let some first := responses[0]? | throw (.userError "an answer needs a response: `.reject` if there is none")
  pic.mock "/update/mock_canister_http" request
    [("response", first.json request), ("additional_responses", .arr ((responses.extract 1).map (·.json request)))]

/-- Answers a flexible request with the responses that its nodes get, at most one for each. Then the canister goes on as after `answer`. If fewer
than `min` nodes get a `.reply`, give a `.reject` for each of the others. Otherwise the canister waits until the request times out, which is a
minute later by the instance's clock, and nobody can answer it again. -/
def answerFlexible (pic : PocketIC) (request : Outcall) (responses : Array HttpResponse) : IO Unit :=
  pic.mock "/update/mock_flexible_canister_http" request [("responses", .arr (responses.map (·.json request)))]

/-! ### A web browser's view -/

/-- Opens an HTTP gateway for web browsers, and gives its port. The pages of a canister are at `http://<canister id>.localhost:<port>/`. The
gateway goes by the clock of this computer, so the clock of the instance has to show about the same time, and somebody has to `tick`. `makeLive`
does both. -/
def openGateway (pic : PocketIC) : IO UInt16 := do
  let path := "/http_gateway"
  let answer ← pic.server.ask "POST" path (bytesOf <| .mkObj [("forward_to", .mkObj [("PocketIcInstance", toJson pic.id)])]) (pic.whileWaiting path)
  let port ← field (α := Nat) (← field (α := Json) answer "Created") "port"
  return port.toUInt16

/-- Sets the clock to that of this computer, but not back, and lets time pass from then on, and rounds with it. Also opens an HTTP gateway, and
gives its port. Then `tick` is not needed any more, and the HTTP requests of canisters go to the web servers for which they are. In a new instance
the clock moves on by years. So timers are due, and messages that were sent before can be lost, or their answers: wait for them first. -/
def makeLive (pic : PocketIC) : IO UInt16 := do
  discard <| pic.post "/auto_progress"
  pic.openGateway

end PocketIC
end IC

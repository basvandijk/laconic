/-
The client for PocketIC, in the way that a program uses it: `lake exe pocketic`.
-/
import IC.PocketIC
import Tests.Http
-- Such a program can import the files of a canister, whatever they declare.
import Tests.StableImported

open IC PocketIC

namespace Tests.PocketIC

def fail (message : String) : IO α := throw (.userError message)

/-- Fails unless both are the same. -/
def check [BEq α] [Repr α] (found : IO α) (expected : α) : IO Unit := do
  let found ← found
  unless found == expected do fail s!"{repr found}, but it should be {repr expected}"

/-- Fails unless there is an error with this text in it. -/
def checkError [Repr α] (text : String) (act : IO α) : IO Unit := do
  match ← act.toBaseIO with
  | .ok a => fail s!"{repr a}, but it should be an error: {text}"
  | .error e => unless (toString e).contains text do fail s!"the error should say \"{text}\", but it is: {e}"

/-- Lets Lake compile canisters, if they have changed, and gives their modules. -/
def compile (directory : String) (names : List String) : IO (List ByteArray) := do
  let facet := if (← IO.getEnv "WASM64") == some "1" then "canister64" else "canister"
  let output ← IO.Process.output { cmd := "lake", args := #["query", "--quiet"] ++ names.map (s!"+{·}:{facet}"), cwd := some directory }
  unless output.exitCode == 0 do fail s!"{names} in {directory} do not compile:\n{output.stderr}"
  (output.stdout.trimAscii.toString.splitOn "\n").mapM fun (file : String) => IO.FS.readBinFile file

/-! ## The canisters -/

/-- A user, with the kind of name that keys have. -/
def user (n : UInt8) : Principal := (Principal.ofBytes? ⟨Array.replicate 28 n |>.push 2⟩).get!
def alice := user 1
def bob := user 2

/-- Installs a canister, which `alice` controls. -/
def deploy (pic : PocketIC) (wasm : ByteArray) (subnet? : Option Principal := none) : IO Principal := do
  let id ← pic.createCanister (sender := alice) (subnet? := subnet?)
  pic.installCode id wasm (sender := alice)
  return id

/-! `examples/Counter.lean` -/

def get : Principal → Call Nat := (remote · "get")
def add : Principal → Nat → Call Nat := (remote · "add")
def subtract : Principal → Nat → Call Nat := (remote · "subtract")
def reset : Principal → Call Unit := (remote · "reset")

/-! Methods of the canisters of the other tests -/

def put : Principal → ByteArray → Call Unit := (remote · "put")
def getLog : Principal → Call (Array String) := (remote · "getLog")
def rounds : Principal → Nat → Call Nat := (remote · "while")
def attached : Principal → Call (Args (Principal × ByteArray)) := (remote · "attached")
def prints : Principal → Call Unit := (remote · "prints")
def fetch : Principal → String → Call Management.HttpRequestResult := (remote · "fetch")
def request : Principal → Management.HttpRequestArgs → Nat → Call (Except String Management.HttpRequestResult × Nat) := (remote · "request")
def flexible : Principal → Management.FlexibleHttpRequestArgs → Call Management.FlexibleHttpRequestResult := (remote · "flexible")

/-! ## Tests -/

def calls (server : Server) (counter : ByteArray) : IO Unit := do
  let pic ← PocketIC.new server
  let c ← deploy pic counter
  check (pic.update (add c 5)) 5
  check (pic.query (get c)) 5
  checkError "the count is only 5" (pic.update (subtract c 6))
  checkError "CanisterMethodNotFound" (pic.query (call c "nothing" () : Call Nat))
  checkError "the reply of `get` is not what was expected" (pic.query (call c "get" () : Call String))
  -- Only a controller may do this.
  let .error reject ← pic.tryUpdate (reset c) bob | fail "somebody who is no controller could reset it"
  check (return (reject.errorCode, reject.rejectCode)) ("CanisterCalledTrap", "CanisterError")
  pic.update (reset c) alice
  check (pic.query (get c)) 0
  -- Two messages at once, whose answers are asked for later.
  let first ← pic.submit (add c 1)
  let second ← pic.submit (add c 1)
  check (return (← pic.status first).isNone) true
  check (return (← pic.await second) + (← pic.await first)) 3
  check (return (← pic.status first).map (·.toOption)) (some (some 1))
  -- PocketIC answers this before it has all of it, and closes the connection. That does not disturb the next request.
  checkError "HTTP 404" (discard <| pic.post "/update/nothing" (.str ("".pushn 'x' 20_000_000)))
  check (pic.query (get c)) 2
  pic.delete

def time (server : Server) (counter : ByteArray) : IO Unit := do
  let pic ← PocketIC.new server
  let c ← deploy pic counter
  check (pic.update (add c 5)) 5
  let start ← pic.time
  -- It loses one a day.
  pic.advanceTime (days 1)
  pic.tick
  check (pic.query (get c)) 4
  unless (← pic.time) ≥ start + days 1 do fail "the clock has not moved"
  pic.setTime (start + days 10)
  check (return (← pic.time) / days 1) ((start + days 10) / days 1)
  pic.delete

/-- Two instances know nothing of each other, although one server has both. -/
def instances (server : Server) (counter : ByteArray) : IO Unit := do
  let one ← PocketIC.new server
  -- For a server that another process has started.
  let other ← PocketIC.new (← Server.attach server.port server.directory)
  let c ← deploy one counter
  check (deploy other counter) c
  check (one.update (add c 5)) 5
  check (other.query (get c)) 0
  -- Several tasks can use an instance at the same time.
  let tasks ← (List.range 4).mapM fun _ => IO.asTask (prio := .dedicated) do for _ in [0:5] do discard <| one.update (add c 1)
  for _ in [0:20] do
    let key ← one.rootKey
    check (return (key.size, key.extract 0 4)) (133, hex! "30818230")
  for task in tasks do IO.ofExcept task.get
  check (one.query (get c)) 25
  -- One request after another needs only one connection.
  check (other.server.idle.atomically do return (← getThe (Array Http.Connection)).size) 1
  one.delete
  checkError "Instance was deleted" one.time
  other.delete

/-- Everything about a canister but its methods. -/
def canisters (server : Server) (counter ownMemory system : ByteArray) : IO Unit := do
  let pic ← PocketIC.new server
  let c ← pic.createCanister (cycles := 3 * 10 ^ 12) (settings := some { controllers := some #[bob] })
  checkError "CanisterInvalidController" (pic.installCode c counter (sender := alice))
  pic.installCode c counter (sender := bob)
  let cycles ← pic.cycles c
  unless 2 * 10 ^ 12 < cycles && cycles < 3 * 10 ^ 12 do fail s!"of 3 trillion cycles it has {cycles}"
  check (pic.update (add c 5)) 5
  pic.installCode c counter (mode := .upgrade none) (sender := bob)
  check (pic.query (get c)) 5
  let .error reject ← pic.tryInstallCode c "no module".toUTF8 (mode := .reinstall) (sender := bob) | fail "a module that is none was installed"
  check (return reject.errorCode) "CanisterInvalidWasm"
  let m ← deploy pic ownMemory
  pic.update (put m (hex! "0102ff"))
  let memory ← pic.stableMemory m
  check (return (memory.size, memory.extract 0 4)) (65536, hex! "0102ff00")
  -- Who sends a message, and what comes with it.
  let s ← pic.createCanister
  -- The real network does not install a canister twice in a row.
  for mode in [.install, .reinstall] do pic.installCode s system (encodeCandid args("a", (none : Option Nat))) mode
  check (pic.update (attached s) { principal := alice, info? := some { signer := c, info := hex! "0304" } }) args(c, hex! "0304")
  -- What it prints.
  pic.update (prints s)
  unless ((← server.log).splitOn "\n").any fun line => line.contains s.toText && line.endsWith "println" do fail s!"the log is {← server.log}"
  pic.delete

/-- A module that is too large for one message. The added section changes nothing. -/
def pieces (server : Server) (system : ByteArray) : IO Unit := do
  let size := 2 ^ 21
  -- A custom section: its number, its size in LEB128, the length of its name, and its name. The rest is its contents.
  let rec leb (n : Nat) (fuel : Nat) : List UInt8 := match fuel with
    | 0 => []
    | fuel + 1 => if n < 128 then [n.toUInt8] else (n % 128 + 128).toUInt8 :: leb (n / 128) fuel
  let large := system ++ ⟨(0 :: leb size 5 ++ [1, 'x'.toUInt8]).toArray⟩ ++ ⟨Array.replicate (size - 2) 7⟩
  let pic ← PocketIC.new server
  let c ← pic.createCanister
  for (name, mode) in [("a", .install), ("b", .reinstall)] do
    pic.installCode c large (encodeCandid args(name, some 5)) mode
    check (return (← pic.query (getLog c))[0]?) (some s!"init {name} (some 5) for a controller")
  -- Here it is the argument that is too large.
  pic.installCode c system (encodeCandid args("".pushn 'a' 1_500_000, some 5)) .reinstall
  pic.delete

/-- The only HTTP request that waits for an answer. -/
def outcall (pic : PocketIC) : IO Outcall := do
  for _ in [0:20] do
    if let #[request] ← pic.outcalls then return request
    pic.tick
  fail "there is no request"

/-- HTTP requests of a canister, on subnets of each kind. -/
def outcalls (server : Server) (management : ByteArray) : IO Unit := do
  let make (config : Config) (kinds : Array String) : IO PocketIC := do
    let pic ← PocketIC.new server config
    check (return pic.subnets.map (·.kind) |>.qsort (· < ·)) kinds
    return pic
  (← make { nns := true } #["Application", "NNS"]).delete
  (← make { ii := true } #["Application", "II"]).delete
  let pic ← make { applicationSubnets := 2, nns := true, ii := true } #["Application", "Application", "II", "NNS"]
  for subnet in pic.subnets do
    let c ← deploy pic management subnet.id
    -- Each node gets the response at another time, and `transform` leaves the header out that says so.
    let sent ← pic.submit (fetch c "https://example.com/")
    let request ← outcall pic
    check (return (request.subnet, request.url, request.method, request.maxResponseBytes, request.replication)) (subnet.id, "https://example.com/", "GET", some 2000, .full)
    pic.answer request <| (Array.range subnet.nodes).map fun i => .reply (hex! "00ff") 201 #[("date", toString i)]
    check (pic.await sent) { status := 201, headers := #[], body := hex! "00ff" ++ "!".toUTF8 }
    -- The log of a canister is a query that not everybody may make.
    check (pic.query (Management.fetchCanisterLogs { canister_id := c }) alice) { canister_log_records := #[] }
    -- One node gets a response that is not too large, and the others agree that theirs is.
    let sent ← pic.submit (fetch c "https://example.com/")
    pic.answer (← outcall pic) (#[.reply] ++ .replicate (subnet.nodes - 1) (.reply ⟨.replicate 2001 0⟩))
    checkError "Http body exceeds size limit of 2000 bytes." (pic.await sent)
  -- No ledger is there, but its id is free. The other id is of a subnet that PocketIC has to add.
  for id in [principal! "ryjl3-tyaaa-aaaaa-aaaba-cai", principal! "mxzaz-hqaaa-aaaar-qaada-cai"] do check (pic.createCanister (id? := some id)) id
  pic.delete

/-- A request by one node, its response and its errors, and one whose responses can differ. -/
def responses (server : Server) (management : ByteArray) : IO Unit := do
  let pic ← PocketIC.new server { betaFeatures := true }
  let c ← deploy pic management
  let url := "https://example.com/"
  let args := { url, method := .post, headers := #[{ name := "a", value := "b" }], body := some "c".toUTF8, max_response_bytes := some 2000, is_replicated := some false }
  for (response, expected) in [
      (.reply "d".toUTF8 404 #[("e", "f")], .ok { status := 404, headers := #[{ name := "e", value := "f" }], body := "d".toUTF8 }),
      (.reject "no connection", .error "the call was rejected (SYS_TRANSIENT): no connection"),
      -- The canister takes 2000 bytes. PocketIC would not mind one more, and fail with many more.
      (.reply ⟨.replicate 1998 0⟩ 200 #[("e", "f")], .ok { status := 200, headers := #[{ name := "e", value := "f" }], body := ⟨.replicate 1998 0⟩ }),
      (.reply ⟨.replicate 1999 0⟩ 200 #[("e", "f")], .error "the call was rejected (SYS_FATAL): Http body exceeds size limit of 2000 bytes."),
      (.reply ⟨.replicate 100_000 0⟩, .error "the call was rejected (SYS_FATAL): Http body exceeds size limit of 2000 bytes."),
      (.reply (headers := #[("e", "".pushn 'f' 2000)]), .error "the call was rejected (SYS_FATAL): Header size exceeds specified response size limit 2000")] do
    let sent ← pic.submit (request c args 60)
    let request ← outcall pic
    check (return (request.url, request.method, request.headers, request.body, request.replication)) (url, "POST", #[("a", "b")], "c".toUTF8, .single)
    checkError "an answer needs a response" (pic.answer request #[])
    pic.answer request #[response]
    check (return (← pic.await sent).1) expected
    checkError "the canister does not wait for an answer to POST https://example.com/ any more" (pic.answer request #[response])
  -- Without `max_response_bytes` it is 2 MB.
  for (size, expected) in [
      (2_000_000, .ok { status := 200, headers := #[], body := ⟨.replicate 2_000_000 0⟩ }),
      (2_000_001, .error "the call was rejected (SYS_FATAL): Http body exceeds size limit of 2000000 bytes.")] do
    let sent ← pic.submit (request c { args with max_response_bytes := none } 60)
    pic.answer (← outcall pic) #[.reply ⟨.replicate size 0⟩]
    check (return (← pic.await sent).1) expected
  let sent ← pic.submit (flexible c { url, replication := some { total_requests := 10, min_responses := 3, max_responses := 7 } })
  let request ← outcall pic
  check (return request.replication) (.flexible 10 3 7)
  pic.answerFlexible request <| (Array.range 7).map fun i => .reply s!"node {i}".toUTF8
  let .ok found ← pic.await sent | fail "no responses"
  check (return found.map (·.body)) ((Array.range 7).map (s!"node {·}".toUTF8))
  pic.delete

/-- A web page, as a browser gets it. -/
def browser (server : Server) (guestbook : ByteArray) : IO Unit := do
  let pic ← PocketIC.new server
  let c ← deploy pic guestbook
  let send (port : UInt16) (method : String) (body : String := "") : IO PocketIC.Http.Response := do
    return (← ((← (Http.connect port).block).request method "/" #[("host", s!"{c}.localhost:{port}")] body.toUTF8).block).1
  -- The gateway goes by the time outside, and somebody has to make the rounds.
  pic.setTime (← (Std.Time.Timestamp.now : IO _)).toNanosecondsSinceUnixEpoch.toInt.toNat
  let port ← pic.openGateway
  let written ← IO.asTask (prio := .dedicated) (send port "POST" "text=Hello")
  while !(← IO.hasFinished written) do pic.tick; IO.sleep 5
  let written ← IO.ofExcept written.get
  check (return (written.status, written.header? "location")) (303, some "/")
  -- Now they happen by themselves.
  let page ← send (← pic.makeLive) "GET"
  check (return (page.status, page.header? "Content-Type", page.text.contains "<li>Hello")) (200, some "text/html; charset=utf-8", true)
  pic.delete

/-- In a live instance canisters speak to web servers, and `update` waits for that, although it takes many rounds. -/
def live (server : Server) (management : ByteArray) : IO Unit := do
  let pic ← PocketIC.new server
  let c ← deploy pic management
  check pic.isLive false
  discard pic.makeLive
  check pic.isLive true
  -- PocketIC may ask more than once.
  let answer := Http.Answer.last "HTTP/1.1 200 OK\r\ncontent-length: 5\r\n\r\nhello".toUTF8
  discard <| Http.serve (.replicate 20 [answer]) fun port =>
    check (pic.update (fetch c s!"http://localhost:{port}/")) { status := 200, headers := #[], body := "hello!".toUTF8 }
  -- If it is deleted while a canister waits for a web server, that ends soon after the web server is gone.
  let (deletion, _) ← Http.serve (.replicate 20 [.silence]) fun port => do
    discard <| pic.submit (fetch c s!"http://localhost:{port}/")
    IO.sleep 700
    let deletion ← IO.asTask (prio := .dedicated) (pic.delete (limit := 10000))
    IO.sleep 1000
    return deletion
  IO.ofExcept (← IO.wait deletion)

/-! ## When something is wrong -/

/-- Sends a signal to the programs of a server whose command matches this. -/
def signal (server : Server) (name command : String) : IO Unit := do
  let some guard := server.guard? | unreachable!
  let output ← IO.Process.output { cmd := "pkill", args := #[s!"-{name}", "-g", toString guard.pid, "-f", command] }
  unless output.exitCode == 0 do fail s!"there is no {command}: {output.stderr}"

/-- The server, and not the shell that guards it, whose arguments have a `$` before this. -/
def itself := "^[^$]+ --port-file"

/-- Waits until this holds: on a busy computer it can take a while. -/
def eventually (what : String) (act : IO Bool) : IO Unit := do
  for _ in [0:400] do
    if ← act then return
    IO.sleep 50
  fail s!"after 20 seconds, {what}"

/-- Stops the process of a server, which does not end then. In the middle of a call this would break it for ever. -/
def freeze (server : Server) : IO Unit := do
  let some guard := server.guard? | unreachable!
  let pid ← IO.Process.run { cmd := "pgrep", args := #["-g", toString guard.pid, "-f", itself] }
  signal server "STOP" itself
  eventually "the server has not stopped" do
    return (← IO.Process.run { cmd := "ps", args := #["-o", "state=", "-p", pid.trimAscii.toString] }).startsWith "T"

/-- Nothing of a server is left. -/
def checkGone (directory : System.FilePath) (group : UInt32) : IO Unit :=
  eventually s!"{directory} or a process of the server is still there" do
    let processes ← IO.Process.run { cmd := "ps", args := #["-A", "-o", "pgid=", "-o", "state="] }
    -- Those with the state `Z` have ended. In some containers they stay in the list for ever, since nobody waits for them.
    let running := (processes.splitOn "\n").any fun line => line.trimAscii.startsWith s!"{group} " && !line.contains 'Z'
    return !running && !(← directory.pathExists)

/-- Fails if this takes longer than so many milliseconds, or up to a second more. -/
def limited (limit : Nat) (act : (String → IO Unit) → IO α) : IO α := do
  let start ← IO.monoMsNow
  act fun operation => do if (← IO.monoMsNow) > start + limit then fail s!"it hangs at {operation}"

/-- The same for what one does with an instance. -/
def within (limit : Nat) (pic : PocketIC) (act : PocketIC → IO α) : IO α := limited limit fun whileWaiting => act { pic with whileWaiting }

/-- If the server hangs, somebody has to notice, also while a large message is on its way. -/
def hangs (counter : ByteArray) : IO Unit := do
  let server ← Server.start
  let pic ← PocketIC.new server
  let c ← deploy pic counter
  -- What the server leaves behind when it is killed is in this folder, which goes too.
  if (← (server.directory / "state").readDir).isEmpty then fail "the state of the instance is somewhere else"
  -- Without this the server would end after a minute without requests.
  signal server "0" "ttl 2592000"
  -- What `new` is given is not only for `new`.
  let isOver ← IO.mkRef false
  let other ← PocketIC.new server (whileWaiting := fun operation => do if ← isOver.get then fail s!"it is over at {operation}")
  isOver.set true
  checkError "it is over at /update/tick" other.tick
  let message ← pic.submit (add c 5)
  freeze server
  checkError "it hangs at /update/await_ingress_message" (within 500 pic (·.await message))
  checkError "it hangs at /update/submit_ingress_message" (within 500 pic (·.update (add c 5)))
  checkError "it hangs at /update/submit_ingress_message" (within 500 pic (·.update (put c ⟨.replicate 20_000_000 0⟩)))
  checkError "it hangs at /http_gateway" (within 500 pic (·.openGateway))
  checkError "it hangs at /instances" (return (← limited 500 (PocketIC.new server (whileWaiting := ·))).id)
  checkError "the instance does not end" (pic.delete (limit := 500))
  let some guard := server.guard? | unreachable!
  -- Two tasks can do this at the same time, and once more does nothing.
  let stops ← (List.range 2).mapM fun _ => IO.asTask (prio := .dedicated) server.stop
  for result in ← stops.mapM (IO.wait ·) do IO.ofExcept result
  checkGone server.directory guard.pid
  server.stop

/-- Without a limit, a request waits until the server goes on. Nobody blames a failure for that which has nothing to do with it. -/
def waits : IO Unit := do
  let server ← Server.start
  let log ← IO.FS.Handle.mk (server.directory / "stderr") .append
  log.putStr "thread 'a' panicked at b\nThis is older.\n"
  log.flush
  let pic ← PocketIC.new server
  -- Another instance can leave this behind when it is deleted.
  log.putStr "thread 'a' panicked at b\nThe sender was dropped before sending the message.: RecvError(())\n"
  log.flush
  let time ← pic.time
  freeze server
  -- One that is given up does not leave its answer to the next one.
  checkError "it hangs at /read/query" (within 500 pic (·.query (get .anonymous)))
  let waiting ← IO.asTask (prio := .dedicated) pic.time
  IO.sleep 11000
  signal server "CONT" itself
  check (IO.ofExcept waiting.get) time
  -- If somebody kills the script, only `stop` can end the server.
  signal server "KILL" "^sh "
  let some guard := server.guard? | unreachable!
  server.stop
  checkGone server.directory guard.pid

/-- If a part of the server has failed, its log says so. If all of it has, it cannot be reached. -/
def fails (loops : ByteArray) : IO Unit := do
  let server ← Server.start
  let pic ← PocketIC.new server
  let c ← deploy pic loops
  -- This takes a few seconds, up to the limit for one message. In the middle of it the process ends in which the canister runs. Then the server
  -- never answers, or closes the connection.
  let running ← IO.asTask (prio := .dedicated) (checkError "\nSomething in PocketIC has failed:\nthread" (pic.update (rounds c 50_000_000)))
  IO.sleep 500
  signal server "KILL" "run-as-canister-sandbox"
  IO.ofExcept running.get
  -- Somebody has already removed its directory.
  IO.FS.removeDirAll server.directory
  server.stop
  checkError "it has probably ended" pic.time
  let server ← Server.start
  let pic ← PocketIC.new server
  signal server "KILL" itself
  eventually "the server has not ended" (server.directory / "ended").pathExists
  checkError "it has probably ended" pic.time
  -- Somebody kills the script too.
  signal server "KILL" "^sh "
  let some guard := server.guard? | unreachable!
  server.stop
  checkGone server.directory guard.pid

/-- A server that hangs takes only a few more connections. -/
def full : IO Unit := do
  let socket ← Std.Async.TCP.Socket.Server.mk
  socket.bind (.v4 { addr := .ofParts 127 0 0 1, port := 0 })
  socket.listen 1
  let pic : PocketIC := { server := ← Server.attach (← socket.getSockName).port "nowhere", id := 0, subnets := #[] }
  let start ← IO.monoMsNow
  for _ in [0:4] do checkError "it hangs at /read/get_time" (within 500 pic (·.time))
  unless (← IO.monoMsNow) < start + 60000 do fail s!"it takes {(← IO.monoMsNow) - start} ms"
  -- Lean closes a socket after its last use, which is this one.
  discard socket.getSockName

/-- Afterwards the instance can count as busy for ever. Here that is all that the server says. -/
def busy : IO Unit := do
  IO.FS.withTempDir fun directory => do
    IO.FS.writeFile (directory / "stderr") "before it\nthread 'a' panicked at b\nafter it\n"
    -- More answers than the client asks for in 11 seconds.
    let ((), requests) ← Http.serve [.replicate 6000 (.parts ["HTTP/1.1 409 Conflict\r\ncontent-length: 0\r\n\r\n".toUTF8])] fun port => do
      let pic : PocketIC := { server := ← Server.attach port directory, id := 0, subnets := #[] }
      let failure := "\nSomething in PocketIC has failed:\nthread 'a' panicked at b\nafter it\n"
      checkError ("it hangs at /update/tick" ++ failure) (within 1000 pic (·.tick))
      let start ← IO.monoMsNow
      checkError ("PocketIC does not answer" ++ failure) pic.tick
      -- That could be the failure of another instance. So nobody gives up at once.
      unless (← IO.monoMsNow) ≥ start + 10000 do fail s!"it gave up after {(← IO.monoMsNow) - start} ms"
    -- PocketIC would only say after 10 seconds that an operation has begun, if one does not ask it to wait longer.
    unless requests.all (·.contains "\r\nprocessing-timeout-ms: 3600000\r\n") do fail s!"a request without a time: {requests[0]?}"
    -- A live instance, whose deletion could hang without the first request. Whether it does depends on the computer.
    let done := Http.Answer.parts ["HTTP/1.1 200 OK\r\ncontent-length: 0\r\n\r\n".toUTF8]
    let ((), requests) ← Http.serve [[done, done]] fun port => do PocketIC.delete { server := ← Server.attach port directory, id := 0, subnets := #[] }
    check (return requests.map fun request => (request.splitOn " HTTP/").headD "") #["POST /instances/0/stop_progress", "DELETE /instances/0"]

/-- Runs this program with these arguments, and other variables in the environment. The shell would complain about a language that is not there. -/
def again (args : Array String) (env : Array (String × Option String)) : IO IO.Process.Output := do
  IO.Process.output { cmd := (← IO.appPath).toString, args, env := env.push ("LC_ALL", some "C") }

/-- Writes a program that says that it is PocketIC of this version, and what else it says instead of starting. -/
def pretend (directory : System.FilePath) (version message : String) : IO String := do
  IO.FS.createDirAll directory
  let file := directory / "pocket-ic"
  IO.FS.writeFile file s!"#!/bin/sh\necho 'pocket-ic-server {version}'; [ $# = 1 ] || echo '{message}' >&2"
  IO.setAccessRights file { user := { read := true, write := true, execution := true } }
  return file.toString

/-- Which program is started, and what one hears if it is not PocketIC, or if it cannot work. -/
def program : IO Unit := do
  -- If the file changes, Lake compiles the client again, which contains it.
  check (do IO.ofExcept ((← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile "../pocket-ic/release.json"))).getObjValAs? String "version")) version
  IO.FS.withTempDir fun directory => do
    let check (env : Array (String × Option String)) (expected : List String) (args := #["start"]) : IO Unit := do
      let output ← again args env
      unless output.exitCode != 0 && expected.all (output.stderr.contains ·) do fail s!"with {env} it should say {expected}, but it says: {output.stderr}"
    -- The one that POCKET_IC_BIN names, also if its version is another one.
    check #[("POCKET_IC_BIN", some (directory / "missing").toString)] ["missing does not run, or is not PocketIC"]
    check #[("POCKET_IC_BIN", some "false")] ["false does not run, or is not PocketIC"]
    check #[("POCKET_IC_BIN", some (← pretend (directory / "a") "99.0.0" "this one"))] ["and " ++ (directory / "a").toString, "PocketIC did not start.\nthis one"]
    -- The one in the PATH, but only if this client was made for it. Otherwise the one that is installed.
    let installed := directory / "cache"
    discard <| pretend (installed / s!"pocket-ic-{version}") version "installed"
    let path := (← IO.getEnv "PATH").getD ""
    for (found, expected) in [((version.splitOn ".").head! ++ ".99.0", "from the PATH"), ("99.0.0", "installed")] do
      discard <| pretend (directory / found) found "from the PATH"
      check #[("POCKET_IC_BIN", some ""), ("LACONIC_CACHE", some installed.toString), ("PATH", some s!"{directory / found}:{path}")] [s!"PocketIC did not start.\n{expected}"]
    -- Where its files cannot be, or where there may be no room for them.
    check #[("TMPDIR", some (directory / "missing").toString)] [s!"there is no {directory / "missing"}"]
    let closed := directory / "closed"
    IO.FS.createDir closed
    IO.setAccessRights closed { user := { read := true, execution := true } }
    -- Nothing is closed for root.
    unless (← IO.Process.run { cmd := "id", args := #["-u"] }) == "0\n" do check #[("TMPDIR", some closed.toString)] [s!"none can be made in {closed}"]
    check #[("POCKET_IC_BIN", some (← pretend (directory / "b") version ""))] ["PocketIC did not start.\nIt has not said why."]
    let long := directory / "".pushn 'x' 80
    IO.FS.createDir long
    check #[("TMPDIR", some long.toString)] ["panicked at", s!"The name of {long}", "is too long for the sockets"] (args := #["start", "wait"])

/-- If the program that has started a server is killed, the server ends too, and nothing is left. -/
def killed : IO Unit := do
  IO.FS.withTempDir fun temporary => do
    let env := #[("TMPDIR", some temporary.toString)]
    let child ← IO.Process.spawn { cmd := (← IO.appPath).toString, args := #["start", "wait"], env, stdin := .piped, stdout := .piped }
    let some group := (← child.stdout.getLine).trimAscii.toNat? | fail "it did not start"
    let directory := (← child.stdout.getLine).trimAscii.toString
    unless ← (directory / "port" : System.FilePath).pathExists do fail s!"there is no server in {directory}"
    child.kill
    discard child.wait
    checkGone directory group.toUInt32
    check (return (← temporary.readDir).map (·.fileName)) #[]

/-- The SHA-256 in hexadecimal, as in `release.json`. -/
def hash (bytes : ByteArray) : String :=
  String.join <| (sha256 bytes).toList.map fun byte => s!"{Nat.digitChar (byte.toNat / 16)}{Nat.digitChar (byte.toNat % 16)}"

/-- `install`, with a web server that has another program. What this writes is removed with the server of the other tests, also if this one fails
while an installation still writes. -/
def installation (server : Server) : IO Unit := do
  let directory := server.directory / "installation"
  IO.FS.createDir directory
  let systems := ["x86_64-linux", "arm64-linux", "x86_64-darwin", "arm64-darwin"]
  let release (port : UInt16) (expected : ByteArray) : String :=
    (Lean.Json.mkObj [("version", "1.2"), ("url", s!"http://127.0.0.1:{port}/a"), ("sha256", .mkObj (systems.map (·, .str (hash expected))))]).compress
  let install (cache release : String) (name := "LACONIC_CACHE") := again #["install", release] #[("LACONIC_CACHE", none), (name, some (directory / cache).toString)]
  -- If nobody is there, the error says so, after 15 seconds.
  let alone ← IO.asTask (prio := .dedicated) (install "c" (release 2 .empty))
  -- It is as large as PocketIC, so that writing it takes a while.
  let contents := "#!/bin/sh\necho it runs; exit\n".pushn '#' 125_000_000
  IO.FS.writeFile (directory / "program") contents
  discard <| IO.Process.run { cmd := "gzip", args := #[(directory / "program").toString] }
  let program ← IO.FS.readBinFile (directory / "program.gz")
  let answer := Http.Answer.last (s!"HTTP/1.1 200 OK\r\ncontent-length: {program.size}\r\n\r\n".toUTF8 ++ program)
  -- The first attempt gets an answer that is cut off, and the second an error. Two at the same time do not disturb each other.
  let bad := [[Http.Answer.last (program.extract 0 9)], [.last "HTTP/1.1 503 Service Unavailable\r\ncontent-length: 0\r\n\r\n".toUTF8]]
  let ((), requests) ← Http.serve (bad ++ [[answer], [answer]]) fun port => do
    let runs ← (List.range 2).mapM fun _ => IO.asTask (prio := .dedicated) (install "a/laconic" (release port program))
    let place := directory / "a" / "laconic" / "pocket-ic-1.2" / "pocket-ic"
    -- What is in this place is whole at any time, so an installation that is interrupted leaves nothing there that does not run.
    while !(← runs.allM (IO.hasFinished ·)) do
      if ← place.pathExists then check (return (← place.metadata).byteSize.toNat) contents.utf8ByteSize
      IO.sleep 1
    let outputs ← runs.mapM (IO.ofExcept ·.get)
    for output in outputs do unless output.exitCode == 0 && output.stdout == s!"{place}\n" do fail s!"{output.stdout}{output.stderr}"
    unless outputs.any (·.stderr.startsWith "Installing PocketIC 1.2") do fail "nobody says that there is a download"
    check (IO.Process.run { cmd := place.toString }) "it runs\n"
    -- The next time it is there, and nothing else.
    let output ← if System.Platform.isOSX then install "a/laconic" (release port program) else install "a" (release port program) "XDG_CACHE_HOME"
    check (return (output.exitCode, output.stdout, output.stderr)) (0, s!"{place}\n", "")
    check (return (← (directory / "a" / "laconic").readDir).size) 1
  unless requests.all fun request => systems.any fun system => request.startsWith s!"GET /a/1.2/pocket-ic-{system}.gz HTTP" do fail s!"it asks for {requests}"
  -- Another program than the one that was expected.
  discard <| Http.serve [[answer]] fun port => do
    let output ← install "b" (release port .empty)
    unless output.exitCode != 0 && output.stderr.contains "SHA-256" && output.stderr.contains s!"Put `pocket-ic` {version} in the PATH" do fail s!"with another hash: {output.stderr}"
    check (directory / "b").pathExists false
  let output ← IO.ofExcept alone.get
  unless output.exitCode != 0 && output.stderr.contains "could not be downloaded: connect ECONNREFUSED" do fail s!"without a server: {output.stderr}"

/-- All tests. Gives the status of the program. -/
def run : IO UInt8 := do
  let [counter, guestbook] ← compile "../examples" ["Counter", "Guestbook"] | fail "Lake does not say where the canisters are"
  let [management, ownMemory, system, loops] ← compile "." ["Management", "OwnMemory", "System", "Loops"] | fail "Lake does not say where the canisters are"
  let server ← Server.start
  let tests : List (String × IO Unit) := [
    ("calls", calls server counter),
    ("time", time server counter),
    ("instances", instances server counter),
    ("canisters", canisters server counter ownMemory system),
    ("a module in pieces", pieces server system),
    ("HTTP requests on each subnet", outcalls server management),
    ("responses to HTTP requests", responses server management),
    ("a web browser", browser server guestbook),
    ("a live instance", live server management),
    ("a server that hangs", hangs counter),
    ("a server that goes on", waits),
    ("a server that fails", fails loops),
    ("a server that takes no more connections", full),
    ("a busy instance", busy),
    ("the program", program),
    ("a program that is killed", killed),
    ("installation", installation server)]
  -- All at the same time. Each says how it ended as soon as it has, so if one hangs, its name is the one that is missing.
  let tasks ← tests.mapM fun (name, test) => IO.asTask (prio := .dedicated) do
    let start ← IO.monoMsNow
    let result ← test.toBaseIO
    let time := s!"({(← IO.monoMsNow) - start} ms)"
    match result with
    | .ok () => IO.println s!"ok      {name} {time}"
    | .error e => IO.println s!"FAILED  {name} {time}: {e}"
    (← IO.getStdout).flush
    return result matches .ok ()
  let passed ← tasks.mapM fun task => IO.ofExcept task.get
  server.stop
  return if passed.all id then 0 else 1

end Tests.PocketIC

/-- `start` and `install` are for the tests, which run this program again. -/
def main : List String → IO UInt32
  -- Without `exit`, Lean would wait for ever for the tasks that a failed test may have left behind.
  | [] => do IO.Process.exit (← Tests.PocketIC.run)
  | ["install", release] => do IO.println (← install release); return 0
  | "start" :: wait => do
    let server ← Server.start
    try
      if !wait.isEmpty then
        discard <| PocketIC.new server
        IO.println s!"{(server.guard?.map (·.pid)).getD 0}\n{server.directory}"
        (← IO.getStdout).flush
        discard (← IO.getStdin).getLine
    -- Also after an error. Otherwise the server would still remove its files while the test that has started this program does that too.
    finally server.stop
    return 0
  | _ => do IO.eprintln "lake exe pocketic"; return 1

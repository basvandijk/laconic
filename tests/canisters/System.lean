import IC
open IC

/-! What the system calls a canister for besides its methods, what a canister can ask of it, and
stable memory. -/

state log : Array String := #[]
transient state beats : Nat := 0
def note (event : String) : Write Unit := log.modify (·.push event)

@[query] def getLog : Read (Array String) := log.get
@[query] def getBeats : Read Nat := beats.get

/-! ## Hooks -/

@[canister_init] def setup (name : String) (n : Option Nat) : Init Unit := do
  note s!"init {name} {n} for {if ← isController (← caller) then "a controller" else "somebody"}"
@[canister_init] def setupToo : Init Unit := note "second init"
@[pre_upgrade] def before : PreUpgrade Unit := note "pre_upgrade"
@[post_upgrade] def after (name : String) : Init Unit := note s!"post_upgrade {name}"
@[heartbeat] def beat : Async Unit := beats.modify (· + 1)
@[on_low_wasm_memory] def low : Async Unit := note "low"

/-- Users can call `secret` with 42 only. -/
@[inspect_message] def inspect : Inspect Bool := do
  if (← calledMethod) != "secret" then return true
  return (← calledArguments Nat) == 42
@[update] def secret (n : Nat) : Update Nat := return n

/-- Bytes that stay. -/
transient state ballast : Array ByteArray := #[]
@[update] def fill (mebibytes : Nat) : Update Unit := ballast.modify (·.push (Id.run do
  let mut bytes := ByteArray.emptyWithCapacity (mebibytes * 1024 * 1024)
  for _ in [0:mebibytes * 1024 * 1024] do bytes := bytes.push 1
  return bytes))

/-! ## Who and what -/

structure Info where
  caller : Principal
  self : Principal
  subnet : Principal
  isController : Bool
  version : Nat
  time : Nat
  balance : Nat
  liquid : Nat
  status : String
  replicated : Bool
  variables : Array (String × Option String)
  noVariable : Option String
  deadline : Option Nat
  deriving CandidType

def info : Query Info := do
  let variables ← (← environmentVariables).mapM fun name => return (name, ← environmentVariable? name)
  return {
    caller := ← caller, self := ← canisterSelf, subnet := ← subnetSelf, isController := ← isController (← caller)
    version := ← canisterVersion, time := ← time, balance := ← cycleBalance, liquid := ← liquidCycleBalance
    status := toString (repr (← canisterStatus)), replicated := ← inReplicatedExecution, variables
    noVariable := ← environmentVariable? "none", deadline := ← deadline? }
@[query] def queryInfo : Query Info := info
@[update] def updateInfo : Update Info := info

@[update (guard := requireController)] def forController : Update String := return "welcome"
@[update (guard := requireSigned)] def forSigned : Update String := return "welcome"
@[query "a méthod, \"quoted\""] def odd (n : Nat) : Query Nat := return n + 1

@[update] def certify (data : ByteArray) : Update Unit := setCertifiedData data
@[query] def certificate : Query (Option ByteArray) := dataCertificate?
@[update] def burn (n : Nat) : Update (Nat × Nat) := do
  let before ← cycleBalance
  let burnt ← burnCycles n
  return (burnt, before - (← cycleBalance))
@[update] def getRootKey : Update ByteArray := rootKey

@[update] def prints : Update Unit := do
  print "print"
  IO.println "println"
  IO.print "in "
  IO.print "parts\n"
  IO.eprintln "eprintln"
  (← IO.getStdout).putStrLn "stdout"
  print "two\nlines"

/-- What a canister cannot do is an error that can be caught. -/
@[update] def impossible : Update (Array String) := do
  let attempt (x : IO Unit) : Update String := do
    try x; return "?" catch e => return toString e
  return #[
    ← attempt do discard <| IO.FS.readFile "/etc/passwd",
    ← attempt do discard <| IO.getRandomBytes 8,
    ← attempt do discard <| IO.Process.output { cmd := "ls" }]
@[update] def sleeps : Update Unit := IO.sleep 10
@[update] def exits : Update Unit := IO.Process.exit 0
/-- Tasks run, in the same message execution. -/
@[update] def tasks : Update Nat := do
  let tasks := (Array.range 10).map fun i => _root_.Task.spawn fun _ => i * i
  return (tasks.map (·.get)).sum
@[update] def deep (n : Nat) : Update Nat := return go n
where
  go : Nat → Nat
    | 0 => 0
    | n + 1 => go n + 1

@[query] def instructions : Query (Nat × Nat) := return (← instructionCounter, ← callContextInstructionCounter)

/-! ## Stable memory -/

def regionOf : Nat → Region
  | 0 => region 0
  | 1 => region 1
  | _ => region 252

@[update] def writeRegion (r offset : Nat) (data : ByteArray) : Update Unit := (regionOf r).write offset data
@[query] def readRegion (r offset size : Nat) : Query ByteArray := (regionOf r).read offset size
@[query] def regionSize (r : Nat) : Query Nat := (regionOf r).size
@[update] def growRegion (r pages : Nat) : Update Bool := (regionOf r).grow pages

/-- What came with the message, and who signed that. -/
@[update] def attached : Update (Args (Principal × ByteArray)) := do
  let (signer, info) ← callerInfo
  return args(signer, info)

/-! ## A web page -/

structure HttpRequest where
  method : String
  url : String
  headers : Array (String × String)
  body : ByteArray
  deriving CandidType

structure HttpResponse where
  status_code : UInt16
  headers : Array (String × String) := #[]
  body : ByteArray := .empty
  upgrade : Option Bool := none
  deriving CandidType

@[query] def http_request (_ : HttpRequest) : HttpResponse := { status_code := 426, upgrade := some true }

/-- Says what has come. -/
@[update] def http_request_update (request : HttpRequest) : Update HttpResponse := do
  let kind := (request.headers.find? (·.1.toLower == "content-type")).map (·.2)
  let text := s!"{request.method} {request.url} {kind} {String.fromUTF8? request.body}"
  return { status_code := 404, headers := #[("x-seen", "yes")], body := text.toUTF8 }

export_canister

import IC.Call
import IC.Candid.Derive

/-!
The management canister: what the system does for canisters, in the form of a canister.

    open IC Management

    /-- Makes a canister that begins with a trillion cycles. -/
    @[update] def spawn (wasm_module : ByteArray) : Update Principal := do
      let { canister_id } ← await (createCanister (cycles := 1_000_000_000_000))
      await (installCode { canister_id, wasm_module, mode := .install })
      return canister_id

    @[update] def price : Update String := do
      let response ← await (httpRequest {
        url := "https://example.com/price"
        max_response_bytes := some 1000 })
      return String.fromUTF8! response.body

The functions are the methods in the chapter on the management canister of the interface
specification, which has all about them, and the types are those of its `ic.did`. Each makes a
`Call`, for `await` to make. Some methods have to be paid for with cycles that come with the call.
The functions for these find out how many when the call is made, and send them along.

The Bitcoin methods of the management canister are deprecated, and are not here. `import_candid`
makes functions for the Bitcoin canisters, which are to be called in their place.
-/

namespace IC.Management

/-- The management canister, `aaaaa-aa`. -/
def canister : Principal := .managementCanister

/-! ## Canisters -/

/-- Who can see something of a canister, besides its controllers. -/
inductive Visibility where
  | controllers
  | «public»
  /-- At most 10. -/
  | allowed_viewers (_ : Array Principal)
  deriving CandidType, Repr, BEq, Inhabited

structure EnvironmentVariable where
  name : String
  value : String
  deriving CandidType, Repr, BEq, Inhabited

/-- Settings to change, or to begin with. Those that are left out stay as they are, or have the
defaults of the specification. -/
structure CanisterSettings where
  /-- At most 10. A canister begins with the one that made it as its only controller. -/
  controllers : Option (Array Principal) := none
  /-- The part of a processor that is kept for the canister, in percent. -/
  compute_allocation : Option Nat := none
  /-- The bytes of memory that are kept for the canister, all in all. -/
  memory_allocation : Option Nat := none
  /-- The canister is frozen when its cycles would be used up within so many seconds by its memory
  and what is kept for it. -/
  freezing_threshold : Option Nat := none
  reserved_cycles_limit : Option Nat := none
  /-- A call from another canister with fewer cycles is rejected. -/
  minimum_incoming_canister_call_cycles : Option Nat := none
  log_visibility : Option Visibility := none
  /-- The bytes that the canister's log can have. The oldest parts go first. -/
  log_memory_limit : Option Nat := none
  snapshot_visibility : Option Visibility := none
  status_visibility : Option Visibility := none
  /-- An update that would make the heap larger than so many bytes traps. -/
  wasm_memory_limit : Option Nat := none
  /-- `@[on_low_wasm_memory]` runs when the heap can grow by fewer bytes than this. -/
  wasm_memory_threshold : Option Nat := none
  environment_variables : Option (Array EnvironmentVariable) := none
  deriving CandidType, Repr, BEq, Inhabited

/-- All settings of a canister, as they are. -/
structure DefiniteCanisterSettings where
  controllers : Array Principal
  compute_allocation : Nat
  memory_allocation : Nat
  freezing_threshold : Nat
  reserved_cycles_limit : Nat
  minimum_incoming_canister_call_cycles : Nat
  log_visibility : Visibility
  log_memory_limit : Nat
  snapshot_visibility : Visibility
  status_visibility : Visibility
  wasm_memory_limit : Nat
  wasm_memory_threshold : Nat
  environment_variables : Array EnvironmentVariable
  deriving CandidType, Repr, BEq, Inhabited

structure CreateCanisterArgs where
  settings : Option CanisterSettings := none
  sender_canister_version : Option UInt64 := none
  deriving CandidType, Repr, BEq, Inhabited

structure CreateCanisterResult where
  canister_id : Principal
  deriving CandidType, Repr, BEq, Inhabited

/-- Makes a canister without code on this subnet. It begins with `cycles`, which this canister pays
besides what making a canister costs. -/
def createCanister (args : CreateCanisterArgs := {}) (cycles : Nat := 0) : Call CreateCanisterResult :=
  { call canister "create_canister" args with cycles := return (← System.costCreateCanister) + cycles }

structure UpdateSettingsArgs where
  canister_id : Principal
  settings : CanisterSettings
  sender_canister_version : Option UInt64 := none
  deriving CandidType, Repr, BEq, Inhabited

/-- Changes settings of a canister. Only its controllers can do this. -/
def updateSettings (args : UpdateSettingsArgs) : Call Unit := call canister "update_settings" args

inductive WasmMemoryPersistence where
  | keep
  | replace
  deriving CandidType, Repr, BEq, Inhabited

structure UpgradeOptions where
  /-- Do not run the old code before the upgrade. If the old code was made with this library, its variables are not saved
  then. So the upgrade fails, unless the new code drops each of them with `former state x`. -/
  skip_pre_upgrade : Option Bool := none
  /-- Whether the new code gets the heap of the old one. Lean code cannot make sense of that. -/
  wasm_memory_persistence : Option WasmMemoryPersistence := none
  deriving CandidType, Repr, BEq, Inhabited

inductive CanisterInstallMode where
  /-- Into a canister that has no code. -/
  | install
  /-- In the place of the code and all data, stable memory included. -/
  | reinstall
  | upgrade (_ : Option UpgradeOptions := none)
  deriving CandidType, Repr, BEq, Inhabited

structure InstallCodeArgs where
  mode : CanisterInstallMode
  canister_id : Principal
  /-- A Wasm module, as it is or compressed with gzip. -/
  wasm_module : ByteArray
  /-- The argument of `canister_init`, or in an upgrade of `canister_post_upgrade`, encoded. -/
  arg : ByteArray := encodeCandid ()
  sender_canister_version : Option UInt64 := none
  deriving CandidType, Repr, BEq, Inhabited

/-- Installs code, or upgrades a canister. If this fails, the canister is as it was. Only the
canister's controllers can do this. -/
def installCode (args : InstallCodeArgs) : Call Unit := call canister "install_code" args

structure ChunkHash where
  hash : ByteArray
  deriving CandidType, Repr, BEq, Inhabited

structure UploadChunkArgs where
  canister_id : Principal
  /-- At most 1 MiB. -/
  chunk : ByteArray
  deriving CandidType, Repr, BEq, Inhabited

/-- Puts a part of a large Wasm module into the chunk store of a canister, and gives its hash. -/
def uploadChunk (args : UploadChunkArgs) : Call ChunkHash := call canister "upload_chunk" args

structure ClearChunkStoreArgs where
  canister_id : Principal
  deriving CandidType, Repr, BEq, Inhabited

/-- Empties the chunk store of a canister. -/
def clearChunkStore (args : ClearChunkStoreArgs) : Call Unit := call canister "clear_chunk_store" args

structure StoredChunksArgs where
  canister_id : Principal
  deriving CandidType, Repr, BEq, Inhabited

/-- The hashes of what is in the chunk store of a canister. -/
def storedChunks (args : StoredChunksArgs) : Call (Array ChunkHash) := call canister "stored_chunks" args

structure InstallChunkedCodeArgs where
  mode : CanisterInstallMode
  target_canister : Principal
  /-- The canister that has the parts, on the same subnet. It is the target if left out. -/
  store_canister : Option Principal := none
  chunk_hashes_list : Array ChunkHash
  /-- The SHA-256 hash of the module, all parts together. -/
  wasm_module_hash : ByteArray
  arg : ByteArray := encodeCandid ()
  sender_canister_version : Option UInt64 := none
  deriving CandidType, Repr, BEq, Inhabited

/-- Like `installCode`, with a module from a chunk store. -/
def installChunkedCode (args : InstallChunkedCodeArgs) : Call Unit := call canister "install_chunked_code" args

structure UninstallCodeArgs where
  canister_id : Principal
  sender_canister_version : Option UInt64 := none
  deriving CandidType, Repr, BEq, Inhabited

/-- Removes a canister's code and data. Calls that it has not answered are rejected. -/
def uninstallCode (args : UninstallCodeArgs) : Call Unit := call canister "uninstall_code" args

structure StartCanisterArgs where
  canister_id : Principal
  deriving CandidType, Repr, BEq, Inhabited

def startCanister (args : StartCanisterArgs) : Call Unit := call canister "start_canister" args

structure StopCanisterArgs where
  canister_id : Principal
  deriving CandidType, Repr, BEq, Inhabited

/-- Stops a canister, and replies when it has the responses to all its calls. A canister cannot
await this for itself: it would wait for its own response. -/
def stopCanister (args : StopCanisterArgs) : Call Unit := call canister "stop_canister" args

structure DeleteCanisterArgs where
  canister_id : Principal
  deriving CandidType, Repr, BEq, Inhabited

/-- Deletes a stopped canister, with its cycles. -/
def deleteCanister (args : DeleteCanisterArgs) : Call Unit := call canister "delete_canister" args

structure DepositCyclesArgs where
  canister_id : Principal
  deriving CandidType, Repr, BEq, Inhabited

/-- Gives cycles of this canister to another one. -/
def depositCycles (args : DepositCyclesArgs) (cycles : Nat) : Call Unit :=
  (call canister "deposit_cycles" args).withCycles cycles

/-! ## About canisters -/

deriving instance CandidType, BEq for IC.CanisterStatus

structure CanisterStatusArgs where
  canister_id : Principal
  deriving CandidType, Repr, BEq, Inhabited

/-- Sizes in bytes. -/
structure MemoryMetrics where
  wasm_memory_size : Nat
  stable_memory_size : Nat
  global_memory_size : Nat
  wasm_binary_size : Nat
  custom_sections_size : Nat
  canister_history_size : Nat
  wasm_chunk_store_size : Nat
  snapshots_size : Nat
  log_memory_store_size : Nat
  deriving CandidType, Repr, BEq, Inhabited

structure QueryStats where
  num_calls_total : Nat
  num_instructions_total : Nat
  request_payload_bytes_total : Nat
  response_payload_bytes_total : Nat
  deriving CandidType, Repr, BEq, Inhabited

structure CanisterStatusResult where
  status : CanisterStatus
  ready_for_migration : Bool
  version : UInt64
  settings : DefiniteCanisterSettings
  module_hash : Option ByteArray := none
  memory_size : Nat
  memory_metrics : MemoryMetrics
  cycles : Nat
  reserved_cycles : Nat
  idle_cycles_burned_per_day : Nat
  query_stats : QueryStats
  deriving CandidType, Repr, BEq, Inhabited

/-- The settings, memory and cycles of a canister. The canister itself, its controllers and those
that `status_visibility` allows can ask for this, also in a composite query. -/
def canisterStatus (args : CanisterStatusArgs) : Call CanisterStatusResult :=
  { call canister "canister_status" args with isQuery := true }

structure CanisterMetricsArgs where
  canister_id : Principal
  deriving CandidType, Repr, BEq, Inhabited

structure CyclesConsumed where
  memory : Nat
  compute_allocation : Nat
  ingress_induction : Nat
  instructions : Nat
  request_and_response_transmission : Nat
  /-- What a canister that ran out of cycles had left. -/
  uninstall : Nat
  canister_creation : Nat
  http_outcalls : Nat
  burned_cycles : Nat
  deriving CandidType, Repr, BEq, Inhabited

structure CanisterMetricsResult where
  cycles_consumed : CyclesConsumed
  deriving CandidType, Repr, BEq, Inhabited

/-- What a canister has used its cycles for. -/
def canisterMetrics (args : CanisterMetricsArgs) : Call CanisterMetricsResult :=
  { call canister "canister_metrics" args with isQuery := true }

inductive ChangeOrigin where
  | from_user (user_id : Principal)
  | from_canister (canister_id : Principal) (canister_version : Option UInt64)
  deriving CandidType, Repr, BEq, Inhabited

inductive CodeDeploymentMode where
  | install
  | reinstall
  | upgrade
  deriving CandidType, Repr, BEq, Inhabited

inductive SnapshotSource where
  | taken_from_canister (_ : Reserved)
  | metadata_upload (_ : Reserved)
  deriving CandidType, Repr, BEq, Inhabited

/-- What a canister that has been renamed is now. -/
structure RenameTo where
  canister_id : Principal
  version : UInt64
  total_num_changes : UInt64
  deriving CandidType, Repr, BEq, Inhabited

inductive ChangeDetails where
  | creation (controllers : Array Principal) (environment_variables_hash : Option ByteArray)
  | code_uninstall
  | code_deployment (mode : CodeDeploymentMode) (module_hash : ByteArray) (args_hash : Option ByteArray)
  | load_snapshot (from_canister_id : Option Principal) (snapshot_id : ByteArray) (canister_version : UInt64)
      (taken_at_timestamp : UInt64) (source : SnapshotSource)
  | controllers_change (controllers : Array Principal)
  | rename_canister (canister_id : Principal) (total_num_changes : UInt64) (rename_to : RenameTo) (requested_by : Principal)
  deriving CandidType, Repr, BEq, Inhabited

structure Change where
  timestamp_nanos : UInt64
  canister_version : UInt64
  origin : ChangeOrigin
  details : ChangeDetails
  deriving CandidType, Repr, BEq, Inhabited

structure CanisterInfoArgs where
  canister_id : Principal
  /-- How many of the last changes to list: none if this is left out. -/
  num_requested_changes : Option UInt64 := none
  deriving CandidType, Repr, BEq, Inhabited

structure CanisterInfoResult where
  total_num_changes : UInt64
  recent_changes : Array Change
  module_hash : Option ByteArray := none
  controllers : Array Principal
  deriving CandidType, Repr, BEq, Inhabited

/-- The controllers of any canister, the hash of its code, and its history. -/
def canisterInfo (args : CanisterInfoArgs) : Call CanisterInfoResult :=
  { call canister "canister_info" args with isQuery := true }

structure CanisterMetadataArgs where
  canister_id : Principal
  name : String
  deriving CandidType, Repr, BEq, Inhabited

structure CanisterMetadataResult where
  value : ByteArray
  deriving CandidType, Repr, BEq, Inhabited

/-- What is in a custom section `icp:public name` of a canister's module, or for its controllers in
`icp:private name`. `candid:service` is its interface. -/
def canisterMetadata (args : CanisterMetadataArgs) : Call CanisterMetadataResult := call canister "canister_metadata" args

inductive LogFilter where
  | by_idx (start : UInt64) («end» : UInt64)
  | by_timestamp_nanos (start : UInt64) («end» : UInt64)
  deriving CandidType, Repr, BEq, Inhabited

structure FetchCanisterLogsArgs where
  canister_id : Principal
  filter : Option LogFilter := none
  deriving CandidType, Repr, BEq, Inhabited

structure CanisterLogRecord where
  idx : UInt64
  timestamp_nanos : UInt64
  content : ByteArray
  deriving CandidType, Repr, BEq, Inhabited

structure FetchCanisterLogsResult where
  canister_log_records : Array CanisterLogRecord
  deriving CandidType, Repr, BEq, Inhabited

/-- The log of a canister, for its controllers and those that `log_visibility` allows. -/
def fetchCanisterLogs (args : FetchCanisterLogsArgs) : Call FetchCanisterLogsResult :=
  { call canister "fetch_canister_logs" args with isQuery := true }

/-! ## Randomness -/

/-- 32 random bytes, which nobody knew before the call. -/
def rawRand : Call ByteArray := call canister "raw_rand" ()

/-! ## Requests over HTTP -/

inductive HttpMethod where
  | get
  | head
  | post
  /-- This and the next two only without replication. -/
  | put
  | delete
  | patch
  deriving CandidType, Repr, BEq, Inhabited

structure HttpHeader where
  name : String
  value : String
  deriving CandidType, Repr, BEq, Inhabited

/-- The response of the server, or what `transform` made of it. -/
structure HttpRequestResult where
  status : Nat
  headers : Array HttpHeader
  body : ByteArray
  deriving CandidType, Repr, BEq, Inhabited

structure HttpTransformArgs where
  response : HttpRequestResult
  context : ByteArray
  deriving CandidType, Repr, BEq, Inhabited

/-- A query method of this canister that each node applies to the response that it got. The nodes
have to agree on what comes out, so it leaves out what differs from one response to another, such
as the time in a header. -/
structure HttpTransform where
  /-- For a method `@[query] def strip (args : HttpTransformArgs) : HttpRequestResult := …` this is
  `← methodRef% strip`. -/
  function : MethodRef .query (HttpTransformArgs → HttpRequestResult)
  /-- Bytes that the function gets as well. -/
  context : ByteArray := .empty
  deriving CandidType, Repr, BEq, Inhabited

structure HttpRequestArgs where
  /-- It has to begin with `https://`. -/
  url : String
  /-- A larger response is an error. It is 2 MB if left out, and cannot be more. -/
  max_response_bytes : Option UInt64 := none
  method : HttpMethod := .get
  headers : Array HttpHeader := #[]
  body : Option ByteArray := none
  transform : Option HttpTransform := none
  /-- With `some false` one node makes the request, and nobody checks what it says that it got. -/
  is_replicated : Option Bool := none
  /-- `2`: the request is paid for by what it takes. `httpRequest` sends cycles along for that. (`1`
  is deprecated, and by what it could take.) -/
  pricing_version : Option UInt32 := some 2
  deriving CandidType, Repr, BEq, Inhabited

/-- What a request over HTTP takes at most. The cycles that `httpRequest` sends along are enough for
this, and a node that needs more gives up. Cycles that are not used come back, so to expect less
than the most that the system allows saves nothing, but leaves the canister more cycles to work with
in the meantime. -/
structure HttpExpectation where
  /-- From the beginning of the request to the end of the response. -/
  time : Duration := minutes 1
  /-- The size of the response: `max_response_bytes` if left out. -/
  responseBytes : Option Nat := none
  /-- The size of what `transform` makes of the response: `max_response_bytes` and 1 KiB if left
  out. -/
  transformedBytes : Option Nat := none
  /-- The instructions that `transform` takes. -/
  transformInstructions : Nat := 5_000_000_000
  deriving Repr, Inhabited

structure Replication where
  /-- With fewer good responses the request fails. -/
  min_responses : UInt32
  max_responses : UInt32
  /-- The number of nodes that make the request. -/
  total_requests : UInt32
  deriving CandidType, Repr, BEq, Inhabited

/-- Names and types are those that `ic0.cost_http_request_v2` wants. -/
private inductive OutcallType where
  | fully_replicated
  | non_replicated
  | flexible (_ : Option Replication)
  deriving CandidType

private structure HttpCostParams where
  request_bytes : UInt64
  http_roundtrip_time_ms : UInt64
  raw_response_bytes : UInt64
  transformed_response_bytes : UInt64
  transform_instructions : UInt64
  outcall_type : Option OutcallType
  deriving CandidType

/-- The cycles for a request that takes what is expected. `transformedLimit` is the most that can be
delivered of a response. -/
private def httpCost (url : String) (headers : Array HttpHeader) (body : Option ByteArray) (transform : Option HttpTransform)
    (maxResponseBytes : Option UInt64) (expected : HttpExpectation) (type : OutcallType) (transformedLimit : Option Nat := none) :
    BaseIO Nat :=
  let limit := (maxResponseBytes.map (·.toNat)).getD 2_000_000
  let requestBytes := url.utf8ByteSize + headers.foldl (fun n h => n + h.name.utf8ByteSize + h.value.utf8ByteSize) 0
    + (body.map (·.size)).getD 0 + (transform.map fun t => t.function.method.utf8ByteSize + t.context.size).getD 0
  let transformedBytes := expected.transformedBytes.getD (min (limit + 1024) (transformedLimit.getD (limit + 1024)))
  System.costHttpRequest <| encodeCandid
    { request_bytes := requestBytes.toUInt64
      http_roundtrip_time_ms := (expected.time / 1_000_000).toUInt64
      raw_response_bytes := (expected.responseBytes.getD limit).toUInt64
      transformed_response_bytes := transformedBytes.toUInt64
      transform_instructions := if transform.isSome then expected.transformInstructions.toUInt64 else 0
      outcall_type := some type : HttpCostParams }

/-- Makes a request over HTTP. The nodes of the subnet all make it, and have to get the same
response: `transform` can make different ones the same. So the server gets the request many times.
A request that changes something there should have a header or so by which the server can tell. -/
def httpRequest (args : HttpRequestArgs) (expected : HttpExpectation := {}) : Call HttpRequestResult :=
  { call canister "http_request" args with
    cycles := httpCost args.url args.headers args.body args.transform args.max_response_bytes expected
      (if args.is_replicated == some false then .non_replicated else .fully_replicated) }

structure FlexibleHttpRequestArgs where
  url : String
  max_response_bytes : Option UInt64 := none
  method : HttpMethod := .get
  headers : Array HttpHeader := #[]
  body : Option ByteArray := none
  transform : Option HttpTransform := none
  /-- If this is left out all nodes make the request, and more than two thirds have to succeed. -/
  replication : Option Replication := none
  deriving CandidType, Repr, BEq, Inhabited

inductive ResourceUsage where
  | used (_ : UInt64)
  | exceeded (_ : Reserved)
  deriving CandidType, Repr, BEq, Inhabited

inductive CyclesUsage where
  | used (_ : Nat)
  | exceeded (_ : Reserved)
  deriving CandidType, Repr, BEq, Inhabited

/-- What a node used for a request, and what it ran out of. -/
structure HttpRequestResourceReport where
  raw_response_bytes : Option ResourceUsage := none
  http_roundtrip_time_ms : Option ResourceUsage := none
  transform_instructions : Option ResourceUsage := none
  transformed_response_bytes : Option ResourceUsage := none
  cycles : Option CyclesUsage := none
  deriving CandidType, Repr, BEq, Inhabited

inductive FlexibleHttpGlobalError where
  | timeout (_ : Reserved)
  | out_of_cycles (_ : Reserved)
  | responses_too_large (_ : Reserved)
  | too_many_rejects (_ : Reserved)
  deriving CandidType, Repr, BEq, Inhabited

structure HttpNodeError where
  code : String
  message : String
  deriving CandidType, Repr, BEq, Inhabited

structure HttpNodeDetails where
  node_id : Principal
  report : HttpRequestResourceReport
  error : Option HttpNodeError := none
  deriving CandidType, Repr, BEq, Inhabited

structure FlexibleHttpRequestErr where
  global_error : Option FlexibleHttpGlobalError := none
  node_details : Array HttpNodeDetails
  message : String
  deriving CandidType, Repr, BEq, Inhabited

inductive FlexibleHttpRequestResult where
  | ok (_ : Array HttpRequestResult)
  | err (_ : FlexibleHttpRequestErr)
  deriving CandidType, Repr, BEq, Inhabited

/-- Makes a request over HTTP on several nodes, and gives the response of each. These can differ:
it is for this canister to decide what to believe. -/
def flexibleHttpRequest (args : FlexibleHttpRequestArgs) (expected : HttpExpectation := {}) : Call FlexibleHttpRequestResult :=
  { call canister "flexible_http_request" args with
    cycles := do
      let nodes := (← System.subnetSelfNodeCount).toNat
      let minResponses := match args.replication with
        | some r => if r.max_responses == 0 then 0 else r.min_responses.toNat
        | none => 2 * nodes / 3 + 1
      -- All responses together are at most 2 MiB.
      let limit := if minResponses == 0 then none else some ((2 * 1024 * 1024 + minResponses - 1) / minResponses)
      httpCost args.url args.headers args.body args.transform args.max_response_bytes expected (.flexible args.replication) limit }

/-! ## Threshold signatures

The nodes of a subnet have a key together that none of them has, from which every canister has as
many keys of its own as it wants: one for each `derivation_path`. Which keys there are depends on
the subnet. On the mainnet they are called `key_1` and, for tests, `test_key_1`. -/

/-- The cycles that using a key costs. -/
private def keyCost (name : String) (cost : BaseIO (Except UInt32 Nat)) : EIO String Nat := do
  match ← cost with
  | .ok cycles => return cycles
  | .error 1 => throw "the subnet has no keys of this kind"
  | .error _ => throw s!"the subnet has no key of this kind with the name `{name}`"

inductive EcdsaCurve where
  | secp256k1
  | secp256r1
  deriving CandidType, Repr, BEq, Inhabited

structure EcdsaKeyId where
  curve : EcdsaCurve := .secp256k1
  name : String
  deriving CandidType, Repr, BEq, Inhabited

structure EcdsaPublicKeyArgs where
  /-- The canister that has the key: this one if left out. -/
  canister_id : Option Principal := none
  derivation_path : Array ByteArray := #[]
  key_id : EcdsaKeyId
  deriving CandidType, Repr, BEq, Inhabited

structure EcdsaPublicKeyResult where
  /-- In the compressed form of SEC1. -/
  public_key : ByteArray
  chain_code : ByteArray
  deriving CandidType, Repr, BEq, Inhabited

def ecdsaPublicKey (args : EcdsaPublicKeyArgs) : Call EcdsaPublicKeyResult := call canister "ecdsa_public_key" args

structure SignWithEcdsaArgs where
  /-- 32 bytes. -/
  message_hash : ByteArray
  derivation_path : Array ByteArray := #[]
  key_id : EcdsaKeyId
  deriving CandidType, Repr, BEq, Inhabited

structure SignWithEcdsaResult where
  signature : ByteArray
  deriving CandidType, Repr, BEq, Inhabited

/-- Signs a hash with this canister's key for the derivation path. -/
def signWithEcdsa (args : SignWithEcdsaArgs) : Call SignWithEcdsaResult :=
  { call canister "sign_with_ecdsa" args with
    cycles := keyCost args.key_id.name <| System.costSignWithEcdsa args.key_id.name <| match args.key_id.curve with
      | .secp256k1 => 0
      | .secp256r1 => 1 }

inductive SchnorrAlgorithm where
  | bip340secp256k1
  | ed25519
  deriving CandidType, Repr, BEq, Inhabited

structure SchnorrKeyId where
  algorithm : SchnorrAlgorithm
  name : String
  deriving CandidType, Repr, BEq, Inhabited

structure SchnorrPublicKeyArgs where
  /-- The canister that has the key: this one if left out. -/
  canister_id : Option Principal := none
  derivation_path : Array ByteArray := #[]
  key_id : SchnorrKeyId
  deriving CandidType, Repr, BEq, Inhabited

structure SchnorrPublicKeyResult where
  public_key : ByteArray
  chain_code : ByteArray
  deriving CandidType, Repr, BEq, Inhabited

def schnorrPublicKey (args : SchnorrPublicKeyArgs) : Call SchnorrPublicKeyResult := call canister "schnorr_public_key" args

inductive SchnorrAux where
  /-- For Taproot, with `bip340secp256k1`: the root of the tree of scripts, or no bytes. -/
  | bip341 (merkle_root_hash : ByteArray)
  deriving CandidType, Repr, BEq, Inhabited

structure SignWithSchnorrArgs where
  message : ByteArray
  derivation_path : Array ByteArray := #[]
  key_id : SchnorrKeyId
  aux : Option SchnorrAux := none
  deriving CandidType, Repr, BEq, Inhabited

structure SignWithSchnorrResult where
  signature : ByteArray
  deriving CandidType, Repr, BEq, Inhabited

/-- Signs a message with this canister's key for the derivation path. -/
def signWithSchnorr (args : SignWithSchnorrArgs) : Call SignWithSchnorrResult :=
  { call canister "sign_with_schnorr" args with
    cycles := keyCost args.key_id.name <| System.costSignWithSchnorr args.key_id.name <| match args.key_id.algorithm with
      | .bip340secp256k1 => 0
      | .ed25519 => 1 }

/-! ## Keys for encryption -/

inductive VetkdCurve where
  | bls12_381_g2
  deriving CandidType, Repr, BEq, Inhabited

structure VetkdKeyId where
  curve : VetkdCurve := .bls12_381_g2
  name : String
  deriving CandidType, Repr, BEq, Inhabited

structure VetkdPublicKeyArgs where
  /-- The canister that has the key: this one if left out. -/
  canister_id : Option Principal := none
  context : ByteArray
  key_id : VetkdKeyId
  deriving CandidType, Repr, BEq, Inhabited

structure VetkdPublicKeyResult where
  public_key : ByteArray
  deriving CandidType, Repr, BEq, Inhabited

def vetkdPublicKey (args : VetkdPublicKeyArgs) : Call VetkdPublicKeyResult := call canister "vetkd_public_key" args

structure VetkdDeriveKeyArgs where
  /-- Which key: the same input and context always give the same one. -/
  input : ByteArray
  /-- What the key is for, to keep the keys for different things apart. -/
  context : ByteArray
  /-- The key comes encrypted for the one that has the secret key to this. -/
  transport_public_key : ByteArray
  key_id : VetkdKeyId
  deriving CandidType, Repr, BEq, Inhabited

structure VetkdDeriveKeyResult where
  encrypted_key : ByteArray
  deriving CandidType, Repr, BEq, Inhabited

/-- Derives a key that not even the nodes see, for whoever has the secret transport key. -/
def vetkdDeriveKey (args : VetkdDeriveKeyArgs) : Call VetkdDeriveKeyResult :=
  { call canister "vetkd_derive_key" args with
    cycles := keyCost args.key_id.name <| System.costVetkdDeriveKey args.key_id.name <| match args.key_id.curve with
      | .bls12_381_g2 => 0 }

/-! ## Snapshots -/

structure Snapshot where
  id : ByteArray
  taken_at_timestamp : UInt64
  total_size : UInt64
  deriving CandidType, Repr, BEq, Inhabited

structure TakeCanisterSnapshotArgs where
  canister_id : Principal
  /-- A snapshot to delete when there is a new one. -/
  replace_snapshot : Option ByteArray := none
  uninstall_code : Option Bool := none
  sender_canister_version : Option UInt64 := none
  deriving CandidType, Repr, BEq, Inhabited

/-- Keeps the code and all data of a stopped canister as they are now. -/
def takeCanisterSnapshot (args : TakeCanisterSnapshotArgs) : Call Snapshot := call canister "take_canister_snapshot" args

structure LoadCanisterSnapshotArgs where
  canister_id : Principal
  snapshot_id : ByteArray
  sender_canister_version : Option UInt64 := none
  deriving CandidType, Repr, BEq, Inhabited

/-- Makes a stopped canister what it was when the snapshot was taken. -/
def loadCanisterSnapshot (args : LoadCanisterSnapshotArgs) : Call Unit := call canister "load_canister_snapshot" args

structure ListCanisterSnapshotsArgs where
  canister_id : Principal
  deriving CandidType, Repr, BEq, Inhabited

def listCanisterSnapshots (args : ListCanisterSnapshotsArgs) : Call (Array Snapshot) := call canister "list_canister_snapshots" args

structure DeleteCanisterSnapshotArgs where
  canister_id : Principal
  snapshot_id : ByteArray
  deriving CandidType, Repr, BEq, Inhabited

def deleteCanisterSnapshot (args : DeleteCanisterSnapshotArgs) : Call Unit := call canister "delete_canister_snapshot" args

/-- The value of a global variable of a module. -/
inductive ExportedGlobal where
  | i32 (_ : Int32)
  | i64 (_ : Int64)
  | f32 (_ : Float32)
  | f64 (_ : Float)
  | v128 (_ : Nat)
  deriving CandidType, Repr, BEq, Inhabited

inductive GlobalTimer where
  | inactive
  /-- Nanoseconds since the beginning of 1970. -/
  | active (_ : UInt64)
  deriving CandidType, Repr, BEq, Inhabited

inductive OnLowWasmMemoryHookStatus where
  | condition_not_satisfied
  | ready
  | executed
  deriving CandidType, Repr, BEq, Inhabited

structure ReadCanisterSnapshotMetadataArgs where
  canister_id : Principal
  snapshot_id : ByteArray
  deriving CandidType, Repr, BEq, Inhabited

structure ReadCanisterSnapshotMetadataResponse where
  source : SnapshotSource
  taken_at_timestamp : UInt64
  wasm_module_size : UInt64
  globals : Array ExportedGlobal
  wasm_memory_size : UInt64
  stable_memory_size : UInt64
  wasm_chunk_store : Array ChunkHash
  canister_version : UInt64
  certified_data : ByteArray
  global_timer : Option GlobalTimer := none
  on_low_wasm_memory_hook_status : Option OnLowWasmMemoryHookStatus := none
  deriving CandidType, Repr, BEq, Inhabited

def readCanisterSnapshotMetadata (args : ReadCanisterSnapshotMetadataArgs) : Call ReadCanisterSnapshotMetadataResponse :=
  call canister "read_canister_snapshot_metadata" args

inductive SnapshotDataKind where
  | wasm_module (offset : UInt64) (size : UInt64)
  | wasm_memory (offset : UInt64) (size : UInt64)
  | stable_memory (offset : UInt64) (size : UInt64)
  | wasm_chunk (hash : ByteArray)
  deriving CandidType, Repr, BEq, Inhabited

structure ReadCanisterSnapshotDataArgs where
  canister_id : Principal
  snapshot_id : ByteArray
  kind : SnapshotDataKind
  deriving CandidType, Repr, BEq, Inhabited

structure ReadCanisterSnapshotDataResponse where
  chunk : ByteArray
  deriving CandidType, Repr, BEq, Inhabited

def readCanisterSnapshotData (args : ReadCanisterSnapshotDataArgs) : Call ReadCanisterSnapshotDataResponse :=
  call canister "read_canister_snapshot_data" args

structure UploadCanisterSnapshotMetadataArgs where
  canister_id : Principal
  replace_snapshot : Option ByteArray := none
  wasm_module_size : UInt64
  globals : Array ExportedGlobal
  wasm_memory_size : UInt64
  stable_memory_size : UInt64
  certified_data : ByteArray
  global_timer : Option GlobalTimer := none
  on_low_wasm_memory_hook_status : Option OnLowWasmMemoryHookStatus := none
  deriving CandidType, Repr, BEq, Inhabited

structure UploadCanisterSnapshotMetadataResponse where
  snapshot_id : ByteArray
  deriving CandidType, Repr, BEq, Inhabited

/-- Begins a snapshot that `uploadCanisterSnapshotData` fills. -/
def uploadCanisterSnapshotMetadata (args : UploadCanisterSnapshotMetadataArgs) : Call UploadCanisterSnapshotMetadataResponse :=
  call canister "upload_canister_snapshot_metadata" args

inductive SnapshotDataOffset where
  | wasm_module (offset : UInt64)
  | wasm_memory (offset : UInt64)
  | stable_memory (offset : UInt64)
  | wasm_chunk
  deriving CandidType, Repr, BEq, Inhabited

structure UploadCanisterSnapshotDataArgs where
  canister_id : Principal
  snapshot_id : ByteArray
  kind : SnapshotDataOffset
  chunk : ByteArray
  deriving CandidType, Repr, BEq, Inhabited

def uploadCanisterSnapshotData (args : UploadCanisterSnapshotDataArgs) : Call Unit := call canister "upload_canister_snapshot_data" args

/-! ## Subnets -/

structure SubnetInfoArgs where
  subnet_id : Principal
  deriving CandidType, Repr, BEq, Inhabited

structure SubnetInfoResult where
  replica_version : String
  registry_version : UInt64
  deriving CandidType, Repr, BEq, Inhabited

def subnetInfo (args : SubnetInfoArgs) : Call SubnetInfoResult := call canister "subnet_info" args

structure SubnetMetricsArgs where
  subnet_id : Principal
  deriving CandidType, Repr, BEq, Inhabited

/-- All but the first are as of an earlier block. -/
structure SubnetMetricsResult where
  /-- The number of the block in which the call is worked on. -/
  block_height : Nat
  num_canisters : Nat
  /-- The size of the data of the canisters, as of at most 10 blocks before. -/
  canister_state_bytes : Nat
  /-- The cycles that the canisters have used, also where they do not have to pay. -/
  consumed_cycles_total : Nat
  /-- The number of messages worked on. -/
  update_transactions_total : Nat
  /-- In millions, with what the system does for the canisters. -/
  million_round_instructions_total : Nat
  deriving CandidType, Repr, BEq, Inhabited

def subnetMetrics (args : SubnetMetricsArgs) : Call SubnetMetricsResult := call canister "subnet_metrics" args

structure NodeMetrics where
  node_id : Principal
  num_blocks_proposed_total : UInt64
  num_block_failures_total : UInt64
  deriving CandidType, Repr, BEq, Inhabited

structure NodeMetricsHistoryArgs where
  subnet_id : Principal
  start_at_timestamp_nanos : UInt64
  deriving CandidType, Repr, BEq, Inhabited

/-- The metrics of all nodes at the end of a day. -/
structure NodeMetricsRecord where
  timestamp_nanos : UInt64
  node_metrics : Array NodeMetrics
  deriving CandidType, Repr, BEq, Inhabited

def nodeMetricsHistory (args : NodeMetricsHistoryArgs) : Call (Array NodeMetricsRecord) := call canister "node_metrics_history" args

/-- Canisters whose identifiers follow each other, the last one included. -/
structure CanisterIdRange where
  start : Principal
  «end» : Principal
  deriving CandidType, Repr, BEq, Inhabited

structure ListCanistersResult where
  canisters : Array CanisterIdRange
  deriving CandidType, Repr, BEq, Inhabited

/-- The canisters of a subnet, for its administrators. -/
def listCanisters : Call ListCanistersResult := { call canister "list_canisters" () with isQuery := true }

/-! ## Only on a local network -/

structure ProvisionalCreateCanisterWithCyclesArgs where
  amount : Option Nat := none
  settings : Option CanisterSettings := none
  specified_id : Option Principal := none
  sender_canister_version : Option UInt64 := none
  deriving CandidType, Repr, BEq, Inhabited

/-- Makes a canister with cycles out of nothing. -/
def provisionalCreateCanisterWithCycles (args : ProvisionalCreateCanisterWithCyclesArgs) : Call CreateCanisterResult :=
  call canister "provisional_create_canister_with_cycles" args

structure ProvisionalTopUpCanisterArgs where
  canister_id : Principal
  amount : Nat
  deriving CandidType, Repr, BEq, Inhabited

/-- Gives a canister cycles out of nothing. -/
def provisionalTopUpCanister (args : ProvisionalTopUpCanisterArgs) : Call Unit := call canister "provisional_top_up_canister" args

end IC.Management

import IC
open IC Management

/-! The functions for the management canister. The tests call nearly all of them for real. Most methods
just pass on what they get, so that the tests see what the system says, after Lean has read and written it. -/

/-! ## The examples in the documentation of `IC.Management` -/

/-- Makes a canister that begins with a trillion cycles. -/
@[update] def spawn (wasm_module : ByteArray) : Update Principal := do
  let { canister_id } ← await (createCanister (cycles := 1_000_000_000_000))
  await (installCode { canister_id, wasm_module, mode := .install })
  return canister_id

@[update] def price : Update String := do
  let response ← await (httpRequest { url := "https://example.com/price", max_response_bytes := some 1000 })
  return String.fromUTF8! response.body

/-! ## Canisters -/

@[update] def create (settings : Option CanisterSettings) (cycles : Nat) : Update Principal := do
  return (← await (createCanister { settings } cycles)).canister_id
@[update] def install (args : InstallCodeArgs) : Update Unit := await (installCode args)
@[update] def upload (args : UploadChunkArgs) : Update ChunkHash := await (uploadChunk args)
@[update] def chunks (args : StoredChunksArgs) : Update (Array ChunkHash) := await (storedChunks args)
@[update] def installChunks (args : InstallChunkedCodeArgs) : Update Unit := await (installChunkedCode args)
@[update] def clearChunks (args : ClearChunkStoreArgs) : Update Unit := await (clearChunkStore args)
@[update] def change (args : UpdateSettingsArgs) : Update Unit := await (updateSettings args)
@[update] def uninstall (args : UninstallCodeArgs) : Update Unit := await (uninstallCode args)
@[update] def start (args : StartCanisterArgs) : Update Unit := await (startCanister args)
@[update] def stop (args : StopCanisterArgs) : Update Unit := await (stopCanister args)
@[update] def delete (args : DeleteCanisterArgs) : Update Unit := await (deleteCanister args)
@[update] def deposit (args : DepositCyclesArgs) (cycles : Nat) : Update Unit := await (depositCycles args cycles)
@[update] def topUp (args : ProvisionalTopUpCanisterArgs) : Update Unit := await (provisionalTopUpCanister args)

@[update] def status (args : CanisterStatusArgs) : Update CanisterStatusResult := await (canisterStatus args)
@[update] def metrics (args : CanisterMetricsArgs) : Update CanisterMetricsResult := await (canisterMetrics args)
@[update] def info (args : CanisterInfoArgs) : Update CanisterInfoResult := await (canisterInfo args)
@[update] def metadata (args : CanisterMetadataArgs) : Update CanisterMetadataResult := await (canisterMetadata args)
@[update] def logs (args : FetchCanisterLogsArgs) : Update FetchCanisterLogsResult := await (fetchCanisterLogs args)
/-- The same as a query, which only the canister itself can make. -/
@[composite_query] def statusInQuery (args : CanisterStatusArgs) : CompositeQuery CanisterStatusResult := await (canisterStatus args)

@[update] def takeSnapshot (args : TakeCanisterSnapshotArgs) : Update Snapshot := await (takeCanisterSnapshot args)
@[update] def loadSnapshot (args : LoadCanisterSnapshotArgs) : Update Unit := await (loadCanisterSnapshot args)
@[update] def snapshots (args : ListCanisterSnapshotsArgs) : Update (Array Snapshot) := await (listCanisterSnapshots args)
@[update] def deleteSnapshot (args : DeleteCanisterSnapshotArgs) : Update Unit := await (deleteCanisterSnapshot args)
@[update] def snapshotMetadata (args : ReadCanisterSnapshotMetadataArgs) : Update ReadCanisterSnapshotMetadataResponse :=
  await (readCanisterSnapshotMetadata args)
@[update] def snapshotData (args : ReadCanisterSnapshotDataArgs) : Update ReadCanisterSnapshotDataResponse :=
  await (readCanisterSnapshotData args)
@[update] def uploadMetadata (args : UploadCanisterSnapshotMetadataArgs) : Update UploadCanisterSnapshotMetadataResponse :=
  await (uploadCanisterSnapshotMetadata args)
@[update] def uploadData (args : UploadCanisterSnapshotDataArgs) : Update Unit := await (uploadCanisterSnapshotData args)

/-! ## The subnet -/

@[update] def subnet (args : SubnetInfoArgs) : Update SubnetInfoResult := await (subnetInfo args)
@[update] def subnetNumbers (args : SubnetMetricsArgs) : Update SubnetMetricsResult := await (subnetMetrics args)
@[update] def nodeHistory (args : NodeMetricsHistoryArgs) : Update (Array NodeMetricsRecord) := await (nodeMetricsHistory args)
@[update] def randomness : Update ByteArray := await rawRand

/-! ## Requests over HTTP -/

/-- How often a request came back, with whatever. -/
state answers : Nat := 0

/-- Only what is the same at every node, and what the request said besides. -/
@[query] def strip (args : HttpTransformArgs) : HttpRequestResult :=
  { args.response with headers := #[], body := args.response.body ++ args.context }

@[update] def fetch (url : String) : Update HttpRequestResult := do
  let transform := { function := ← methodRef% strip, context := "!".toUTF8 }
  let response ← await (httpRequest { url, max_response_bytes := some 2000, transform := some transform })
  answers.modify (· + 1)
  return response

/-- Any request. The second part of the result is how many cycles it cost. -/
@[update] def request (args : HttpRequestArgs) (seconds : Nat) : Update (Except String HttpRequestResult × Nat) := do
  let before ← cycleBalance
  let response ← tryAwait (httpRequest args { time := IC.seconds seconds })
  return (response.mapError toString, before - (← cycleBalance))

@[update] def flexible (args : FlexibleHttpRequestArgs) : Update FlexibleHttpRequestResult := await (flexibleHttpRequest args)

@[query] def getAnswers : Read Nat := answers.get

/-! ## Keys -/

@[update] def signEcdsa (curve : EcdsaCurve) (name : String) (message_hash : ByteArray) : Update (ByteArray × ByteArray) := do
  let key_id := { curve, name }
  let derivation_path := #["a".toUTF8]
  let { signature } ← await (signWithEcdsa { message_hash, derivation_path, key_id })
  let { public_key, .. } ← await (ecdsaPublicKey { derivation_path, key_id })
  return (public_key, signature)

@[update] def signSchnorr (algorithm : SchnorrAlgorithm) (name : String) (message : ByteArray) : Update (ByteArray × ByteArray) := do
  let key_id := { algorithm, name }
  let { public_key, .. } ← await (schnorrPublicKey { derivation_path := #[], key_id })
  let { signature } ← await (signWithSchnorr { message, derivation_path := #[], key_id })
  return (public_key, signature)

@[update] def deriveKey (name : String) (input transport_public_key : ByteArray) : Update (ByteArray × ByteArray) := do
  let key_id := { curve := .bls12_381_g2, name }
  let context := "tests".toUTF8
  let { public_key, .. } ← await (vetkdPublicKey { context, key_id })
  let { encrypted_key } ← await (vetkdDeriveKey { input, context, transport_public_key, key_id })
  return (public_key, encrypted_key)

export_canister

/-!
The System API: every function a canister can import from the Internet Computer, on
Lean's types and otherwise as the interface specification has it
(https://docs.internetcomputer.org/references/ic-interface-spec/canister-interface).

This is the bottom layer. Nothing here is checked, except in `stableGrow`: a function called in a context that
does not have it traps, and so does one given an argument the system refuses. Canister
code uses `IC.Api` and the modules above it, whose types say where a function may be
called.

The functions are defined in C by Lasm's Internet Computer target (`lasm/src/ic/lasm_ic0_lean.c`)
and exist only in a canister. Elsewhere Lean code that refers to them can be compiled and
proved about, but not run.
-/

namespace IC.System

/-! ## The message -/

@[extern "lasm_ic0_msg_arg_data"] opaque msgArgData : BaseIO ByteArray
@[extern "lasm_ic0_msg_caller"] opaque msgCaller : BaseIO ByteArray
@[extern "lasm_ic0_msg_caller_info_data"] opaque msgCallerInfoData : BaseIO ByteArray
@[extern "lasm_ic0_msg_caller_info_signer"] opaque msgCallerInfoSigner : BaseIO ByteArray
@[extern "lasm_ic0_msg_reject_code"] opaque msgRejectCode : BaseIO UInt32
@[extern "lasm_ic0_msg_reject_msg"] opaque msgRejectMsg : BaseIO String
@[extern "lasm_ic0_msg_deadline"] opaque msgDeadline : BaseIO UInt64
@[extern "lasm_ic0_msg_method_name"] opaque msgMethodName : BaseIO String
@[extern "lasm_ic0_accept_message"] opaque acceptMessage : BaseIO Unit
@[extern "lasm_ic0_msg_reply_data_append"] opaque msgReplyDataAppend (data : @& ByteArray) : BaseIO Unit
@[extern "lasm_ic0_msg_reply"] opaque msgReply : BaseIO Unit
@[extern "lasm_ic0_msg_reject"] opaque msgReject (message : @& String) : BaseIO Unit

/-! ## Cycles

A 128-bit argument is passed as its high and its low half. -/

@[extern "lasm_ic0_msg_cycles_available"] opaque msgCyclesAvailable : BaseIO Nat
@[extern "lasm_ic0_msg_cycles_refunded"] opaque msgCyclesRefunded : BaseIO Nat
@[extern "lasm_ic0_msg_cycles_accept"] opaque msgCyclesAccept (high low : UInt64) : BaseIO Nat
@[extern "lasm_ic0_cycles_burn"] opaque cyclesBurn (high low : UInt64) : BaseIO Nat
@[extern "lasm_ic0_canister_cycle_balance"] opaque canisterCycleBalance : BaseIO Nat
@[extern "lasm_ic0_canister_liquid_cycle_balance"] opaque canisterLiquidCycleBalance : BaseIO Nat

/-! ## The canister and its subnet -/

@[extern "lasm_ic0_canister_self"] opaque canisterSelf : BaseIO ByteArray
@[extern "lasm_ic0_canister_status"] opaque canisterStatus : BaseIO UInt32
@[extern "lasm_ic0_canister_version"] opaque canisterVersion : BaseIO UInt64
@[extern "lasm_ic0_subnet_self"] opaque subnetSelf : BaseIO ByteArray
@[extern "lasm_ic0_subnet_self_node_count"] opaque subnetSelfNodeCount : BaseIO UInt32
@[extern "lasm_ic0_is_controller"] opaque isController (principal : @& ByteArray) : BaseIO Bool

/-! ## Calls

`callNew` begins a call and `callPerform` makes it. When it does, exactly one of the
callbacks runs, in a later message execution: `onReply` or `onReject` for the response,
and `onCleanup` if that one trapped. -/

@[extern "lasm_ic0_call_new"]
opaque callNew (callee : @& ByteArray) (method : @& String) (onReply onReject onCleanup : BaseIO Unit) : BaseIO Unit
/-- A call without callbacks: its response is dropped. -/
@[extern "lasm_ic0_call_new_oneway"]
opaque callNewOneway (callee : @& ByteArray) (method : @& String) : BaseIO Unit
@[extern "lasm_ic0_call_data_append"] opaque callDataAppend (data : @& ByteArray) : BaseIO Unit
@[extern "lasm_ic0_call_with_best_effort_response"]
opaque callWithBestEffortResponse (timeoutSeconds : UInt32) : BaseIO Unit
@[extern "lasm_ic0_call_cycles_add"] opaque callCyclesAdd (high low : UInt64) : BaseIO Unit
/-- `0` if the call was made. -/
@[extern "lasm_ic0_call_perform"] opaque callPerform : BaseIO UInt32

/-! ## Debugging and traps -/

@[extern "lasm_ic0_debug_print"] opaque debugPrint (text : @& String) : BaseIO Unit
/-- Ends the message execution and undoes what it did. It does not return. -/
@[extern "lasm_ic0_trap"] opaque trap (message : @& String) : BaseIO Unit

/-! ## Stable memory

Sizes are in bytes, except those of `stableSize` and `stableGrow`, which are in pages of
64 KiB. `stableGrow` answers with the size before it, or with `2^64 - 1` if there is not so much stable
memory. If the canister does not have the cycles to pay for it, the message traps.

`state`, `stable state` and `Region` divide stable memory in a way of their own (`IC.Stable`). A canister that
writes to it with these functions cannot use them. -/

@[extern "lasm_ic0_stable_size"] opaque stableSize : BaseIO UInt64
/-- `stableGrow` without its check, for the regions themselves. -/
@[extern "lasm_ic0_stable_grow"] opaque stableGrowUnchecked (newPages : UInt64) : BaseIO UInt64
@[extern "lasm_ic0_stable_read"] opaque stableRead (offset size : UInt64) : BaseIO ByteArray
/-- Writes `size` bytes of `data`, from `start`, to `offset`. -/
@[extern "lasm_ic0_stable_write"]
opaque stableWrite (offset : UInt64) (data : @& ByteArray) (start size : UInt64) : BaseIO Unit

/-- What stable memory begins with if it is divided into regions. -/
def regionsMagic : ByteArray := "MGR\x01".toUTF8

/-- Adds pages at the end. This traps if there are regions, which take the pages behind them when they grow, whatever is in there. -/
def stableGrow (newPages : UInt64) : BaseIO UInt64 := do
  if (← stableSize) != 0 then if (← stableRead 0 4) == regionsMagic then
    trap "stable memory is divided into regions, and a new page behind them would be overwritten when one of them grows. So a canister with a \
      `state`, a `stable state` or regions cannot use `stableGrow`. Use a `region`, which can grow by itself"
  stableGrowUnchecked newPages

/-! ## Certified data and the root key -/

@[extern "lasm_ic0_root_key"] opaque rootKey : BaseIO ByteArray
@[extern "lasm_ic0_certified_data_set"] opaque certifiedDataSet (data : @& ByteArray) : BaseIO Unit
@[extern "lasm_ic0_data_certificate_present"] opaque dataCertificatePresent : BaseIO Bool
@[extern "lasm_ic0_data_certificate"] opaque dataCertificate : BaseIO ByteArray

/-! ## Time, counters and the kind of execution

Times are in nanoseconds since 1970. -/

@[extern "lasm_ic0_time"] opaque time : BaseIO UInt64
@[extern "lasm_ic0_global_timer_set"] opaque globalTimerSet (timestamp : UInt64) : BaseIO UInt64
@[extern "lasm_ic0_performance_counter"] opaque performanceCounter (type : UInt32) : BaseIO UInt64
@[extern "lasm_ic0_in_replicated_execution"] opaque inReplicatedExecution : BaseIO Bool

/-! ## Costs

What a call costs, in cycles, before it is made. The last three answer with the System
API's code for a curve, an algorithm or a key that the subnet does not know. -/

@[extern "lasm_ic0_cost_call"] opaque costCall (methodNameSize payloadSize : UInt64) : BaseIO Nat
@[extern "lasm_ic0_cost_create_canister"] opaque costCreateCanister : BaseIO Nat
/-- `params` is the Candid encoding that `ic0.cost_http_request_v2` specifies. -/
@[extern "lasm_ic0_cost_http_request"] opaque costHttpRequest (params : @& ByteArray) : BaseIO Nat
@[extern "lasm_ic0_cost_sign_with_ecdsa"]
opaque costSignWithEcdsa (keyName : @& String) (curve : UInt32) : BaseIO (Except UInt32 Nat)
@[extern "lasm_ic0_cost_sign_with_schnorr"]
opaque costSignWithSchnorr (keyName : @& String) (algorithm : UInt32) : BaseIO (Except UInt32 Nat)
@[extern "lasm_ic0_cost_vetkd_derive_key"]
opaque costVetkdDeriveKey (keyName : @& String) (curve : UInt32) : BaseIO (Except UInt32 Nat)

/-! ## Environment variables -/

@[extern "lasm_ic0_env_var_count"] opaque envVarCount : BaseIO UInt32
@[extern "lasm_ic0_env_var_name"] opaque envVarName (index : UInt32) : BaseIO String
@[extern "lasm_ic0_env_var_name_exists"] opaque envVarNameExists (name : @& String) : BaseIO Bool
@[extern "lasm_ic0_env_var_value"] opaque envVarValue (name : @& String) : BaseIO String

end IC.System

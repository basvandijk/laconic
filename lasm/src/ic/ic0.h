/*
 * The Internet Computer's System API ("ic0") as C functions, one per function of the
 * interface specification and with its name:
 * https://docs.internetcomputer.org/references/ic-interface-spec/canister-interface
 *
 * lasm_ic0.c defines them for `lasm build --target ic`. Pointers and sizes have the
 * program's own width; the host converts them to the module's address type.
 * The deprecated functions that only 32-bit modules may import are left out:
 * each has a 128-bit or 64-bit successor here.
 */
#pragma once
#include <stdint.h>
#include <stddef.h>

/* Arguments, caller, reply and reject. */
size_t ic0_msg_arg_data_size(void);
void ic0_msg_arg_data_copy(void *dst, size_t offset, size_t size);
size_t ic0_msg_caller_size(void);
void ic0_msg_caller_copy(void *dst, size_t offset, size_t size);
size_t ic0_msg_caller_info_data_size(void);
void ic0_msg_caller_info_data_copy(void *dst, size_t offset, size_t size);
size_t ic0_msg_caller_info_signer_size(void);
void ic0_msg_caller_info_signer_copy(void *dst, size_t offset, size_t size);
uint32_t ic0_msg_reject_code(void);
size_t ic0_msg_reject_msg_size(void);
void ic0_msg_reject_msg_copy(void *dst, size_t offset, size_t size);
uint64_t ic0_msg_deadline(void);
void ic0_msg_reply_data_append(const void *src, size_t size);
void ic0_msg_reply(void);
void ic0_msg_reject(const void *src, size_t size);
size_t ic0_msg_method_name_size(void);
void ic0_msg_method_name_copy(void *dst, size_t offset, size_t size);
void ic0_accept_message(void);

/* Cycles: 128-bit amounts as 16 little-endian bytes at dst. */
void ic0_msg_cycles_available128(void *dst);
void ic0_msg_cycles_refunded128(void *dst);
void ic0_msg_cycles_accept128(uint64_t high, uint64_t low, void *dst);
void ic0_cycles_burn128(uint64_t high, uint64_t low, void *dst);
void ic0_canister_cycle_balance128(void *dst);
void ic0_canister_liquid_cycle_balance128(void *dst);

/* The canister and its subnet. */
size_t ic0_canister_self_size(void);
void ic0_canister_self_copy(void *dst, size_t offset, size_t size);
uint32_t ic0_canister_status(void);
uint64_t ic0_canister_version(void);
size_t ic0_subnet_self_size(void);
void ic0_subnet_self_copy(void *dst, size_t offset, size_t size);
uint32_t ic0_subnet_self_node_count(void);

/* Inter-canister calls. The callbacks are table indices of functions void(address),
 * as the module sees them; lasm_ic.h has lasm_ic_call_new, which takes Lean closures. */
void ic0_call_new(const void *callee, size_t callee_size, const void *name, size_t name_size,
    uintptr_t reply_fun, uintptr_t reply_env, uintptr_t reject_fun, uintptr_t reject_env);
void ic0_call_on_cleanup(uintptr_t fun, uintptr_t env);
void ic0_call_data_append(const void *src, size_t size);
void ic0_call_with_best_effort_response(uint32_t timeout_seconds);
void ic0_call_cycles_add128(uint64_t high, uint64_t low);
uint32_t ic0_call_perform(void);

/* Stable memory. */
uint64_t ic0_stable64_size(void);
uint64_t ic0_stable64_grow(uint64_t new_pages);
void ic0_stable64_write(uint64_t offset, const void *src, uint64_t size);
void ic0_stable64_read(void *dst, uint64_t offset, uint64_t size);

/* Certified data and the root key. */
size_t ic0_root_key_size(void);
void ic0_root_key_copy(void *dst, size_t offset, size_t size);
void ic0_certified_data_set(const void *src, size_t size);
uint32_t ic0_data_certificate_present(void);
size_t ic0_data_certificate_size(void);
void ic0_data_certificate_copy(void *dst, size_t offset, size_t size);

/* Time, counters and the execution environment. */
uint64_t ic0_time(void);
uint64_t ic0_global_timer_set(uint64_t timestamp);
uint64_t ic0_performance_counter(uint32_t type);
uint32_t ic0_is_controller(const void *src, size_t size);
uint32_t ic0_in_replicated_execution(void);

/* Costs of calls, before making them. The last three return 0, or a code for a
 * curve, algorithm or key the subnet does not know. */
void ic0_cost_call(uint64_t method_name_size, uint64_t payload_size, void *dst);
void ic0_cost_create_canister(void *dst);
void ic0_cost_http_request_v2(const void *params, size_t params_size, void *dst);
uint32_t ic0_cost_sign_with_ecdsa(const void *key_name, size_t key_name_size, uint32_t curve, void *dst);
uint32_t ic0_cost_sign_with_schnorr(const void *key_name, size_t key_name_size, uint32_t algorithm, void *dst);
uint32_t ic0_cost_vetkd_derive_key(const void *key_name, size_t key_name_size, uint32_t curve, void *dst);

/* The canister's environment variables. */
size_t ic0_env_var_count(void);
size_t ic0_env_var_name_size(size_t index);
void ic0_env_var_name_copy(size_t index, void *dst, size_t offset, size_t size);
uint32_t ic0_env_var_name_exists(const void *name, size_t name_size);
size_t ic0_env_var_value_size(const void *name, size_t name_size);
void ic0_env_var_value_copy(const void *name, size_t name_size, void *dst, size_t offset, size_t size);

/* Debugging and traps. */
void ic0_debug_print(const void *src, size_t size);
_Noreturn void ic0_trap(const void *src, size_t size);

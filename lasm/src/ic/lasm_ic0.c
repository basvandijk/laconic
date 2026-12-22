/*
 * ic0.h on the module's imports. The program is compiled as wasm64. Unless the canister
 * is to be a 64-bit module, its memory is then lowered to 32 bits (Binaryen
 * --memory64-lowering), and each address and size fits the i32 that the System API takes
 * from a 32-bit module. An index the program computes wrongly must not wrap to a valid
 * one: `I` traps on a larger value.
 */
#include "ic0.h"

/* Addresses and sizes as the System API has them: ic-link.mjs says uint32_t or uint64_t. */
typedef LASM_IC_ADDRESS address;
static inline address A(const void *pointer) { return (address)(uintptr_t)pointer; }
static inline address I(uintptr_t value) { if (value > (address)-1) __builtin_trap(); return (address)value; }
#define IC0(result, name, ...) __attribute__((import_module("ic0"), import_name(#name))) result import_##name(__VA_ARGS__)

IC0(address, msg_arg_data_size, void);
IC0(void, msg_arg_data_copy, address, address, address);
IC0(address, msg_caller_size, void);
IC0(void, msg_caller_copy, address, address, address);
IC0(address, msg_caller_info_data_size, void);
IC0(void, msg_caller_info_data_copy, address, address, address);
IC0(address, msg_caller_info_signer_size, void);
IC0(void, msg_caller_info_signer_copy, address, address, address);
IC0(uint32_t, msg_reject_code, void);
IC0(address, msg_reject_msg_size, void);
IC0(void, msg_reject_msg_copy, address, address, address);
IC0(uint64_t, msg_deadline, void);
IC0(void, msg_reply_data_append, address, address);
IC0(void, msg_reply, void);
IC0(void, msg_reject, address, address);
IC0(address, msg_method_name_size, void);
IC0(void, msg_method_name_copy, address, address, address);
IC0(void, accept_message, void);
IC0(void, msg_cycles_available128, address);
IC0(void, msg_cycles_refunded128, address);
IC0(void, msg_cycles_accept128, uint64_t, uint64_t, address);
IC0(void, cycles_burn128, uint64_t, uint64_t, address);
IC0(void, canister_cycle_balance128, address);
IC0(void, canister_liquid_cycle_balance128, address);
IC0(address, canister_self_size, void);
IC0(void, canister_self_copy, address, address, address);
IC0(uint32_t, canister_status, void);
IC0(uint64_t, canister_version, void);
IC0(address, subnet_self_size, void);
IC0(void, subnet_self_copy, address, address, address);
IC0(uint32_t, subnet_self_node_count, void);
IC0(void, call_new, address, address, address, address, address, address, address, address);
IC0(void, call_on_cleanup, address, address);
IC0(void, call_data_append, address, address);
IC0(void, call_with_best_effort_response, uint32_t);
IC0(void, call_cycles_add128, uint64_t, uint64_t);
IC0(uint32_t, call_perform, void);
IC0(uint64_t, stable64_size, void);
IC0(uint64_t, stable64_grow, uint64_t);
IC0(void, stable64_write, uint64_t, uint64_t, uint64_t);
IC0(void, stable64_read, uint64_t, uint64_t, uint64_t);
IC0(address, root_key_size, void);
IC0(void, root_key_copy, address, address, address);
IC0(void, certified_data_set, address, address);
IC0(uint32_t, data_certificate_present, void);
IC0(address, data_certificate_size, void);
IC0(void, data_certificate_copy, address, address, address);
IC0(uint64_t, time, void);
IC0(uint64_t, global_timer_set, uint64_t);
IC0(uint64_t, performance_counter, uint32_t);
IC0(uint32_t, is_controller, address, address);
IC0(uint32_t, in_replicated_execution, void);
IC0(void, cost_call, uint64_t, uint64_t, address);
IC0(void, cost_create_canister, address);
IC0(void, cost_http_request_v2, address, address, address);
IC0(uint32_t, cost_sign_with_ecdsa, address, address, uint32_t, address);
IC0(uint32_t, cost_sign_with_schnorr, address, address, uint32_t, address);
IC0(uint32_t, cost_vetkd_derive_key, address, address, uint32_t, address);
IC0(address, env_var_count, void);
IC0(address, env_var_name_size, address);
IC0(void, env_var_name_copy, address, address, address, address);
IC0(uint32_t, env_var_name_exists, address, address);
IC0(address, env_var_value_size, address, address);
IC0(void, env_var_value_copy, address, address, address, address, address);
IC0(void, debug_print, address, address);
IC0(void, trap, address, address);

#define SIZED(name) \
    size_t ic0_##name##_size(void) { return import_##name##_size(); } \
    void ic0_##name##_copy(void *dst, size_t offset, size_t size) { import_##name##_copy(A(dst), I(offset), I(size)); }
SIZED(msg_arg_data)
SIZED(msg_caller)
SIZED(msg_caller_info_data)
SIZED(msg_caller_info_signer)
SIZED(msg_reject_msg)
SIZED(msg_method_name)
SIZED(canister_self)
SIZED(subnet_self)
SIZED(root_key)
SIZED(data_certificate)

uint32_t ic0_msg_reject_code(void) { return import_msg_reject_code(); }
uint64_t ic0_msg_deadline(void) { return import_msg_deadline(); }
void ic0_msg_reply_data_append(const void *src, size_t size) { import_msg_reply_data_append(A(src), I(size)); }
void ic0_msg_reply(void) { import_msg_reply(); }
void ic0_msg_reject(const void *src, size_t size) { import_msg_reject(A(src), I(size)); }
void ic0_accept_message(void) { import_accept_message(); }

void ic0_msg_cycles_available128(void *dst) { import_msg_cycles_available128(A(dst)); }
void ic0_msg_cycles_refunded128(void *dst) { import_msg_cycles_refunded128(A(dst)); }
void ic0_msg_cycles_accept128(uint64_t high, uint64_t low, void *dst) { import_msg_cycles_accept128(high, low, A(dst)); }
void ic0_cycles_burn128(uint64_t high, uint64_t low, void *dst) { import_cycles_burn128(high, low, A(dst)); }
void ic0_canister_cycle_balance128(void *dst) { import_canister_cycle_balance128(A(dst)); }
void ic0_canister_liquid_cycle_balance128(void *dst) { import_canister_liquid_cycle_balance128(A(dst)); }

uint32_t ic0_canister_status(void) { return import_canister_status(); }
uint64_t ic0_canister_version(void) { return import_canister_version(); }
uint32_t ic0_subnet_self_node_count(void) { return import_subnet_self_node_count(); }

void ic0_call_new(const void *callee, size_t callee_size, const void *name, size_t name_size,
        uintptr_t reply_fun, uintptr_t reply_env, uintptr_t reject_fun, uintptr_t reject_env) {
    import_call_new(A(callee), I(callee_size), A(name), I(name_size), I(reply_fun), I(reply_env), I(reject_fun), I(reject_env));
}
void ic0_call_on_cleanup(uintptr_t fun, uintptr_t env) { import_call_on_cleanup(I(fun), I(env)); }
void ic0_call_data_append(const void *src, size_t size) { import_call_data_append(A(src), I(size)); }
void ic0_call_with_best_effort_response(uint32_t timeout_seconds) { import_call_with_best_effort_response(timeout_seconds); }
void ic0_call_cycles_add128(uint64_t high, uint64_t low) { import_call_cycles_add128(high, low); }
uint32_t ic0_call_perform(void) { return import_call_perform(); }

uint64_t ic0_stable64_size(void) { return import_stable64_size(); }
uint64_t ic0_stable64_grow(uint64_t new_pages) { return import_stable64_grow(new_pages); }
void ic0_stable64_write(uint64_t offset, const void *src, uint64_t size) { import_stable64_write(offset, A(src), size); }
void ic0_stable64_read(void *dst, uint64_t offset, uint64_t size) { import_stable64_read(A(dst), offset, size); }

void ic0_certified_data_set(const void *src, size_t size) { import_certified_data_set(A(src), I(size)); }
uint32_t ic0_data_certificate_present(void) { return import_data_certificate_present(); }

uint64_t ic0_time(void) { return import_time(); }
uint64_t ic0_global_timer_set(uint64_t timestamp) { return import_global_timer_set(timestamp); }
uint64_t ic0_performance_counter(uint32_t type) { return import_performance_counter(type); }
uint32_t ic0_is_controller(const void *src, size_t size) { return import_is_controller(A(src), I(size)); }
uint32_t ic0_in_replicated_execution(void) { return import_in_replicated_execution(); }

void ic0_cost_call(uint64_t method_name_size, uint64_t payload_size, void *dst) { import_cost_call(method_name_size, payload_size, A(dst)); }
void ic0_cost_create_canister(void *dst) { import_cost_create_canister(A(dst)); }
void ic0_cost_http_request_v2(const void *params, size_t params_size, void *dst) { import_cost_http_request_v2(A(params), I(params_size), A(dst)); }
uint32_t ic0_cost_sign_with_ecdsa(const void *key_name, size_t key_name_size, uint32_t curve, void *dst) {
    return import_cost_sign_with_ecdsa(A(key_name), I(key_name_size), curve, A(dst));
}
uint32_t ic0_cost_sign_with_schnorr(const void *key_name, size_t key_name_size, uint32_t algorithm, void *dst) {
    return import_cost_sign_with_schnorr(A(key_name), I(key_name_size), algorithm, A(dst));
}
uint32_t ic0_cost_vetkd_derive_key(const void *key_name, size_t key_name_size, uint32_t curve, void *dst) {
    return import_cost_vetkd_derive_key(A(key_name), I(key_name_size), curve, A(dst));
}

size_t ic0_env_var_count(void) { return import_env_var_count(); }
size_t ic0_env_var_name_size(size_t index) { return import_env_var_name_size(I(index)); }
void ic0_env_var_name_copy(size_t index, void *dst, size_t offset, size_t size) { import_env_var_name_copy(I(index), A(dst), I(offset), I(size)); }
uint32_t ic0_env_var_name_exists(const void *name, size_t name_size) { return import_env_var_name_exists(A(name), I(name_size)); }
size_t ic0_env_var_value_size(const void *name, size_t name_size) { return import_env_var_value_size(A(name), I(name_size)); }
void ic0_env_var_value_copy(const void *name, size_t name_size, void *dst, size_t offset, size_t size) {
    import_env_var_value_copy(A(name), I(name_size), A(dst), I(offset), I(size));
}

void ic0_debug_print(const void *src, size_t size) { import_debug_print(A(src), I(size)); }
_Noreturn void ic0_trap(const void *src, size_t size) { import_trap(A(src), I(size)); __builtin_unreachable(); }

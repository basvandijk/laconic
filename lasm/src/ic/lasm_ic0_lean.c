/*
 * The Internet Computer's System API for Lean code: one C function lasm_ic0_<name> per
 * operation, on Lean's own types, for `@[extern "lasm_ic0_<name>"] opaque … : BaseIO …`
 * declarations (docs/IC.md says how to write them). Lasm links this file into
 * every program that declares one of them. In a build for the Internet Computer
 * (-DLASM_IC) each calls the System API (ic0.h); in any other build it ends the program
 * with a message, so a canister's code still links, and its pure parts still run, on Node.
 */
#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include <lean/lean.h>

/* By this symbol the canister link finds the other build's copy of this file, to replace it. */
LEAN_EXPORT const char lasm_ic0_bindings[] = "ic0";

#ifdef LASM_IC
#include "lasm_ic.h"
#define IC0(result, name, parameters, ...) LEAN_EXPORT result lasm_ic0_##name parameters __VA_ARGS__

static lean_object *bytes_of(size_t size) { return lean_alloc_sarray(1, size, size); }
/* A function pair name_size, name_copy as a ByteArray, or as a String. */
#define COPY_BYTES(name) { size_t size = ic0_##name##_size(); lean_object *a = bytes_of(size); ic0_##name##_copy(lean_sarray_cptr(a), 0, size); return a; }
#define COPY_TEXT(name) { size_t size = ic0_##name##_size(); lean_object *a = bytes_of(size); ic0_##name##_copy(lean_sarray_cptr(a), 0, size); \
    lean_object *s = lean_mk_string_from_bytes((const char *)lean_sarray_cptr(a), size); lean_dec(a); return s; }
static size_t text_size(b_lean_obj_arg s) { return lean_string_size(s) - 1; }
/* A 128-bit number that the System API wrote, as a Nat. */
static lean_object *nat128(const uint64_t parts[2]) {
    lean_object *low = lean_uint64_to_nat(parts[0]);
    if (!parts[1]) return low;
    lean_object *high = lean_uint64_to_nat(parts[1]), *shift = lean_box(64);
    lean_object *shifted = lean_nat_shiftl(high, shift), *sum = lean_nat_add(shifted, low);
    lean_dec(high); lean_dec(shifted); lean_dec(low);
    return sum;
}
#define NAT128(call) { uint64_t parts[2] = { 0, 0 }; call; return nat128(parts); }
/* Except UInt32 Nat: the System API's error code, or the cost it wrote. */
static lean_object *cost_or_code(uint32_t code, const uint64_t parts[2]) {
    lean_object *result = lean_alloc_ctor(code ? 0 : 1, 1, 0);
    lean_ctor_set(result, 0, code ? lean_box_uint32(code) : nat128(parts));
    return result;
}
#define UNIT(...) { __VA_ARGS__; return lean_box(0); }
#else
static LEAN_NORETURN void unavailable(const char *name) {
    static char text[200] = "the System API of the Internet Computer is available only in a canister (lasm build --target ic): ic0.";
    strncat(text, name, sizeof(text) - strlen(text) - 1);
    lean_internal_panic(text);
}
#define IC0(result, name, parameters, ...) LEAN_EXPORT result lasm_ic0_##name parameters { unavailable(#name); }
#endif
typedef lean_obj_res object;
typedef b_lean_obj_arg borrowed;

/* The message: its argument, its sender, the answer to a call. */
IC0(object, msg_arg_data, (void), COPY_BYTES(msg_arg_data))
IC0(object, msg_caller, (void), COPY_BYTES(msg_caller))
IC0(object, msg_caller_info_data, (void), COPY_BYTES(msg_caller_info_data))
IC0(object, msg_caller_info_signer, (void), COPY_BYTES(msg_caller_info_signer))
IC0(uint32_t, msg_reject_code, (void), { return ic0_msg_reject_code(); })
IC0(object, msg_reject_msg, (void), COPY_TEXT(msg_reject_msg))
IC0(uint64_t, msg_deadline, (void), { return ic0_msg_deadline(); })
IC0(object, msg_method_name, (void), COPY_TEXT(msg_method_name))
IC0(object, accept_message, (void), UNIT(ic0_accept_message()))
IC0(object, msg_reply_data_append, (borrowed data), UNIT(ic0_msg_reply_data_append(lean_sarray_cptr(data), lean_sarray_size(data))))
IC0(object, msg_reply, (void), UNIT(ic0_msg_reply()))
IC0(object, msg_reject, (borrowed message), UNIT(ic0_msg_reject(lean_string_cstr(message), text_size(message))))

/* Cycles. A 128-bit argument is its high and its low half. */
IC0(object, msg_cycles_available, (void), NAT128(ic0_msg_cycles_available128(parts)))
IC0(object, msg_cycles_refunded, (void), NAT128(ic0_msg_cycles_refunded128(parts)))
IC0(object, msg_cycles_accept, (uint64_t high, uint64_t low), NAT128(ic0_msg_cycles_accept128(high, low, parts)))
IC0(object, cycles_burn, (uint64_t high, uint64_t low), NAT128(ic0_cycles_burn128(high, low, parts)))
IC0(object, canister_cycle_balance, (void), NAT128(ic0_canister_cycle_balance128(parts)))
IC0(object, canister_liquid_cycle_balance, (void), NAT128(ic0_canister_liquid_cycle_balance128(parts)))

/* The canister and its subnet. */
IC0(object, canister_self, (void), COPY_BYTES(canister_self))
IC0(uint32_t, canister_status, (void), { return ic0_canister_status(); })
IC0(uint64_t, canister_version, (void), { return ic0_canister_version(); })
IC0(object, subnet_self, (void), COPY_BYTES(subnet_self))
IC0(uint32_t, subnet_self_node_count, (void), { return ic0_subnet_self_node_count(); })
IC0(uint8_t, is_controller, (borrowed principal), { return ic0_is_controller(lean_sarray_cptr(principal), lean_sarray_size(principal)) != 0; })

/* Calls. The callbacks are `BaseIO Unit` or `IO Unit` actions (lasm_ic.h). */
IC0(object, call_new, (borrowed callee, borrowed method, lean_obj_arg on_reply, lean_obj_arg on_reject, lean_obj_arg on_cleanup),
    UNIT(lasm_ic_call_new(lean_sarray_cptr(callee), lean_sarray_size(callee), lean_string_cstr(method), text_size(method), on_reply, on_reject, on_cleanup)))
IC0(object, call_new_oneway, (borrowed callee, borrowed method),
    UNIT(lasm_ic_call_new_oneway(lean_sarray_cptr(callee), lean_sarray_size(callee), lean_string_cstr(method), text_size(method))))
IC0(object, call_data_append, (borrowed data), UNIT(ic0_call_data_append(lean_sarray_cptr(data), lean_sarray_size(data))))
IC0(object, call_with_best_effort_response, (uint32_t timeout_seconds), UNIT(ic0_call_with_best_effort_response(timeout_seconds)))
IC0(object, call_cycles_add, (uint64_t high, uint64_t low), UNIT(ic0_call_cycles_add128(high, low)))
IC0(uint32_t, call_perform, (void), { return lasm_ic_call_perform(); })

/* Stable memory. A read makes a new array; a write takes `size` bytes of one from `start`. */
IC0(uint64_t, stable_size, (void), { return ic0_stable64_size(); })
IC0(uint64_t, stable_grow, (uint64_t new_pages), { return ic0_stable64_grow(new_pages); })
IC0(object, stable_read, (uint64_t offset, uint64_t size), {
    if (size >> 20 >= LASM_IC_MAXIMUM_MEMORY) lasm_ic_fail("a read of stable memory larger than a canister's heap");
    lean_object *a = bytes_of(size); ic0_stable64_read(lean_sarray_cptr(a), offset, size); return a;
})
IC0(object, stable_write, (uint64_t offset, borrowed data, uint64_t start, uint64_t size), {
    uint64_t length = lean_sarray_size(data);
    if (start > length || size > length - start) lasm_ic_fail("a write to stable memory from outside the array");
    ic0_stable64_write(offset, lean_sarray_cptr(data) + start, size); return lean_box(0);
})
/* For the trees of IC/StableTree: numbers, whose lowest byte is the first one, and bytes that no array has to be made for. An array could be in
 * a part of the heap that the message has not touched, and would have to pay for. */
IC0(uint16_t, stable_get16, (uint64_t offset), {
    /* The system reads eight bytes faster than two. All bytes of a block of 64 KiB are there if one of them is. */
    uint64_t n = 0, room = 65536 - (offset & 65535);
    ic0_stable64_read(&n, offset, room < 8 ? room : 8);
    return (uint16_t)n;
})
IC0(object, stable_set16, (uint64_t offset, uint16_t n), UNIT(ic0_stable64_write(offset, &n, 2)))
IC0(uint64_t, stable_get64, (uint64_t offset), { uint64_t n; ic0_stable64_read(&n, offset, 8); return n; })
IC0(object, stable_set64, (uint64_t offset, uint64_t n), UNIT(ic0_stable64_write(offset, &n, 8)))
/* Copies bytes to another place, which may overlap the first one. */
IC0(object, stable_move, (uint64_t source, uint64_t target, uint64_t size), {
    uint8_t buffer[1024];
    for (uint64_t done = 0, n; done < size; done += n) {
        n = size - done < sizeof buffer ? size - done : sizeof buffer;
        uint64_t at = target < source ? done : size - done - n;
        ic0_stable64_read(buffer, source + at, n);
        ic0_stable64_write(target + at, buffer, n);
    }
    return lean_box(0);
})
/* Compares the key of a cell with another one: 0 if it is below that, 1 if it is the same, 2 if it is above. The two bytes at `slot` say where the
 * cell begins, from `page` on. It begins with the size of the key (2 bytes) and two other bytes. All of it is in this block of 64 KiB. */
IC0(uint8_t, stable_compare_key, (uint64_t page, uint64_t slot, borrowed key), {
    uint8_t buffer[64];
    const uint8_t *other = lean_sarray_cptr(key);
    uint64_t cell = page + lasm_ic0_stable_get16(slot);
    /* Mostly the first bytes decide. */
    uint32_t room = 65536 - (uint32_t)(cell & 65535), have = room < 24 ? room : 24;
    ic0_stable64_read(buffer, cell, have);
    size_t size = lean_sarray_size(key);
    uint32_t own = buffer[0] | buffer[1] << 8, both = own < size ? own : (uint32_t)size, done = have - 4;
    int difference = memcmp(buffer + 4, other, both < done ? both : done);
    for (; !difference && done < both; done += have) {
        have = both - done < sizeof buffer ? both - done : sizeof buffer;
        ic0_stable64_read(buffer, cell + 4 + done, have);
        difference = memcmp(buffer, other + done, have);
    }
    return difference ? (difference < 0 ? 0 : 2) : own < size ? 0 : own == size ? 1 : 2;
})

/* Certified data and the root key. */
IC0(object, root_key, (void), COPY_BYTES(root_key))
IC0(object, certified_data_set, (borrowed data), UNIT(ic0_certified_data_set(lean_sarray_cptr(data), lean_sarray_size(data))))
IC0(uint8_t, data_certificate_present, (void), { return ic0_data_certificate_present() != 0; })
IC0(object, data_certificate, (void), COPY_BYTES(data_certificate))

/* Time, counters, the kind of execution. */
IC0(uint64_t, time, (void), { return ic0_time(); })
IC0(uint64_t, global_timer_set, (uint64_t timestamp), { return ic0_global_timer_set(timestamp); })
IC0(uint64_t, performance_counter, (uint32_t type), { return ic0_performance_counter(type); })
IC0(uint8_t, in_replicated_execution, (void), { return ic0_in_replicated_execution() != 0; })

/* What a call costs. The last three: Except UInt32 Nat. */
IC0(object, cost_call, (uint64_t method_name_size, uint64_t payload_size), NAT128(ic0_cost_call(method_name_size, payload_size, parts)))
IC0(object, cost_create_canister, (void), NAT128(ic0_cost_create_canister(parts)))
IC0(object, cost_http_request, (borrowed params), NAT128(ic0_cost_http_request_v2(lean_sarray_cptr(params), lean_sarray_size(params), parts)))
IC0(object, cost_sign_with_ecdsa, (borrowed key, uint32_t curve), {
    uint64_t parts[2] = { 0, 0 }; uint32_t code = ic0_cost_sign_with_ecdsa(lean_string_cstr(key), text_size(key), curve, parts); return cost_or_code(code, parts);
})
IC0(object, cost_sign_with_schnorr, (borrowed key, uint32_t algorithm), {
    uint64_t parts[2] = { 0, 0 }; uint32_t code = ic0_cost_sign_with_schnorr(lean_string_cstr(key), text_size(key), algorithm, parts); return cost_or_code(code, parts);
})
IC0(object, cost_vetkd_derive_key, (borrowed key, uint32_t curve), {
    uint64_t parts[2] = { 0, 0 }; uint32_t code = ic0_cost_vetkd_derive_key(lean_string_cstr(key), text_size(key), curve, parts); return cost_or_code(code, parts);
})

/* Environment variables: how many, the name of one, and whether and what one is. */
IC0(uint32_t, env_var_count, (void), { return (uint32_t)ic0_env_var_count(); })
IC0(object, env_var_name, (uint32_t index), {
    size_t size = ic0_env_var_name_size(index); lean_object *a = bytes_of(size);
    ic0_env_var_name_copy(index, lean_sarray_cptr(a), 0, size);
    lean_object *s = lean_mk_string_from_bytes((const char *)lean_sarray_cptr(a), size); lean_dec(a); return s;
})
IC0(uint8_t, env_var_name_exists, (borrowed name), { return ic0_env_var_name_exists(lean_string_cstr(name), text_size(name)) != 0; })
IC0(object, env_var_value, (borrowed name), {
    size_t size = ic0_env_var_value_size(lean_string_cstr(name), text_size(name)); lean_object *a = bytes_of(size);
    ic0_env_var_value_copy(lean_string_cstr(name), text_size(name), lean_sarray_cptr(a), 0, size);
    lean_object *s = lean_mk_string_from_bytes((const char *)lean_sarray_cptr(a), size); lean_dec(a); return s;
})

IC0(object, debug_print, (borrowed text), UNIT(ic0_debug_print(lean_string_cstr(text), text_size(text))))
IC0(object, trap, (borrowed text), { ic0_trap(lean_string_cstr(text), text_size(text)); })

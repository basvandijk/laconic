/*
 * The first places in the table of every canister, for the callbacks of its calls: see
 * "Inter-canister calls" in lasm_ic.c. wasm-ld numbers functions in the order in which it
 * finds their addresses taken, so ic-link.mjs gives it this file first.
 */
#include <stdint.h>

void lasm_ic_on_reply(uint32_t), lasm_ic_on_reject(uint32_t), lasm_ic_on_cleanup(uint32_t);
__attribute__((used)) void (*const lasm_ic_slots[])(uint32_t) = { lasm_ic_on_reply, lasm_ic_on_reject, lasm_ic_on_cleanup };

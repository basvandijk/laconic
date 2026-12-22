/*
 * Lasm's Internet Computer host (lasm_ic.c): what a Lean program, or C code a
 * package links into it, may use beside the System API itself (ic0.h).
 */
#pragma once
#include <lean/lean.h>
#include "ic0.h"

/* ic0.call_new with Lean closures as callbacks. Each is a `BaseIO Unit` or `IO Unit`
 * action, and each is taken. When the call is performed, exactly one of them runs, in a
 * later message execution: on_reply or on_reject for the response, and on_cleanup when
 * that one trapped (its changes are rolled back first). An IO error traps. */
void lasm_ic_call_new(const void *callee, size_t callee_size, const void *name, size_t name_size,
    lean_obj_arg on_reply, lean_obj_arg on_reject, lean_obj_arg on_cleanup);

/* A call without callbacks: there is no function at the table indices it gives, so the
 * response is dropped when it comes, and the caller never learns of it. */
void lasm_ic_call_new_oneway(const void *callee, size_t callee_size, const void *name, size_t name_size);

/* ic0.call_perform for a call that one of the two began. When it does not return 0
 * the call was not made and none of its callbacks will run; they are released. */
uint32_t lasm_ic_call_perform(void);

/* Traps with `message` (ic0.trap), after what the program has printed. */
_Noreturn void lasm_ic_fail(const char *message);

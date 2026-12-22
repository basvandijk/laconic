/*
 * Lasm's Internet Computer host (docs/IC.md): Lean's runtime primitives on the System
 * API, with no JavaScript and no WASI. ic-link.mjs links it into the edge runtime's
 * single-threaded, cooperative Lean (runtime/edge.cpp) for `lasm build --target ic`.
 *
 * A canister is entered many times and never runs to an end. `canister_init` and
 * `canister_post_upgrade` start the Lean runtime once, by running the program's `main`,
 * whose module initializers have run by then; the heap they leave behind stays until
 * the next install or upgrade. Every other entry point runs one Lean function on it.
 * ic-link.mjs generates the module's exports from the program's `canister_*` symbols.
 *
 * What a canister cannot do fails instead of pretending: files, processes, sockets and
 * randomness are IO errors, waiting (IO.sleep, an unresolved promise) traps, and so does
 * everything that ends a native Lean program: a panic, an uncaught error, `exit`. A trap
 * undoes the message execution, so no half-finished state survives one.
 */
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
#include <string.h>
#include <stdlib.h>
#include <stdio.h>
#include <lean/lean.h>

#include "lasm_ic.h"

/* ---- Printed text. ic0.debug_print adds a line end of its own, so output is kept
 * until its line is complete. A static buffer: a trap's text must not need memory. */
static char line[4096]; static size_t line_size;
/* The last lines written to stderr: Lean prints why it stops, then exits. */
static char reason[2048]; static size_t reason_size;

static void flush_line(void) {
    if (line_size) ic0_debug_print(line, line_size);
    line_size = 0;
}
static void print(const char *text, size_t size) {
    while (size) {
        const char *end = memchr(text, '\n', size);
        size_t part = end ? (size_t)(end - text) : size;
        while (part) {
            size_t room = sizeof(line) - line_size, n = part < room ? part : room;
            memcpy(line + line_size, text, n);
            line_size += n; text += n; size -= n; part -= n;
            if (line_size == sizeof(line)) flush_line();
        }
        if (end) {
            if (line_size) flush_line(); else ic0_debug_print("", 0);
            text++; size--;
        }
    }
}
static void remember(const char *text, size_t size) {
    size_t room = sizeof(reason) - reason_size, n = size < room ? size : room;
    memcpy(reason + reason_size, text, n);
    reason_size += n;
}
void lasm_ic_write(uint32_t fd, const void *data, size_t size) {
    print(data, size);
    if (fd == 2) remember(data, size);
}

/* ---- Traps. */
static _Noreturn void trap_with(const char *text, size_t size) {
    flush_line();
    ic0_trap(text, size);
}
_Noreturn void lasm_ic_fail(const char *message) { trap_with(message, strlen(message)); }
/* Where native Lean ends the process. The trap carries what Lean said on stderr. */
_Noreturn void exit(int code) {
    while (reason_size && (reason[reason_size - 1] == '\n' || reason[reason_size - 1] == ' ')) reason_size--;
    if (reason_size) trap_with(reason, reason_size);
    char text[64];
    snprintf(text, sizeof(text), "The program called exit(%d)", code);
    lasm_ic_fail(text);
}
_Noreturn void _abort_js(void) { exit(134); }
_Noreturn void lasm_edge_fail(const char *message) { lasm_ic_fail(message); }

/* ---- Emscripten's JavaScript imports. */
double emscripten_date_now(void) { return (double)(ic0_time() / 1000000u); }
double emscripten_get_now(void) { return emscripten_date_now(); }
void emscripten_err(const char *text) { lasm_ic_write(2, text, strlen(text)); lasm_ic_write(2, "\n", 1); }
#define MAXIMUM_MEMORY ((size_t)LASM_IC_MAXIMUM_MEMORY << 20)
size_t emscripten_get_heap_max(void) { return MAXIMUM_MEMORY; }
bool emscripten_resize_heap(size_t requested) {
    size_t old = __builtin_wasm_memory_size(0) * 65536;
    if (requested <= old) return true;
    if (requested > MAXIMUM_MEMORY) return false;
    size_t pages = (requested - old + 65535) / 65536;
    return __builtin_wasm_memory_grow(0, pages) != (size_t)-1;
}
void _tzset_js(long *timezone, int *daylight, char *std_name, char *dst_name) {
    *timezone = 0; *daylight = 0;
    strcpy(std_name, "UTC"); strcpy(dst_name, "UTC");
}

/* ---- Host operations of runtime/node.hpp (lasm_node_call). The response is kept
 * until lasm_node_copy takes it. */
static uint8_t *response; static size_t response_size, response_capacity;
static void put(const void *data, size_t size) {
    if (response_size + size > response_capacity) {
        size_t capacity = response_capacity ? response_capacity : 256;
        while (capacity < response_size + size) capacity *= 2;
        uint8_t *grown = realloc(response, capacity);
        if (!grown) lasm_ic_fail("out of memory");
        response = grown; response_capacity = capacity;
    }
    if (size) memcpy(response + response_size, data, size);
    response_size += size;
}
static int64_t reply_bytes(const void *data, size_t size) { response_size = 0; put(data, size); return (int64_t)size; }
static int64_t reply_text(const char *text) { return reply_bytes(text, strlen(text)); }
static int64_t reply_numbers(size_t count, const uint64_t *values) { return reply_bytes(values, count * 8); }
static int64_t reply_number(uint64_t value) { return reply_numbers(1, &value); }
static int64_t reply_empty(void) { response_size = 0; return 0; }
/* A Lean IO error: its kind (runtime/node-io.cpp Reply::error), errno and message. */
static int64_t reply_error(uint64_t kind, uint64_t code, const char *message) {
    response_size = 0;
    put(&kind, 8); put(&code, 8); put(message, strlen(message));
    return -(int64_t)response_size - 1;
}
static int64_t unsupported(const char *what) {
    char message[200];
    snprintf(message, sizeof(message), "%s: not available to a canister", what);
    return reply_error(8, 38, message);
}

int64_t lasm_node_call(uint32_t op, uint32_t id, uint64_t arg, const uint8_t *bytes, size_t size) {
    switch (op) {
    /* The standard streams: output is printed, input is at its end. */
    case 2: case 7: return id == 0 ? reply_empty() : unsupported("Reading a file");
    case 3:
        if (id != 1 && id != 2) return unsupported("Writing a file");
        lasm_ic_write(id, bytes, size);
        return reply_empty();
    case 4: return reply_empty();
    case 9: return reply_number(0);
    /* An environment variable: the canister's own (its settings). */
    case 22: {
        if (size > 128 || memchr(bytes, 0, size) || !ic0_env_var_name_exists(bytes, size)) return reply_empty();
        size_t length = ic0_env_var_value_size(bytes, size);
        uint8_t *value = malloc(length + 1);
        if (!value) lasm_ic_fail("out of memory");
        value[0] = 1;
        ic0_env_var_value_copy(bytes, size, value + 1, 0, length);
        int64_t result = reply_bytes(value, length + 1);
        free(value);
        return result;
    }
    case 23: return reply_text("/");
    case 24: return reply_text("canister.wasm");
    /* Clocks: ic0.time, which stands still during a message execution. */
    case 25: return reply_number(ic0_time() / 1000000u);
    case 26: return reply_number(ic0_time());
    case 27: {
        uint64_t now = ic0_time(), parts[] = { now / 1000000000u, now % 1000000000u };
        return reply_numbers(2, parts);
    }
    case 28: case 143:
        return unsupported("Random bytes (every node must compute the same; ask the management canister's raw_rand)");
    case 30: exit((int)(arg & 255));
    case 31: return reply_empty();
    case 35: lasm_ic_fail("IO.sleep: a canister cannot wait during a message execution; set a timer");
    case 37: return reply_number(1);
    case 95: return reply_empty();
    default: break;
    }
    if (op <= 34) return unsupported("Files");
    if ((op >= 50 && op <= 65) || (op >= 100 && op <= 116)) return unsupported("Sockets and DNS");
    if (op >= 70 && op <= 75) return unsupported("Std.Async timers (set a canister timer)");
    if (op >= 80 && op <= 89) return unsupported("Processes");
    if (op >= 120 && op <= 142) return unsupported("Information about the operating system");
    if (op >= 160 && op <= 164) return unsupported("Signals");
    if (op >= 200 && op <= 219) return unsupported("JavaScript");
    return unsupported("This operation");
}
void lasm_node_copy(uint8_t *output, size_t length) {
    if (length != response_size) lasm_ic_fail("Lasm: mismatched size of a host response");
    if (length) memcpy(output, response, length);
    response_size = 0;
}
void lasm_node_release(uint32_t id) { (void)id; }

/* ---- Platform functions of the runtime (runtime/edge.cpp's place on the edge). Queued
 * tasks run when a task is waited for and at the end of each entry point; there is no
 * event that a message execution could wait for. */
extern bool lasm_coop_run_one(void);
void lasm_coop_block(const char *why) {
    char text[256];
    snprintf(text, sizeof(text), "%s waits for something that cannot happen during this message execution: a canister gives up "
        "control only by returning, so await a call instead of blocking", why);
    lasm_ic_fail(text);
}
void lasm_coop_sleep(uint32_t milliseconds) { if (milliseconds) (void)lasm_node_call(35, 0, milliseconds, NULL, 0); }
int64_t lasm_edge_await_call(void) { lasm_ic_fail("Lasm: a host operation did not complete"); }
int lasm_host_platform(void) { return 0; }
int lasm_fiber_current(void) { return 1; }
char *lasm_host_backtrace(void) { return strdup("(stack trace unavailable)"); }
void lasm_collect_loaded_libraries(void *context, void (*callback)(void *, void *, char *)) { callback(context, NULL, ""); }

/* ---- Lasm.JS: absent, as on WASI. */
static lean_obj_res js_unavailable(void) {
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("Lasm.JS: there is no JavaScript in a canister")));
}
LEAN_EXPORT lean_obj_res lasm_js_call(uint32_t op, uint32_t handle, uint64_t arg, b_lean_obj_arg input, b_lean_obj_arg keep) {
    (void)op; (void)handle; (void)arg; (void)input; (void)keep; return js_unavailable();
}
LEAN_EXPORT lean_obj_res lasm_js_value_of_handle(uint32_t handle) { (void)handle; return js_unavailable(); }
LEAN_EXPORT uint32_t lasm_js_value_handle(b_lean_obj_arg v) { (void)v; return 0; }
LEAN_EXPORT lean_obj_res lasm_js_start(lean_obj_arg dispatch) { lean_dec(dispatch); return js_unavailable(); }
LEAN_EXPORT lean_obj_res lasm_js_await_into(b_lean_obj_arg p, b_lean_obj_arg v, b_lean_obj_arg k) { (void)p; (void)v; (void)k; return js_unavailable(); }
LEAN_EXPORT lean_obj_res lasm_js_call_into(b_lean_obj_arg p, uint32_t op, uint32_t handle, uint64_t arg, b_lean_obj_arg input, b_lean_obj_arg keep) {
    (void)p; (void)op; (void)handle; (void)arg; (void)input; (void)keep; return js_unavailable();
}
LEAN_EXPORT lean_obj_res lasm_js_sync_start(lean_obj_arg dispatch) { lean_dec(dispatch); return js_unavailable(); }
LEAN_EXPORT uint8_t lasm_js_available(lean_obj_arg unit) { (void)unit; return 0; }
LEAN_EXPORT lean_obj_res lasm_js_park(void) { return lean_io_result_mk_ok(lean_box(1)); }

/* ---- C++ exceptions are compiled out (wasm-opt --strip-eh): a throw traps, as an
 * uncaught one ends a native Lean program. */
void __wrap___cxa_throw(void *object, void *type, void (*destructor)(void *)) {
    (void)object; (void)destructor;
    /* Itanium ABI: std::type_info is { vtable, const char *name }. */
    const char *name = type ? ((const char *const *)type)[1] : "unknown";
    char text[256];
    snprintf(text, sizeof(text), "uncaught C++ exception %s in Lean's runtime%s", name,
        strstr(name, "stack_space") ? " (stack overflow)" : strstr(name, "memory_exception") || strstr(name, "bad_alloc") ? " (out of memory)" : "");
    lasm_ic_fail(text);
}

/* ---- Entry points. */
extern void __wasm_call_ctors(void);
extern int __main_argc_argv(int argc, char **argv);

/* The end of an entry point: an IO error traps with its message, then the Lean tasks
 * it queued run, so that none is left for an unrelated message. */
static void finish(lean_object *result) {
    if (!lean_is_scalar(result) && lean_ptr_tag(result) == 1) {
        reason_size = 0;
        lean_io_result_show_error(result);
        exit(1);
    }
    lean_dec(result);
    while (lasm_coop_run_one()) {}
    fflush(NULL);
    flush_line();
    reason_size = 0;
}
void lasm_ic_run(lean_object *(*entry)(void)) { finish(entry()); }

/* Starts the runtime: C++ constructors, Lean's module initializers, then `main`. */
void lasm_ic_start(void) {
    static char name[] = "canister";
    static char *arguments[] = { name, NULL };
    __wasm_call_ctors();
    lean_set_exit_on_panic(true);
    if (__main_argc_argv(1, arguments)) exit(1);
    lean_set_exit_on_panic(true);
    finish(lean_box(0));
}

/* ---- Inter-canister calls with Lean closures as callbacks.
 *
 * The replica keeps two numbers for a callback: the function's place in the table, and an argument.
 * The response may come after an upgrade, to a module that did not make the call, or after the canister
 * has gone back to a snapshot, and then the heap knows nothing of it. So that this does no harm, the
 * three callbacks have the first places in the table of every canister (lasm_ic_slots.c, linked first),
 * and the argument is not an address but the number of the call, which is looked up. It has the type of an
 * address, and 32 bits also in a 64-bit module, so an upgrade can change from one to the other. */
typedef LASM_IC_ADDRESS address;

/* What the replica does with a callback. ic-link.mjs exports this while wasm-opt runs, which would
 * otherwise conclude that nobody calls a function of this type and drop its code. */
__attribute__((export_name("lasm_ic_callback"))) void lasm_ic_callback(void (*callback)(address), address number) { callback(number); }

typedef struct call { struct call *next; uint32_t number; lean_object *reply, *reject, *cleanup; } call;
static call *open_calls[64]; /* by the low bits of their numbers */
static call *unperformed;

static call **find_call(address number) {
    call **at = &open_calls[number % 64];
    while (*at && (*at)->number != number) at = &(*at)->next;
    return at;
}
/* A number that no open call has, and most probably none that this heap does not know of: the time tells it
 * from those given before an upgrade, or after the snapshot that the canister's state has gone back to, and
 * the count from the others of this message execution. (The mixing is splitmix64's.) */
static uint32_t new_call_number(void) {
    static uint64_t count;
    uint32_t number;
    do {
        uint64_t mixed = ic0_time() + ++count * 0x9E3779B97F4A7C15u;
        mixed = (mixed ^ mixed >> 30) * 0xBF58476D1CE4E5B9u;
        mixed = (mixed ^ mixed >> 27) * 0x94D049BB133111EBu;
        number = (uint32_t)(mixed ^ mixed >> 31);
    } while (*find_call(number));
    return number;
}
static void release(call *c) { lean_dec(c->reply); lean_dec(c->reject); lean_dec(c->cleanup); free(c); }

/* Runs one of a call's callbacks and releases the others. When it traps, the memory
 * it changed is as it was before, and on_cleanup still finds the call. */
static void run_callback(address number, int which) {
    call **at = find_call(number), *c = *at;
    if (!c) {
        if (which == 2) return;
        lasm_ic_fail("this responds to a call that the canister does not know: it has been upgraded since, or gone back to a snapshot");
    }
    *at = c->next;
    lean_object *action = which == 0 ? c->reply : which == 1 ? c->reject : c->cleanup;
    lean_inc(action);
    release(c);
    finish(lean_apply_1(action, lean_box(0)));
}
void lasm_ic_on_reply(address number) { run_callback(number, 0); }
void lasm_ic_on_reject(address number) { run_callback(number, 1); }
void lasm_ic_on_cleanup(address number) { run_callback(number, 2); }

static void discard_unperformed(void) { if (unperformed) release(unperformed); unperformed = NULL; }
void lasm_ic_call_new_oneway(const void *callee, size_t callee_size, const void *name, size_t name_size) {
    discard_unperformed();
    ic0_call_new(callee, callee_size, name, name_size, UINT32_MAX, UINT32_MAX, UINT32_MAX, UINT32_MAX);
}
void lasm_ic_call_new(const void *callee, size_t callee_size, const void *name, size_t name_size,
        lean_obj_arg reply, lean_obj_arg reject, lean_obj_arg cleanup) {
    discard_unperformed();
    call *c = malloc(sizeof(call));
    if (!c) lasm_ic_fail("out of memory");
    *c = (call){ NULL, new_call_number(), reply, reject, cleanup };
    unperformed = c;
    ic0_call_new(callee, callee_size, name, name_size, (uintptr_t)lasm_ic_on_reply, c->number, (uintptr_t)lasm_ic_on_reject, c->number);
    ic0_call_on_cleanup((uintptr_t)lasm_ic_on_cleanup, c->number);
}
uint32_t lasm_ic_call_perform(void) {
    call *c = unperformed;
    unperformed = NULL;
    uint32_t error = ic0_call_perform();
    if (!c) return error;
    if (error) release(c);
    else { call **at = &open_calls[c->number % 64]; c->next = *at; *at = c; }
    return error;
}

/* ---- The module's metadata, read once by ic-link.mjs (which then removes this
 * export): the custom sections that `lasm_ic_metadata` lists, an
 * `Array (String × ByteArray)` or an IO action returning one. */
extern lean_object *lasm_ic_metadata(void) __attribute__((weak));
__attribute__((export_name("lasm_ic_describe"))) address lasm_ic_describe(void) {
    if ((uintptr_t)lasm_ic_on_reply != 1 || (uintptr_t)lasm_ic_on_reject != 2 || (uintptr_t)lasm_ic_on_cleanup != 3)
        lasm_ic_fail("the callbacks are not in the first places of the table (lasm_ic_slots.c)");
    lasm_ic_start();
    response_size = 0;
    uint32_t count = 0;
    put(&count, 4);
    if (lasm_ic_metadata) {
        lean_object *sections = lasm_ic_metadata();
        if (!lean_is_scalar(sections) && lean_is_ctor(sections)) {
            if (lean_ptr_tag(sections) == 1) finish(sections);
            sections = lean_ctor_get(sections, 0);
        }
        count = (uint32_t)lean_array_size(sections);
        memcpy(response, &count, 4);
        for (uint32_t i = 0; i < count; i++) {
            lean_object *section = lean_array_uget_borrowed(sections, i);
            lean_object *name = lean_ctor_get(section, 0), *content = lean_ctor_get(section, 1);
            uint32_t length = (uint32_t)lean_string_size(name) - 1;
            put(&length, 4); put(lean_string_cstr(name), length);
            length = (uint32_t)lean_sarray_size(content);
            put(&length, 4); put(lean_sarray_cptr(content), length);
        }
    }
    static address described[2];
    described[0] = (address)(uintptr_t)response; described[1] = (address)response_size;
    return (address)(uintptr_t)described;
}

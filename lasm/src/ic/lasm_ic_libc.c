/*
 * The calls of Emscripten's libc that WASI would answer (lasm_ic.c). libc is compiled
 * for wasm64, so they take its 64-bit pointers. This file includes no libc header,
 * whose declarations of the same functions make them imports.
 */
#include <stdint.h>
#include <stddef.h>
#include "ic0.h"

extern void lasm_ic_write(uint32_t fd, const void *data, size_t size);
enum { SUCCESS = 0, BAD_FILE = 8, NOT_SEEKABLE = 70 };
typedef struct { const uint8_t *buf; size_t len; } iovec;

uint16_t __wasi_fd_write(uint32_t fd, const iovec *iovs, size_t count, size_t *written) {
    *written = 0;
    if (fd != 1 && fd != 2) return BAD_FILE;
    for (size_t i = 0; i < count; i++) {
        lasm_ic_write(fd, iovs[i].buf, iovs[i].len);
        *written += iovs[i].len;
    }
    return SUCCESS;
}
uint16_t __wasi_fd_read(uint32_t fd, const iovec *iovs, size_t count, size_t *read) {
    (void)iovs; (void)count; *read = 0;
    return fd == 0 ? SUCCESS : BAD_FILE;
}
uint16_t __wasi_fd_close(uint32_t fd) { return fd < 3 ? SUCCESS : BAD_FILE; }
uint16_t __wasi_fd_seek(uint32_t fd, int64_t offset, uint32_t whence, uint64_t *result) {
    (void)offset; (void)whence; *result = 0;
    return fd < 3 ? NOT_SEEKABLE : BAD_FILE;
}
uint16_t __wasi_clock_time_get(uint32_t id, uint64_t precision, uint64_t *time) {
    (void)id; (void)precision; *time = ic0_time();
    return SUCCESS;
}
/* The allocator's and libc's own use (hash seeds, cookies), not Lean's IO.getRandomBytes:
 * the same bytes on every node, which is all that such a use needs here. */
uint16_t __wasi_random_get(uint8_t *buf, size_t length) {
    static uint64_t state = 0x9e3779b97f4a7c15u;
    for (size_t i = 0; i < length; i++) {
        state ^= state << 13; state ^= state >> 7; state ^= state << 17;
        buf[i] = (uint8_t)state;
    }
    return SUCCESS;
}
/* No process environment: Lean's IO.getEnv reads the canister's variables (lasm_ic.c). */
uint16_t __wasi_environ_sizes_get(size_t *count, size_t *size) { *count = 0; *size = 0; return SUCCESS; }
uint16_t __wasi_environ_get(char **environ, char *buf) { (void)environ; (void)buf; return SUCCESS; }

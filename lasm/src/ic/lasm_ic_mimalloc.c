/* mimalloc for canisters: the single-file build of ../mimalloc/lasm_mimalloc.c, from the same unchanged
 * sources, with other settings for large blocks.
 *
 * The heap of a canister is limited and never shrinks, so a block should take about its own size, and what
 * is freed should be of use for blocks of any size. mimalloc divides the heap into slices, here of 8 KiB. A
 * block of more than 8 KiB got slices of its own, after it had been rounded to the pages of the system, and
 * WebAssembly's have 64 KiB: an array of 9,000 bytes took 75 KiB, and one of 1,000,000 bytes 2.4 MiB. */
#ifndef _DEFAULT_SOURCE
#define _DEFAULT_SOURCE
#endif
#include "mimalloc.h"
#include "mimalloc/types.h"

/* Blocks of 8 to 20 KiB lie together, three to six of them in 64 KiB. */
#undef MI_MEDIUM_MAX_OBJ_SIZE
#define MI_MEDIUM_MAX_OBJ_SIZE (20*MI_KiB)

#include "mimalloc/internal.h"
#include "mimalloc/prim.h"

#include "alloc.c"          // includes alloc-override.c and free.c
#include "alloc-aligned.c"
#include "alloc-posix.c"

/* The slices are in arenas of 2 MiB and more, where a block cannot cross a multiple of 1 MiB: with blocks of
 * 600 KB nearly half of an arena would be empty. So a block of more than 128 KiB still gets slices if there
 * are enough free ones, but no new arena is made for it. Then it comes from the system, alone. (In
 * mi_arena_reserve, where `req_size` is the size of the block, no arena is made if this option is 0, which
 * the other one is.) */
#define mi_option_arena_reserve (req_size <= 128*MI_KiB ? mi_option_arena_reserve : mi_option_reserve_os_memory)
#include "arena.c"
#undef mi_option_arena_reserve

#include "arena-meta.c"
#include "bitmap.c"
#include "heap.c"
#include "init.c"
#include "libc.c"
#include "options.c"

/* What comes from the system is rounded and aligned to the system's pages. Here these are slices, too, which
 * also makes mimalloc's own tables smaller. Only the arenas begin at a multiple of 64 KiB: a message pays for
 * each 64 KiB that it touches, and what lies together in 64 KiB would otherwise be in two of them. */
static void lasm_ic_mem_init(mi_os_mem_config_t* config) {
  _mi_prim_mem_init(config);
  config->page_size = MI_ARENA_SLICE_SIZE;
}
static int lasm_ic_system_alloc(void* hint, size_t size, size_t alignment, bool commit, bool allow_large, bool* is_large, bool* is_zero, void** address) {
  if (size >= 2*MI_MiB && alignment < 64*MI_KiB) alignment = 64*MI_KiB;
  return _mi_prim_alloc(hint, size, alignment, commit, allow_large, is_large, is_zero, address);
}
#define _mi_prim_mem_init lasm_ic_mem_init
#define _mi_prim_alloc lasm_ic_system_alloc
#include "os.c"
#undef _mi_prim_mem_init
#undef _mi_prim_alloc

/* A block with slices of its own has a header in the first of them. mimalloc rounds the block without it (in
 * mi_huge_page_alloc), so that one slice more was needed for the header alone. */
#define _mi_os_good_alloc_size(size) (_mi_align_up((size) + mi_page_info_size(), MI_ARENA_SLICE_SIZE) - mi_page_info_size())
#include "page.c"           // includes page-queue.c
#undef _mi_os_good_alloc_size

#include "page-map.c"
#include "random.c"
#include "stats.c"
#include "theap.c"
#include "threadlocal.c"

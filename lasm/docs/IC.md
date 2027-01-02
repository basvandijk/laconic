# The Internet Computer

`lasm build Main.lean --target ic` turns a Lean program into a canister: a
WebAssembly module for the Internet Computer that imports nothing but its System
API (`ic0`). This page is about the target, which knows as little as possible of
canisters: how a Lean function becomes an entry point, how Lean code calls the
System API, and what the runtime does. A library such as Laconic is built on it,
and has the Candid codec, `await`, state that outlasts upgrades, timers and so
on.

| | `--target ic` |
| --- | --- |
| Output | `ic/main.wasm`; `ic/main.wasm.gz`, the same compressed; `ic/main.did`, if the program declares its Candid interface; `build-info.json`, with the SHA-256 hashes of both modules; `THIRD_PARTY_NOTICES.txt`, also embedded in the Wasm as its `lasm.notices` section |
| Runs on | the Internet Computer, PocketIC |
| `main` | Runs when the canister is installed and when it is upgraded, before anything else |
| Imports | functions of `ic0` |

`--output DIR` puts the files into `DIR` instead. `--wasm64` makes a module with
64-bit addresses, for a heap of more than 4 GiB (see
[Memory](#what-the-runtime-does)).

## Quick start

```lean
@[extern "lasm_ic0_msg_reply_data_append"] opaque replyAppend (data : @& ByteArray) : BaseIO Unit
@[extern "lasm_ic0_msg_reply"] opaque reply : BaseIO Unit

/-- `greet : () -> (text) query`. The reply is a Candid message: "DIDL", no compound types, one value,
of type `text`, with 5 bytes. -/
@[export canister_query__greet] def greet : BaseIO Unit := do
  replyAppend ("DIDL".toUTF8 ++ ⟨#[0, 1, 0x71, 5]⟩ ++ "Hello".toUTF8)
  reply

def main : IO Unit := pure ()
```

```sh
lasm build Main.lean --target ic      # ic/main.wasm
icp canister install my-canister --wasm ic/main.wasm.gz
icp canister call my-canister greet '()'
```

## Entry points

A definition of the type `IO Unit` or `BaseIO Unit` becomes an entry point by
its C name. The names of the System API (`canister_query greet`) are not C
identifiers, so methods have names of their own:

| `@[export …]` | The module exports |
| --- | --- |
| `canister_query__greet` | `canister_query greet` |
| `canister_update__greet` | `canister_update greet` |
| `canister_composite_query__greet` | `canister_composite_query greet` |
| `canister_query_hex__67c3bc6e` | `canister_query gün`: the name's UTF-8 bytes in hexadecimal, for names that are not C identifiers |
| `canister_init`, `canister_pre_upgrade`, `canister_post_upgrade`, `canister_inspect_message`, `canister_heartbeat`, `canister_global_timer`, `canister_on_low_wasm_memory` | the same |

Another symbol that begins with `canister_` is an error, and so are two methods
with one name.

`canister_init` and `canister_post_upgrade` start Lean: they run the program's
initializers, then `main`, and then the entry point of that name if there is
one. Every other entry point runs one Lean function on the heap that the ones
before it left behind. An upgrade discards the heap. What is to outlast it has
to be in stable memory by the end of `canister_pre_upgrade`.

## The System API for Lean code

For each function of the System API there is a C function `lasm_ic0_<name>` on
Lean's own types, to be declared as in the example above: byte strings are
`ByteArray`, text is `String`, cycles are `Nat`. (A 128-bit argument is passed
as its high and its low half, two `UInt64`.) The sizes and offsets of the
`_size` and `_copy` functions are not to be seen. Laconic's `IC/System.lean` has
the declarations of all 54. Six more, such as `lasm_ic0_stable_compare_key`, are
for search trees in stable memory. Laconic's `IC/StableMap/Memory.lean` declares
them.

A call takes three actions of the type `BaseIO Unit` or `IO Unit`:

```lean
@[extern "lasm_ic0_call_new"] opaque callNew (callee : @& ByteArray) (method : @& String)
  (onReply onReject onCleanup : BaseIO Unit) : BaseIO Unit
@[extern "lasm_ic0_call_data_append"] opaque callDataAppend (data : @& ByteArray) : BaseIO Unit
/-- `0` if the call was made. -/
@[extern "lasm_ic0_call_perform"] opaque callPerform : BaseIO UInt32
```

If `callPerform` gives 0, one of them runs, in a later message execution:
`onReply` or `onReject` for the response, and then `onCleanup` if that one
trapped. Otherwise none runs. With `lasm_ic0_call_new_oneway` there are no
actions, and nobody learns of the response.

In a build for another target these functions end the program with a message, so
the parts of a canister that do not use them can be tested on Node.

## What the runtime does

- **Errors.** An `IO` error that nobody catches traps, with its message. So do a
  panic (`panic!`, an index out of bounds with `[i]!`), `IO.Process.exit`,
  running out of memory or stack, and an exception in Lean's C++ code. A trap
  undoes the message execution, so there is no half-finished state after one.
- **Output.** What is printed to `stdout` and `stderr` goes to
  `ic0.debug_print`, line by line: to the canister's log.
- **Tasks.** There is one thread. A task runs when something waits for it, and
  all that are left run at the end of the entry point. Waiting for what cannot
  happen during the message execution, such as a promise that nobody can
  resolve, traps. So does `IO.sleep`.
- **Time.** All clocks show `ic0.time`, which stands still during a message
  execution.
- **Environment.** `IO.getEnv` reads the canister's environment variables.
- **Not available.** Files, processes, sockets, signals and random bytes are
  `IO` errors. Every node of a subnet has to compute the same, so randomness has
  to come from the management canister (`raw_rand`).
- **Memory.** The module has 32-bit addresses and a heap of up to 4 GiB, or
  with `--wasm64` 64-bit addresses and up to 18 GiB. Those are the network's
  limits. The canister's setting `wasm_memory_limit` stops updates earlier: at
  3 GiB, unless it is raised. The network charges twice as much for the
  instructions of a 64-bit module, except when it is installed or upgraded. An
  upgrade can change a canister from one to the other. The stack for what C code
  takes the address of has 1 MiB. How deep a recursion can be is decided by the
  replica's own limit. The memory manager, mimalloc, has settings of its own
  (`src/ic/lasm_ic_mimalloc.c`), since the heap never shrinks: a block of more
  than 8 KiB takes 1 to 1.4 times its size, and not a multiple of 64 KiB.

## Responses after an upgrade

The replica keeps of a call's callbacks their places in the module's table and a
number, and the response may come when the canister has been upgraded or has
gone back to a snapshot. The callbacks therefore have the same three places in
every canister that Lasm links, and the number is not an address but one that
the heap of the canister maps to the actions, and that it most probably never
gives again. A response to a call that the heap does not know traps and changes
nothing. A canister should still be stopped before an upgrade: the code that
waited for the response is gone.

## Metadata

A program that exports `lasm_ic_metadata`, an `Array (String × ByteArray)` or an
action that gives one, declares custom sections of its module:

```lean
@[export lasm_ic_metadata] def metadata : BaseIO (Array (String × ByteArray)) :=
  return #[("icp:public candid:service", "service : { greet: () -> (text) query }\n".toUTF8)]
```

Lasm runs the program once when it links it, on a stand-in for the System API,
to read them. This also shows that its initializers do not trap. The section
`candid:service` is also written to `main.did`. The interface specification's
limits (16 sections, 1 MiB) are checked.

## How it is linked

The target relinks the objects of the Node build, like the [WASI
targets](https://github.com/Millillion/lasm/blob/main/docs/WASI.md), with the
single-threaded runtime of the edge targets and a host in C (`src/ic/lasm_ic.c`)
in the place of the JavaScript one:

1. `wasm-ld` links the program's objects, the host, the generated entry points
   and the libraries into a wasm64 module. The libraries are the ones that every
   other target uses: there is no build of Lean's runtime for this target alone.
2. `wasm-opt` removes atomics and exceptions, which the replica refuses, and
   lowers the memory and the table to 32 bits, unless `--wasm64` is given.
3. The metadata is read (see above).
4. `wasm-opt -O3` optimizes the module, and the link checks that it imports only
   functions of `ic0`. A large function that has only one caller is not inlined,
   as it would be by default: the replica refuses functions that are too complex.

Lasm keeps the Node build of every version of a program in `.lake/lasm`. Here it
is only a step on the way, so all but the last four are removed.

The same program gives the same bytes, wherever the project is, so its hash can
be compared with the module hash of a canister.

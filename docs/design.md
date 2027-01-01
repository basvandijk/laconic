# Design

How Laconic works inside, and why it is made this way. [The guide](guide.md) says how to use it.

- [Goals](#goals)
- [The parts](#the-parts)
- [From Lean to a canister's module](#from-lean-to-a-canisters-module)
- [Methods](#methods)
- [Types that say what code may do](#types-that-say-what-code-may-do)
- [Waiting for other canisters](#waiting-for-other-canisters)
- [Candid](#candid)
- [State and upgrades](#state-and-upgrades)
- [State in stable memory](#state-in-stable-memory)
- [Timers](#timers)
- [Certified data](#certified-data)
- [Web pages](#web-pages)
- [What has to be trusted](#what-has-to-be-trusted)
- [Tests](#tests)
- [Costs](#costs)
- [What is missing](#what-is-missing)
- [What others could take over](#what-others-could-take-over)

## Goals

1. A canister is an ordinary Lean program. The editor shows its mistakes, and what matters about it can be
   proved.
2. What the system forbids, and what would lose data or money, does not compile, as far as types can say it.
   Where they cannot, it fails with a message and changes nothing.
3. Everything that the Internet Computer offers to canisters can be used.
4. Users install elan, Node.js and git, and nothing else. Nix is a convenience for the development of the
   library.
5. The two large parts beneath it, the compiler to WebAssembly and the specification of Candid, are those of
   projects that others keep up.

## The parts

| | |
| --- | --- |
| [IC.System](../IC/System.lean) | the System API as it is: 54 functions on Lean's types, which check nothing, except for `stableGrow` |
| [IC.Execution](../IC/Execution.lean), [IC.Api](../IC/Api.lean) | the types of canister code, and the System API with these types |
| [IC.Call](../IC/Call.lean) | calls of other canisters, `await`, futures, locks |
| [IC.State](../IC/State.lean), [IC.Stable](../IC/Stable.lean) | variables that outlast upgrades, and stable memory |
| [IC.StableMap](../IC/StableMap.lean), [IC.StableSet](../IC/StableSet.lean), [IC.StableArray](../IC/StableArray.lean) | maps, sets and arrays in stable memory |
| [IC.StableTree](../IC/StableTree), [IC.StableKey](../IC/StableKey) | the search trees that these are, and the bytes of their keys |
| [IC.Timer](../IC/Timer.lean) | timers |
| [IC.CertifiedMap](../IC/CertifiedMap.lean), [IC.HashTree](../IC/HashTree.lean), [IC.Sha256](../IC/Sha256.lean), [IC.Certified](../IC/Certified.lean) | certified data: maps with a hash tree, and answers with a proof |
| [IC.Agent.Certificate](../IC/Agent/Certificate.lean), [IC.Cbor](../IC/Cbor.lean), [IC.Bls12381](../IC/Bls12381.lean) | the client's part: certificates, and the signatures of subnets in them. `import IC` does not contain it |
| [IC.Secp256k1](../IC/Secp256k1.lean), [IC.Secp256r1](../IC/Secp256r1.lean), [IC.Ed25519](../IC/Ed25519.lean) | check the signatures that canisters make with threshold keys. `import IC` does not contain them either |
| [IC.Curve](../IC/Curve) | the arithmetic for all of these signatures |
| [IC.View](../IC/View.lean) | the type of code that reads variables and nothing else |
| [IC.Http](../IC/Http) | web pages: HTML and addresses in which each text stays a text, requests, which function answers them, and which pages have a proof |
| [IC.Candid](../IC/Candid) | `CandidType`, messages, the text of `.did` files |
| [IC.Import](../IC/Import.lean) | Lean code for a `.did` file |
| [IC.Management](../IC/Management.lean) | the management canister |
| [IC.Meta](../IC/Meta) | the commands and attributes, which only the compiler runs |
| [IC.PocketIC](../IC/PocketIC.lean) | a client for PocketIC: a program starts it, and calls canisters there. It installs PocketIC if there is none. `import IC` does not contain this client |
| [IC.Test](../IC/Test.lean) | tests of canisters, and the program that `lake test` runs. `import IC` does not contain them either |
| [lasm](../lasm) | the compiler's target for the Internet Computer, and the script that installs the compiler |

What only the compiler runs is in modules of its own for a reason. A canister contains the modules of which it
uses something when it runs, and those of the commands import all of Lean's compiler.

## From Lean to a canister's module

Lean's compiler makes C, which needs Lean's runtime: reference counting, big numbers, strings, arrays.
[Lasm](https://github.com/Millillion/lasm) compiles both to WebAssembly, for Node, browsers and several other
hosts. A canister differs from its programs in four ways:

- It may import nothing but `ic0`. There is no JavaScript around it, and no WASI.
- It is entered many times, through many functions, on a heap that stays. A program runs once, from `main` to
  its end.
- The replica refuses atomic instructions and exceptions.
- The system calls back into it with the responses to its calls, perhaps after an upgrade.

`lasm/src/ic` adds a target for this, 1,350 lines of C and JavaScript. [Its documentation](../lasm/docs/IC.md)
describes it. It knows almost nothing of this library: a function with the C name `canister_query__greet` becomes the
query `greet`. Only six small functions are for the trees of [`stable state`](#state-in-stable-memory). They read,
write, move and compare bytes there without an array in the heap.

**An overlay on a release.** `lake exe ic build` installs a pinned release of Lasm from npm into a cache of
its own, and [apply.mjs](../lasm/apply.mjs) adds the target. That copies the new files and makes a few edits
in Lasm's own. Each edit has to find its text exactly once, so another version of Lasm is refused and not half
changed. The lock file has the hashes of all packages, and an installation of Lasm that the user may have is
not touched. Applied to a checkout of Lasm's repository, the same script makes a fork that has the target.

Most edits put the target into lists. Three change what Lasm does for all its targets:

- *Initializers.* Lasm keeps the initializers of modules that a program needs, and replaces the others by
  functions that only call those of their imports. A canister's main file imports the commands, and these
  import all of Lean. That made thousands of functions, a third of a small canister. Now the initializers that
  are kept are called directly, in the same order, and the others do nothing.
- *Compiling.* The C files of a program are compiled at the same time and not one after the other, and
  programs share the results, since the canisters of a project use the same library.
- *Copies.* Lasm reads each C file several times, and keeps what it makes of it under the hash of the first.
  If the Lake of an editor compiled a change in between, the wrong result stayed, also after the change was
  undone. Now Lasm works with copies. Only C code that a package has of its own is compiled where it is.

Some others are for `lake build Main.lean:canister`, where Lake runs Lasm. Lake has made the C files by then, and
hands over copies of them. Otherwise Lasm asks a Lake of its own for the files, and that one sees other code if
something has been saved in the meantime. Such builds have a folder and locks of their own. `lake exe ic build`
holds its locks while its Lake runs, and that Lake may have to compile another canister with `:canister`, which
would otherwise wait forever.

**Functions of a limited size.** The replica refuses a module if one of its functions is too complex: a call or
a branch counts 50, most other instructions 1 to 3, and a function may have a million. By default `wasm-opt`
makes such functions of many small ones, since it puts a function that has only one caller into it, whatever
its size. What reads a structure calls what reads its fields, and if a type is used for one field only, that has
no other caller. So the network refused a structure with 16 fields of different types, and also one with three
fields, if each was a structure with three fields, and so on for four levels. Now a function stays one if it has
more than 3,000 of `wasm-opt`'s expressions, and nothing is put into one that has grown to 100 kB. In tests this
costs at most 0.2% more instructions, and the module of `Ledger.lean` has 390 bytes more. With large types the
link takes seconds where it took minutes. But `wasm-opt` may still put any number of small functions into the
same one before it looks at its size again. With a variant of 128 alternatives, each with two fields, that came
to a complexity of 2.3 million. So what reads the value of an alternative is called by its address, and such a
function stays where it is.

**Arrays that take their own size.** The heap of a canister is limited and never shrinks. In Lasm's build the
memory manager, mimalloc, rounds a block of more than 8 KiB to WebAssembly's pages of 64 KiB, and leaves gaps
between large ones. So an array of 9,000 bytes took 75 KiB, and one of 1,000,000 bytes 2.4 MiB. The target
[builds it with other settings](../lasm/src/ic/lasm_ic_mimalloc.c), from the same sources. Now arrays from 9 KB to
2 MB take 1.01 to 1.37 times their size, and what is freed can be used for others of any size. Small messages
touch fewer blocks of memory (see [Costs](#costs)), so updates cost 1 to 7% less, and queries need 13 to 23%
fewer instructions.

**32 or 64 bits.** Lasm compiles to 64-bit WebAssembly, and the target lowers that to 32 bits unless it is told
not to (`--wasm64`). The network runs both. It gives a 64-bit canister a heap of 18 GiB instead of 4, but charges
twice as much for its instructions (see [Costs](#costs)), so 32 bits are the default. An upgrade can change
from one to the other, since nothing that outlasts it depends on the size of an address: not the saved state,
and not what the system knows of open calls.

The 18 GiB are new. Until [December 2026](https://github.com/dfinity/ic/commit/4f8e8c0243b9eff0dc60eef8c8440ea9c099a0f3)
there were 6, as there still are in PocketIC 16.1.0 and in the network's documentation. The module declares no
maximum of its own.

**Other ways** would have been more work, for us or for users. A code generator of our own, from Lean's
intermediate language to WebAssembly, would still need a runtime, which is the larger part. Lean code as a
library in a canister written in Rust would need two compilers, and two memory managers in one module.

## Methods

`@[update] def add (n : Nat) : Update Nat` is a Lean function with a note on it. The attribute checks at once
that the function can be a method, so mistakes are shown where they are made. `export_canister` then defines
the entry points. For each method that is a `BaseIO Unit` that reads the arguments, runs the method, encodes
the result and replies. It also makes the `.did` file, with the comments of the Lean code, and puts it into
the module.

The head of a reply, which describes its types, is the same for every reply of a method. It is computed when
the canister is compiled.

`canister_init` and `canister_post_upgrade` start Lean's runtime and run the initializers of the modules. A
`state` variable is an `IO.Ref` that such an initializer makes. So it exists before any code of the canister
runs, and stays in the heap between messages.

## Types that say what code may do

In most languages a canister's code can call any function of the system anywhere, and finds out by a trap what
is forbidden where it runs. A monad in Lean can have a parameter that says where that is:

- `AtomicM c α` is code for the context `c` that runs within one message execution. It is Lean's `EIO`.
- `AsyncM c α` is code that may wait for other canisters.

`Query`, `Update`, `Read` and the others are these two with different contexts. Which code can be used in
which is a small relation, `Includes`, from which Lean finds the conversion. At run time there are no
contexts, and a conversion does nothing.

`View α` is for [web pages](#web-pages), and for what they show: it reads variables, and nothing else. Behind it is `Read α`,
but Lean does not say so to anybody (`@[irreducible]`), and nothing converts `Read` code to it. The functions of the library
that read a variable have this type. So whoever sees `View` in a type knows that the result stays the same until a variable
changes, and a variable can note who has read it. `View.ofConstant` takes any `Read` code, for what never changes while the
canister runs.

The distinction between code that waits and code that does not is worth as much as that between queries and
updates. Whether others can change the state while a function runs is the question behind most mistakes with
asynchronous code. Here the function's type answers it: `Write α` is atomic, whatever it calls.

Two things get around this, for libraries that know better: `AtomicM.cast` and `AsyncM.cast`, which convert
between any contexts, and the functions of `IC.System`, which can be used in all of them.

## Waiting for other canisters

`AsyncM c α` is a function that runs until it has a result, an error, or something to wait for. In the last
case it gives back a function that takes what to do next. So the code after an `await` is a closure in the
heap. The system gets a number for it. When the response comes, the closure is looked up by that number and
runs, in a new message execution.

This is what the library makes of the system's [properties of message
execution](https://docs.internetcomputer.org/references/message-execution-properties/).
[Calls.lean](../tests/Tests/PocketIC/Calls.lean) has the same numbers.

| Property | In this library |
| --- | --- |
| 1. Message executions run one at a time, and each is atomic. | So are all `Read` and `Write` code, and the code between two `await`s. |
| 2. The code after an `await` is another message execution. | Only `Async`, `Update` and `CompositeQuery` can `await`. (A future that has its result already is no reason to wait: the code goes on in the same message execution.) |
| 3. Calls of one canister by another arrive in the order in which they were made. Responses come in any order. | `awaitAll` and `start` make calls in the order in which they are written. The results of `awaitAll` have that order too. |
| 4. Message executions of different calls interleave. | `Locks` keep a second call out until the first one is done. |
| 5. A trap undoes the message execution, and nothing before it. | `fail` is a trap if nobody catches it, and `reject` is not. The last part of `try … finally` also runs if the code traps after an `await`: in a message execution that the system starts for that. |
| 6. A call is delivered once at most. | Nothing is sent again by itself. `CallError.isClean` says whether it is certain that the callee has done nothing. |
| 7. Every call gets exactly one response. | So the code after an `await` runs once at most, and the last part of `try … finally` once, unless the canister is upgraded in between. |
| 8. Without a deadline, the callee's response arrives. | That is what `await` does if nothing else is said. |
| 9. With a deadline, the system may answer `SYS_UNKNOWN` instead. | `boundedWait`, and `CallError.isUnknown` |
| 10. Without a deadline, cycles are accepted or come back. | `cyclesRefunded` says how many came back. |
| 11. With a deadline, cycles may be lost. | The functions of `IC.Management` that send cycles wait without a deadline. |

A future belongs to the call of a method that started it, and `await` refuses any other. The system runs what
follows a response as a part of the call that asked for it. If the code of another call ran there, its
`caller` and its reply would be the wrong ones.

A response can come to a canister that has been upgraded since, or has gone back to a snapshot. Its heap does
not know the call. That is why the system gets a number and not an address: such a response does nothing. The
code that waited is lost all the same, so a canister should be stopped before either.

**Loops and the stack.** The stack has 5 MiB, and Lean makes a loop only of a function that calls itself last.
In code that may wait, the next round of a loop is in the closure that would be kept if this round waited. So
the loop and the closure call each other, and if a hundred thousand rounds do not wait, all of them are on the
stack. There are two remedies:

- The usual loops of a `do` block (`while`, and `for` over ranges, arrays and lists) are functions of this
  library that call themselves last.
- Generic functions, such as `mapM` or the loop over a `TreeMap`, know the code only as a `Monad`. The `bind`
  that they get gives back the stack once in 250 times: it leaves the rest in a variable, and returns to where
  this part of the method was started. There the rest goes on, in the same message execution.

[Loops.lean](../tests/Tests/PocketIC/Loops.lean) runs a million rounds of 24 kinds of loops.

Code that never waits can have the same problem. If a function has instances as arguments, as those have that
write and read a `CandidType`, Lean makes a copy of it for each type with which it sees it used, and in these
copies `Array.foldl` is a loop. The function itself runs where an instance is only known at run time. That is
rare: it happens in functions with `@[nospecialize]`, and if the compiler does not see into an instance, for
which one case distinction in it is enough. There everything that the standard library has made for any monad
calls itself through closures, and `Array.foldl` belongs to that: 10,000 elements need more than the whole
stack. So such functions have loops of their own, like `pushEach` in [Encode.lean](../IC/Candid/Encode.lean),
or the loop is in a function without such arguments.
[Unspecialized.lean](../tests/Tests/PocketIC/Unspecialized.lean) has 100,000 elements in each container. One limit
is left: if a `HashMap` or `HashSet` is read there, no more than 12,288 of its keys can be in the same bucket,
since Lean's `insert` takes stack for each of them.

What remains is the recursion that a program contains itself (see [What is missing](#what-is-missing)).

## Candid

DFINITY's [implementation in Lean](https://github.com/dfinity/candid/tree/master/lean) is an executable
specification. Its parser reads the `.did` files of `import_candid` and `implements` when a canister is
compiled, and its types and errors are used throughout.

For messages there is a second implementation, in `IC.Candid`. (In the library's code `Candid` is this one, and
the specification is `_root_.Candid`. In imports, comments and tests `Candid` is the specification.) The
specification reads lists of bytes into values of one universal type, which is right for a definition. A
canister has a limited number of instructions for a message, and wants Lean values. So `IC.Candid` reads a byte
array into the Lean type, in one pass. It does not trust the sender: a message of a few bytes that claims to
have a billion values is refused, and so are types that contain themselves and have no value.

The [tests](../tests/Tests/Candid.lean) hold the two against each other. They make random messages for Lean
types of every shape, as senders with other versions of the interface would send them, and damage some of
them. Both have to give the same values, or the same error at the same byte. Subtyping, numbers, principals
and `.did` files are compared likewise, and maps, sets and lists with the array that is read from the same
message.

An array is made with room for as many elements as the sender announces. But all arrays that are being read
together get room for about as many as the message has bytes, and no more.

How many values a message may have is limited, because `null` and records of such values take no bytes. The
specification [leaves the limit to the decoder](https://github.com/dfinity/candid/blob/master/lean/Spec/Binary.md#9-resource-limits).
Here it is 10,000, and 16 for each byte. By itself this would still let a message of 1.9 MB fill 3.1 GiB of the
heap, with 30 million records without bytes for a structure with 10 optional fields. So after the first 10,000
values, those that take room in the heap but no bytes count for 14 more: a `null` in an array, and a record
without bytes. There can be only about as many of them as the message has bytes, and 1.9 MB of such arrays take
at most 135 MiB, about as much as if they had bytes in them.

A structure has room for all its fields, also for the optional ones that the sender leaves out. With only these
limits, 1.9 MB of records with one byte each would take 566 MiB as structures with 30 such fields, and 887 MiB
as tuples of 20. So after the first 10,000 values a record counts for 3 for each field of its structure. It does
not matter which of them the sender sent, since a `null` takes no bytes either. A tuple counts as the pairs that
Lean makes of it, which have two fields each. The `some` around a value that was sent without an option counts
for 3 too. Otherwise one byte could pay for many of them, with records in one another.

An honest message is refused for this only if it has more than 10,000 values, among them many records with few
bytes and many fields. One byte is enough for about three fields, and at best for five, since the values that
the sender sent count as well. The fields of the records in a record count too.

In tests, 1.9 MB of records then took at most 245 MiB, not much more than other values: texts and `null`s
together took 197. Only hash sets and maps took more, up to 470 MiB if their keys can be `null`, since the table
of one element needs more than 200 bytes. Types do not count as values. In a message that is accepted and has no
references, 1.9 MB of them took at most 91 MiB.

The type of a reference (`func` or `service`) is not in its value, but in the message's table of types. It has to
be a subtype of the one that the receiver expects, and finding that out takes longer the larger the two are. A
message can have many references, whose types are large or have large parts in common. So what the decoder finds
out about two types, and about their parts, it remembers until it has read the message. Then references cost in
proportion to the size of the message: 50 KB with 10,000 of them, to functions with 10,000 arguments, take 71
million instructions. If the types were compared for each value, it would be more than the 40 billion that an
update has. What is remembered takes room, the more so the more types the receiver expects: 1.9 MB of types took
80 MiB of the heap with one of them, and up to 240 with five.

After an upgrade the state is read without a limit, since whatever was saved must be readable.

A `TreeMap` arrives in the order of its keys. So nothing has to be searched: its entries become parts of the tree
as they are read, with a proof that the tree is in order and balanced ([Tree.lean](../IC/Candid/Tree.lean)). If a
key does not come after all others, that entry and the rest are inserted one by one. The result is the same as if
all had been inserted, which is [proved](../tests/Tests/Tree.lean).

If a field cannot be read, the fields before it have to be released. Lean writes that out for each field, so the
code of a function that reads them all grows with the square of their number, and with 46 optional numbers it was
too complex for the replica. So a structure with more than 16 fields is read in groups of 16, each by a function
of its own. A group gets the function that makes the value of its fields and all after them, and applies it to its
own. What it passes on is one object, however many fields there were before. This costs 3 to 8% more instructions,
which is why smaller structures have no groups.

Lean's compiler sees into an instance. So what writes and reads a type would become a part of the code for each
type around it, and there it would multiply: if each type had three values of the one before in it, there would
be three times as much code at every level, and after eight levels Lean gave up. Therefore these functions are
made once for each type, by `deriving` as well as by `CandidType.via`, and are called. What reads a field gets
all that belongs to the record as arguments, and not in one object, which would have to be made for each record.
In nearly all types that saves more than the calls cost. Only a value of `CandidType.via` takes a call more
than the one that represents it, when it is read. That is about 250 instructions, or 40% if it is as small as
a number.

The alternative of a variant is found by a binary search for its id. When the ids were compared one after the
other, each comparison was a part of the one before it, and the C compiler took four minutes for an enumeration
with 300 cases. All alternatives without a value share one function.

A field that is a proof has no counterpart in Candid. The decoder decides the proposition, for which it needs
a `Decidable` instance, and refuses the message if it is false. So a value of such a type comes only from code
that has proved it, or from this check.

## State and upgrades

Lean's heap is of no use to a new version of the program: it is full of addresses of functions and constants
of the old one. So before an upgrade the old version writes each `state` variable to stable memory, as a
Candid message with its type, and the new version reads them. That is how types can change: by the rules of
Candid, which were made for programs of different versions. In two cases the state is read more strictly than
a message, since something would get lost: a value that does not fit in an `opt` is an error, and not `none`,
and so are equal keys in a map or a set.

What the new version cannot read, or does not know, makes it trap, and the system then keeps the old version
with all its data. The alternative for a variable that is missing would be to go on without it, and then a
mistyped name would erase it. The new version also traps if the old one has not saved its state, since an
upgrade can skip the `pre_upgrade` hook. To notice this, each version begins with writing the names of its
variables to the place in stable memory where its end saves them. A version without any variables has nothing
to save, and says so there. So its hook may be skipped.

There is one trap to know of. Saving itself can fail: if there is too much state for the 300 billion instructions of
an upgrade, or for the heap, or if a `pre_upgrade` function of the canister always traps. As long as that is so, no
new version can be installed, and to reinstall the canister would erase its stable memory as well. What remains is an
upgrade that skips the hook, to a version that says of each variable, by its name, that it drops it. The part that
depends only on the types, a table of them in front of each value, is made when a version begins, and kept. So a
version that cannot make it is not installed. In the hook that would show too late.

So how much is too much? In [Ledger.lean](../examples/Ledger.lean) an account takes about 11,000 instructions, most
for reading its key and its balance. So the heap is full first: in a test 13 million accounts survived an upgrade, and
14 million needed more than the 3 GiB that the setting `wasm_memory_limit` allows at first. Large byte arrays take few
instructions, but much of the heap: the message with a variable is made there, in an array that is copied into
one of twice the size when it is full. In tests, upgrades with an array of files failed from 640 MiB on if the
files had been put together from pieces, which leaves them room for twice their size, and from 680 on if not.
With 64-bit addresses they failed from 1,000 on. What can grow without limit belongs in
[stable memory](#state-in-stable-memory).

Stable memory is divided into regions as by the `MemoryManager` of
[ic-stable-structures](https://github.com/dfinity/stable-structures), and the saved state is in region 254. If a
canister has no `state`, no `stable state` and no regions, stable memory is left alone. All regions together can have
252 GiB. The one with the saved state has 4 GiB more, which are kept for it: no region ever gets smaller, so a canister
in which the others have everything could never save its state again. A region that grows takes the pages behind the
others, even if they are there already, because a program in Rust can have had them before its `MemoryManager`. So a
canister cannot take a page there for itself: `System.stableGrow` traps if there are regions.

## State in stable memory

`stable state` declares a map, a set or an array whose entries stay in stable memory, where each is read and
written by itself. [The guide](guide.md#a-lot-of-data) says how to use it.

**Types of their own.** What a `state` holds is a value: methods can copy it, compare it and send it. What is in
stable memory is not, since every access to it is an action. So the type is `StableMap`, and not a `Std.TreeMap`
in another place. The instances of `StableKey` and `CandidType` belong to this type, as that of `Hashable` belongs
to `Std.HashMap`: they say what the bytes mean, so code that sees other instances must not read or write the same
map. Single values are left out. An upgrade keeps them in the heap as well, and there a change of one costs little,
while in stable memory a message would pay 160,000 instructions for the block that it is in.

**One store.** Region 253 belongs to all structures together. It is divided into pages of 64 KiB, because that is
what a message pays for: 80,000 instructions for the first byte that it reads in such a block, and as many again
for the first one that it changes. Each structure is a B+ tree. Its entries are in the leaves, in the order of
their keys, and the pages above say where to look. A page has room for hundreds of accounts, so among a million of
them a look-up reads two pages, and an insertion changes two. A value that is too large for a leaf is in pages of
its own. The pages of a tree that is cleared or dropped are taken apart later, whenever others are needed, so
`clear` takes no longer for more entries.

**How full the pages are.** A page without room for a new entry is divided: in the middle, or, if entries come in
order there, at the new one, so that they fill their pages. An entry at the border of such a page goes to the one
beside it, if that has room. Often users choose the keys, and they must not be able to fill the memory with pages
that have little in them. So pages side by side are joined if they take no more than three quarters of a page
together. Two leaves side by side below the same page always have more than two thirds of a page together, in
whatever order entries come and go. So there are at most about three times as many leaves as the entries fill, and
one more below each page above them. (One of the two can be empty, beside a full one. So little has to be done if the
last element of an array comes and goes there.) The worst trees that we have found take three times the pages that
their entries fill. With the longest keys, of which only seven fit into a page, it is six times.

One more tree is the directory. Under the name of each structure it has the first page of its tree, and what the
bytes of its keys and values mean. If a new version does not mention one of these structures, the upgrade fails, as
it does for a variable. (One without any `stable state` does not contain the code of the trees. It looks at the
place where the directory has the number of its entries.)

Nothing waits in the heap to be written. After each operation all of it is in stable memory, so an upgrade needs
no `pre_upgrade` for it, and nothing gets lost if that hook traps or is skipped. And nothing depends on how Lean's
compiler represents values, which can be different in its next version: what is in stable memory is bytes, whose
meaning this library defines.

**Keys** are compared as bytes, without making Lean values of them. So they are written in such a way that the
order of their bytes is that of the keys. `StableKey` has the laws for this as fields, and `deriving StableKey`
proves them: what is written can be read back, whatever comes before and behind it. So different keys have
different bytes, and two keys can stand one behind the other, as in a pair. That their order is the one of `Ord`
is proved for the types of the library that have one (`OrderedKey`), and so is which keys each kind of range has.

**Values** are written in Candid. A message in Candid begins with a table of its types, which can be as large as
all the rest: an account with five fields takes 82 bytes with it, and 42 without. So the table is in the
directory, once for all values. What is in front of a value is the number of its table, which is one byte.

To read a value takes more stack than to write one. So there could be values that are nested so deeply that no program
can read them, and each loop that comes to one would trap. If callers can add levels, as with answers to answers, one
of them could do that to all others. So if a type contains itself, the bytes of each value are looked at before they
are written, and more than 1,000 levels are an error, though there is stack for about four times as many. Structures and
arrays are levels, and so is a case together with its arguments. An `Option` is none, nor is an array without elements,
nor a case with nothing of this kind in it, since these can come with a change of the type: a value that has been
written must not be too deep to be written again. (That can still happen if a new field has a default value, or if a
type in the value contains itself since the change.)

**Changed types.** If the values have another type in a new version, the upgrade adds its table to the directory, and
does not touch the values: there can be more of them than it could go through. The values that were written with one
table are a *generation*. An old value is read as if each upgrade had converted all of them. That makes a difference:
if a field is `Reserved` in one version, and a later one has a field with the same name, this must not show what a
version before these two had there. (Nor would anybody expect that it is empty. So the upgrade fails until there is a
clause for these values.) So the directory keeps all tables. When a version starts, it compares each of them with the
next one, and makes a list of what is to be done with the bytes of a value, since it does not have the Lean types of
the versions in between.

This comparison is stricter than Candid's subtyping, by which a field that the receiver does not know is dropped,
and an optional one of another type becomes `null`. That is right for two programs that do not know of each other.
Here both types belong to the same one, and what is dropped is lost. It also covers what Candid does not have:

- *Names.* A message only has hashes of them. They are kept for what an error says.
- *Default values.* Without a clause, an old value gets the one of the first version with the field that the canister
  had, even if it is another one now. If nobody can say what it is, as for one that depends on other fields, the upgrade
  fails, also if the field is an `Option`: the program does not say that it is `none`.
- *Conditions*: fields with a proof, what an instance from `CandidType.via` refuses, and that a map or a set has no
  key twice. With a new one the upgrade fails, since the old values were not checked for it. It also fails if the keys
  of such a map lose a part, because two of them could be equal then.
- *Cases without arguments*, which can get some that can be missing. For Candid `null` is no record.

Conditions are compared as texts. Such a text is not what Lean shows, which leaves things out and can be different in
the next version of Lean. It has all functions in the condition with the types that they are applied to, and the
values of the constants and parameters: from `text.length ≤ most` it is `LE.le Nat (String.length text) $1, where $1 =
20`. What a constant is called, how something in the condition is proved, and the namespace of a type make no
difference. A value has the names of its fields and cases in it, so it is the same one if its type gets another case,
and of `limits.title` only this field counts. If a value has a type without a `CandidType` instance, it has no such
text, and the declaration is an error.

Some things go unnoticed: another definition of a function, an instance or a type that the condition mentions, such as
a type that has lost a field, for a parameter that is a type, another one that is the same to Candid, and another way
to compare the keys of a map or the elements of a set. An old value that does not satisfy the condition any more is
then an error when it is read. And if the same condition is written in another way, the upgrade fails. The message has
the old text of each condition, and one can be stated, with `CandidType.via (condition := "…")`.

A clause `from (old : T) => …` is for the values whose type was `T`. The order of the fields and the names of types
make no difference to that. From then on the directory says that these values need a clause, because a later version
without it would make something else of them, or nothing. It is always the clause of the present program that they are
read with, since the program does not have those of earlier versions. So what a clause makes of a value can be
something else in the next version, as long as nobody writes the value again.

The directory also says of each generation whether it can have values. When a version writes its first one, it notes
this there. If a program cannot read a generation that can have some, the upgrade looks through the entries for values
that belong to it. If there are none, it notes this as well, so the next upgrade does not look again. This is the one
thing in an upgrade that takes longer for more entries. It reads only the first bytes of each value.

*A type does not say what a value means*, such as whether an amount is one of dollars or of cents. If the values of
one type become those of the next without a clause, both mean the same, as far as anybody has said. If there is a
clause, they can mean something else. So the directory also keeps which types there were clauses for, and no value
becomes one of a type that can mean something else, unless the program has a clause for it.

*A version can be left out.* One canister gets every version, and another one goes from the first to the third. If the
third one has a clause for the type of the second one, this is for all values of the first canister, since those of
the first version have been ones of the second in between. In the other canister they could become ones of the third
version without it. But then the same value would mean something else there, and nobody would see it. So the upgrade
fails if there is no clause for these values, but one for a type that they could have had in between: right before the
new version, or, if the canister never had this type, right before any version that came after theirs. It does not fail
if the version with their type had this clause already, because then it is for values that were older. Two cases go
unnoticed. The type of the clause can lack a field that these values and the new version have: it would have been given
up in between, and have come back. Or it has a field without a default value that these values lack, and the canister
had this type before.

*A type can come back.* Prices are `Nat`s, then structures with a currency, and then `Nat`s again. The second version
had a clause, so a price of the first one that is still there has been a structure since, and nobody knows any more
what that clause has made of it. The third version cannot read it, and the upgrade to that fails until the second one
has written all prices again. From then on a clause for `Nat` is for prices of the third version. If a type only got one
more field, the second version needs no clause, but the third one, which does not have the field any more, needs one. It
reads the old values with that, and they mean what it makes of them. Then a clause of a fourth version for this type
would be for two kinds of values: for those from before, and for those that the third one has written. So this upgrade
fails, too, until all of them have been written again.

The type has to mean the same again. Otherwise there is nothing that tells the new values from the old ones: if the
third version has cents, and the first one had dollars, any version from before that takes 300 cents for 300 dollars.
So numbers of cents need another type, and the log has a line for each type that comes back.

A version can also be a mistake, and the one before it is installed again. It has the type that the values had before,
and no clause that it did not have then. If the directory knows of nothing that is left of what has been written
since, the versions in between are forgotten, and all values are what they were. So a mistake can be undone at once,
however many entries there are, and the log says so. If something is left, the program does not know what it means. So
the upgrade fails, unless it follows from the types and the clauses that it means the same, and that nothing gets
lost. It also fails if old values would not be what they were for this program: a field that was `Reserved` in between
would be empty in them, and not what the earlier version has left there. A clause for the values in between does not
help against that, so the message says to make the type another one, with clauses for both.

These rules are in [a file of their own](../IC/Candid/History.lean), and [six theorems](../tests/Proofs/History.lean)
are about them, whatever versions follow one another, also if earlier ones are installed again. No value is taken for
one that means something else, if all authors keep to three rules. A type means the same whenever values have it. If the
values of a version mean something else than those of the one before it in the canister, also if that has written none,
they have another type, and there is a clause for theirs. And if the name of a field or a case is gone, it does not come
back for something else. The upgrade fails if a version since the values were written has given up a part of them that
the program has a place for, unless one of its clauses takes them from before that. A clause reads all values that were
written with its type, or the upgrade fails. It also fails if a version since then had a clause for their type, and the
program has none. A version that is installed again reads the values that it knew as before, or the upgrade fails. And
if nothing is left of what has been written since, it can be installed again, unless one of the versions since had its
type. (If it was one of those that are forgotten, it counts as a new one.)

Keys cannot be converted, so for them an upgrade only asks whether their bytes still mean the same. The directory has
their format: the parts of a key one after the other, with the names of fields, of constructors and of the program's
types. Each part has to be of the same kind as before, at the same place. (Only a text or a principal can become a byte
array, since these have the same bytes.) A part without bytes, such as a `Unit`, counts as well, since a text is written
in another way if something follows. A structure in a structure makes no difference to the bytes. The names show whether
two parts have changed places: one that both versions have must stand for the same parts. That is asked for the names of
fields and of types, also for those inside of an `Option` or in the arguments of a constructor. A type has several:
`User.Id` is called `Id` as well, in case the next version has it in another namespace, and a type with parameters, such
as `Id(user)`, is also known by the names of these. If two parts only exchange their names, that looks as if they had
changed places. So it takes two upgrades, the first one to a version without these names. If two parts have no name at
all, as in a `Nat × Nat`, nobody can tell. A constructor is only a number in the bytes, so it has to keep its name as
well. And a condition needs one with the same text about the same parts.

**Loops** remember where they are as long as the tree stays as it is. If it has changed, they search for the last
key once more. So nothing is wrong if a loop changes the map, or if other messages do so while it waits.

**What is proved** about the trees is in [Main.lean](../tests/Proofs/Main.lean): whatever a canister does with
them, all answers are the ones that sorted maps would give. `every_program_is_right` begins with empty memory. The
program makes trees and drops them, inserts, erases and looks up, has loops in which it does all of that, and is
upgraded. Every operation has a result. An insertion is refused if the key is too large, and an insertion or a new
tree if there is not enough memory, and then nothing has changed. The code of the trees is written for any monad
with the operations of [Memory.lean](../IC/StableTree/Memory.lean), so what is proved with a model of the memory
is about the same functions that run in a canister. How many pages a tree takes is not proved, but
[tested](../tests/StableTreeTest.lean). [Keys.lean](../tests/Proofs/Keys.lean) says what the theorem means
for the keys of a program: a loop over `m[a...b]` comes to exactly the entries whose keys are from `a` on and before
`b`, and one over `m.under p` to those whose keys begin with `p`. It comes to each of them once, in the order of
`Ord`, or in the opposite one with `reverse`. (For that, the steps of a loop are written once more for the model. That
those of a `StableMap` do the same is tested.) What is proved about values of earlier versions is said above.

## Timers

The system has one timer for a canister. The library keeps a queue, and sets the system's timer to the first
entry.

If the code of the timers ran directly in `canister_global_timer`, a trap in one would undo the work of the
others, and the system's timer would not be set again. So for each timer that is due the canister calls
itself, and the timer's code runs when the response to that comes, in a message execution of its own. The
method that it calls does not exist, so nobody else can call it either. The response is then an error, but it
comes for certain (property 7).

## Certified data

One node answers a query. To prove the answer, the canister keeps a *hash tree* of its data, as the [interface
specification](https://docs.internetcomputer.org/references/ic-interface-spec/certification) defines it, and
has the subnet sign the hash at its root. [The guide](guide.md#certified-answers) says how to use that.

**One tree.** The subnet signs 32 bytes for the whole canister, but several of its variables may have to be
proved, and those of libraries too. In Rust and Motoko the author of a canister joins them, and sets the
certified data after the installation, after upgrades and after each change. Here the library does that: a
`certified state` has a label in the library's tree, and `set` and `modify` put the hash of the new value
there. The label is the full name of the variable, so libraries cannot get in each other's way.
`export_canister` refuses two variables with the same label, and a canister that has such variables and also a
definition that uses `setCertifiedData`. A version that certifies nothing takes back what the old one has
certified. Otherwise a node could go on to prove that. One that has a definition with `setCertifiedData`, even
if nothing uses it, has to call that function in `@[post_upgrade]`: until then the old hash stays signed.

**One reader.** What `certified` runs is of a type of its own, `Witnessed`. It can read certified variables
and nothing else, and every step puts what it reads into the witness. With `names.at user` a key is written
once, for the value and for its proof. What the code makes of the values is not proved. It has to take care
with `revealOnly`, which gives it all of a value and shows only a part, and with what was read before, with
`get`.

**The proof.** A witness is the tree with hashes in the place of what is left out. [It is
proved](../IC/HashTree/Sound.lean) that nobody can make another one with the same root hash that shows
something else, unless they find two texts with the same SHA-256 hash. This holds for trees that are complete
themselves and have their labels in order, as the library makes them, and if all hashes in the witness have 32
bytes, so a client has to refuse others. Otherwise a node could move the end of a label into the hash that
follows it, and prove that the label is not there.

**The map.** The entries of a `CertifiedMap` are the ends of a binary tree, in which two labels part at the
first bit in which they differ. Motoko's library has the same tree. Its shape depends only on the labels in
it. So two maps with the same entries have the same root hash, however they were made. An upgrade makes the
map again from its entries, and what was certified before still is. In Rust's library the maps are red-black
trees, and their hash depends on the order of the changes. (If the entries in a message are not in order, they
are sorted first. Added one by one, 414 KB that a sender has chosen for that would use up the instructions of
an update.)

Every fork has the hashes of its two children in it, and every entry that of its value. A change or a proof
needs the hashes of the siblings along one path, and has them without looking at the siblings: what a small
message costs is mostly the memory that it touches. In a map with 1,000 entries, one more takes about 24
blocks of SHA-256, and in Rust about 88: there the inner nodes have entries too, and the tree has to be
balanced. (Hashing only when the root hash is asked for was tried as well. Filling a map then costs half, but
a single change in one with 10,000 entries two to three times as much, because the hashes of the siblings are
not at hand.)

The price is that the depth has no limit but the length of the labels, nine levels for each byte. With
principals of callers, hashes and ordinary names it is 10 to 25 with 1,000 to 100,000 entries. But whoever may
choose keys freely can choose them so that the proof for a certain other key gets long: 902 levels and 34 KB
for one of 100 bytes, with 901 entries. Clients with Rust's `serde_cbor` cannot read more than 127 levels, for
which keys of 14 bytes are enough, and the one in Lean reads up to 1,000. So limit the length of such keys, or
take their hash. (In the canister a map can have 14,241 levels before an `insert` runs out of stack and traps.
Everything else, upgrades too, works there with such a map.)

**After a trap** the system runs the last part of `try … finally` in a context in which it does not allow
`certified_data_set`, and a trap there would undo that part. So a change of a certified variable waits there:
queries go on to prove the old value, and a moment later a timer, set like any other with `setTimer 0`,
certifies the new one. It takes the value that the variable has then, and an ordinary change that comes first
certifies what waits as well, so nothing older can replace something newer.

As a timer it runs in a call of the canister to itself. If the hash cannot be made, because it would take too
long, say, only that call traps, and the canister's other timers go on. (Until that value has been replaced,
changes of certified variables trap, and so does an upgrade.) The price is that it comes after the canister's
timers that are due and its calls to itself that have not begun, and waits for as long as the canister cannot
call itself. And the system has one timer for a canister, which the library needs here. So a canister with a
`certified state`, `setCertifiedData` or [web pages](#web-pages) can have no `@[global_timer]` of its own and cannot
call `System.globalTimerSet`, just like one that sets timers. Nor can it call `System.certifiedDataSet`, which does
not know what waits. `export_canister` refuses all three.

While a canister is stopped its timers do not run, and loading a snapshot does not set the system's timer
again. If a snapshot is taken while something waits, and loaded later, that is certified with the next change
at the latest.

**The client's part** is in Lean too, for tests and for programs that ask canisters. It checks the signature of
the subnet, whether this subnet is responsible for the canister, and how old the certificate is, and compares
the root hash of the witness with the one that the subnet has signed. It takes only CBOR that is written in
the shortest way, as the replica and the usual libraries write it. The signatures are BLS signatures on the
curve BLS12-381, for which [IC.Bls12381](../IC/Bls12381.lean) calculates with Lean's own large numbers. So no
library in C has to be linked, and tests can use it, which Lean's interpreter runs: a certificate takes 17 ms
there, and 34 with a delegation, which has a signature of its own. (In a canister it takes 0.9 billion
instructions, or 1.7.)

**The signatures of canisters**, which they make with threshold keys, can be checked too. There are ECDSA
signatures over the curve secp256k1, which Bitcoin and Ethereum use, and the Schnorr signatures of BIP 340 over
the same curve, which Bitcoin uses ([IC.Secp256k1](../IC/Secp256k1.lean)), ECDSA signatures over the curve
secp256r1 ([IC.Secp256r1](../IC/Secp256r1.lean)), and those of Ed25519 ([IC.Ed25519](../IC/Ed25519.lean)).

Programs differ about which signatures are right. From an ECDSA signature anybody can make a second one, with
`n - s` in place of the number `s`. Canisters get the one with the smaller number. Over secp256k1 this library
accepts only that one, as is usual there, and over secp256r1 both. For Ed25519 the rules are those of
[ZIP 215](https://zips.z.cash/zip-0215), which leave nothing open. The replica follows them too. A check takes 3
to 4 ms in Lean's interpreter, and 90 to 130 million instructions in a canister.

These curves and that of the subnets share [their arithmetic](../IC/Curve): all of them calculate with numbers
modulo a prime, and all but that of Ed25519 have the same formulas for points. This code only checks, and sees
nothing that is secret. To sign, it would have to take the same time for every key.

## Web pages

**HTML.** A page shows texts of strangers, and one of them may contain a tag. `html!` is a macro that reads the HTML
of the author while Lean compiles it, character by character, as the
[HTML standard](https://html.spec.whatwg.org/multipage/parsing.html#tokenization) says that browsers do. So it knows
for each `{…}` where a browser is then: between tags, in the quotes of an attribute, in an address, in a script. In the
first three it writes the value so that the browser reads it as a text. In other places nothing would be enough, so
there `{…}` is an error.

A language of its own for HTML, with Lean's commas and brackets, would have been less work to read. But HTML is there
already, in examples and in the heads of authors, and it can be copied from and to other places. The macro does not ask
whether tags are closed or exist, as no browser does. But a text that ends in a tag, in a comment or in a script is an
error, since what comes after it would be read differently.

Lean's parser for `s!"…"` takes each `{` for the start of a value. In a style sheet and in a script there are many
others. So `html!` has a parser of its own, which reads the HTML as well, to know which braces are values.

**Addresses.** In the query of an address a value is encoded as usual. In its path it has to be encoded twice: gateways
decode a path before they divide it at each `/`, so `/files/a%2Fb` and `/files/a/b` are the same to them. They drop empty
parts, and browsers take `.` and `..` out of a path, even encoded. So these have a spelling of their own, and an empty text is
written `%25`, if the value is a whole part of the path. Values side by side are written as one: an empty text in
`{name}{ending}` is nothing. (A dot that has only empty values beside it, as in `{name}.{ending}`, is still taken out, and the
address leads to another page.) In the path of another site, which decodes it once, nobody can write `.` or `..`. There the
address leads to no page then, and not to another one. A value that is the whole address could be `javascript:…`, so only
`http`, `https`, `mailto` and `tel` stay, and pictures in the address itself, but not in SVG, which can contain scripts. In the
name of a site, a value would say which site it is, so there `{site}{path}` is an error.

**Pages.** `@[get "/users/{name}"]` is a note on a function, as `@[query]` is, and the attribute checks its type at once.
`export_canister` makes two methods of all these functions, `http_request` and `http_request_update`. They compare the path of
a request with those in the notes, part by part. A word comes before a parameter, so the order in the file does not matter, and
two functions for the same paths are an error. The arguments are found by their names, in the path, behind the `?` or in the
form, and `FromText` reads them.

**A proof only makes a page fast.** A gateway first calls `http_request`, a query. One node answers that, so gateways do not
believe it without a proof. If there is none, the answer says: call `http_request_update` instead. Then all nodes of the subnet
make the page, which takes a second or two. So the library may take a proof away at any time, and nothing breaks. This is what
[IC.Http.Keep](../IC/Http/Keep.lean) does:

1. An update call makes the page. Meanwhile each variable that the code reads notes that this page has read it, and a map that is
   read with `get?` notes the hash of the key. Then the hash of the response goes into a hash tree.
2. A query makes the page only if it is in the tree. It compares the hash with the one there, and sends the certificate along. So
   even if a variable did not tell of a change, an honest node would show no old page.
3. A message that changes a variable takes the pages out of the tree that have read it. If there are none, that is one comparison.
4. The same message lets the canister call itself. When this call returns, mostly in the same round, the pages without parameters
   are made again, and the one to which a form leads.

What a proof can cover is in the types of pages. Gateways compare the path, and those parameters behind the `?` that the canister
names. So a page of the type `View Response` cannot read the headers of a request, and its parameters there have names of
letters, digits and `-`, since gateways refuse a proof that names others. All else behind the `?`, such as `utm_source`, leads to
the same page, with the same proof.

**Why not in the same message?** The code of a page can fail in ways that no other code can catch: a panic, or no more
instructions, stack or memory. That would undo the change. In a message of its own it undoes only what has been done for other
pages. So then the pages of each function get another message, one after the other, and those of the function that fails wait for
their visitors. Where the system allows no calls, in an installation, an upgrade and after a trap, a timer does this. So it does
if the canister has cycles for less than ten calls: while the one to itself is open, the system sets 44 billion cycles aside,
which the method may need for a call of its own.

**Strangers** choose which addresses they ask for. So pages with parameters are not made again without a visitor: somebody could
ask for thousands of them once, and make every change expensive for ever. And there are [limits](../IC/Http/Keep.lean) for the
number of pages with a proof, for what they have read, and for the work of taking pages out. If one is reached, all pages begin
again without a proof. Strangers can also make the proof of a page long, by asking for names that differ from its name in a
single bit. If it gets too long, the library takes the proofs away from addresses at which there is nothing, and if that is not
enough, this page takes update calls. (If it is too large for that, all pages begin again.) And the library looks up in a search
tree, and not in a hash map, who has read an entry of a map. Strangers could choose numbers that all fall into one bucket.

A method does not fail because of pages. To take them out takes at most two billion instructions, and never more than half of
those that the message has left. Nor does a `finally` after a trap, for which the system leaves two billion: with more than 1,000
pages to tell, all of them begin again. (Only a method that needs all of the 500 calls that a canister can have open at a time,
or all of its cycles, can notice the one of the library.) For other messages there is time left as well: a change has pages made
again until that has taken a billion instructions, and the others wait for their visitors.

**The hash tree** is a `certified state` like those of the author, with the label `http_expr`, where gateways look for it. They
also know an older kind of proof, which covers only the body of a page. The canister's metadata tell them not to take it
(`supported_certificate_versions`). The tree has the hash of each response, below the parts of the path and `<$>`, or `<*>` if it
is for all paths that begin like this. A gateway takes the nearest entry, and the witness shows that there is no nearer one.

So an entry must never be the nearest one for a path that another function answers. If only `/*` has a proof, a node could pass
off that page as the one of `/docs`. To prevent this, each function has an entry from the start on, its mark, which says that an
update call answers there. And one entry can be the page of `/docs/*` for all paths, unless another function answers some of them
and its mark is not nearer: [`Routes.place`](../IC/Http/Place.lean) decides that.

Five theorems say that this is right:

- Gateways accept each proof that the library makes (`Site.accepted`).
- They accept nothing else. Whoever has a tree with the root hash that the subnet has signed, and a response that passes the
  check, has the response that the canister has put there for this path and request, except for the order of its headers and
  the capital letters in their names (`Site.accepted_only`). Nor can somebody pass off a proof that covers less
  (`Site.expression_only`).
- If gateways take an entry for another path than the one it was made for, the same function answers there, and gets the same
  arguments (`Routes.find_of_place`). The same holds if something else is behind the `?` (`Routes.page_of_proof`).

The first one holds for every tree. The [next two](../IC/Http/Sound.lean) assume that the tree was made by changes of an empty
one, and the [last two](../IC/Http/Sound/Routes.lean) that each function has its mark. [`Pages`](../IC/Http/Pages.lean) is the
type of trees with both properties, and the certified variable has this type. What adds and removes pages gives such a tree
again, or Lean would not compile it. As with every proof here, somebody who finds two texts with the same SHA-256 hash is not
covered, nor are paths with a part that is `<$>` or `<*>`, which never get a proof.

What an honest canister could still do wrong is not proved, but tested: that a page loses its proof with each change of what it
shows. This is why a page cannot be `Read` code. It would compile with the time in it, and nothing could tell when that changes.

**Links.** Whether `/user/{name}` has a page cannot be seen in one function. So `html!` and `url!` leave a note of each address,
form and field in the program: as the first argument of a function that gives back its second one. `export_canister` looks for
these notes in all definitions of the canister, and compares them with the pages. It warns only of what is certainly wrong. If
a part of an address is a value, any page that fits some value will do. If a form has two buttons that send it to two functions,
a field that only one of them reads is no mistake. And a page for `/*` fits all addresses, unless there is the number 404 in its
code or in what it uses. If it takes the `Request`, it fits all the same, since it can look at the address.

**What is no form.** In a function whose fields can all be missing, `none` and `false` stand for a field that was left empty and
for a checkbox that is not checked. If such a function got a form in a format that the library does not read, or JSON, it would
save nothing but these. So it does not run then, and the browser gets the status 415.

**Who asks.** Gateways call without a signature, for everybody, so `caller` is the anonymous user. Many canisters refuse that
one in `@[inspect_message]`, and would refuse all browsers as well. So this hook is not asked about `http_request_update`.

## What has to be trusted

A theorem says what a Lean function computes. That the canister computes the same depends on more:

- *Lean's kernel*, which has checked the proof, and the axioms that it uses. The theorems in this library and
  in its examples use the three usual ones (`propext`, `Quot.sound`, `Classical.choice`). `#print axioms`
  shows them for yours.
- *Lean's compiler and runtime.* They are the same as for every compiled Lean program. For numbers, arrays,
  strings and some other types the runtime has code in C, which takes the place of the definitions that proofs
  are about.
- *Lasm*, and what it uses: clang, `wasm-ld` and Binaryen's `wasm-opt`. Also its [target](../lasm/src/ic) for
  the Internet Computer.
- *This library.* Its codec for Candid, the compression function of SHA-256, the CBOR of witnesses, that `HashTree.lookup`
  finds what the specification says, that `html!` reads HTML as browsers do, which function answers a request of a browser,
  that gateways check a proof as [`accepts`](../IC/Http/Sound.lean) says, and that each variable tells the pages that have read
  it, are tested, not proved correct. So are the client that checks certificates, and everything that checks signatures. What
  the functions of the System API do is described nowhere in Lean. In four places the code that runs is not the definition but
  another (`implemented_by`): for the conversions between contexts, and for what the decoder remembers of a message's types.
- *What is under and above the trees of `stable state`.* The proofs are about a [model](../tests/Proofs/Model.lean)
  of memory. That stable memory behaves like it is tested: a canister runs the same programs in a page of stable
  memory and in the model. So is the division into regions, and what stands above the trees: the functions of
  `StableMap`, `StableSet` and `StableArray`, the bytes of values, how one of a type becomes one of another, which
  changes of types are accepted, and the directory. A program that writes to the region of the store with the functions
  of `IC.System` can damage it.
- *The Internet Computer.* An update is run by all nodes of a subnet, of which more than two thirds have to be
  honest. The answer to a query comes from one node, and only a [proof](#certified-data) that the client checks
  makes it as good as that of an update, except that it can be five minutes old, if nobody finds two texts with
  the same SHA-256 hash.
- *The controllers of the canister*, who can replace it by another one.

It also depends on what the theorem is about. Lean proves nothing about the contents of an `IO.Ref`, or about
what other canisters do. So theorems are about the functions that a method applies to the state, not about a
method with its calls. The type of a `state` variable does more. If it contains a proof, that holds for the
variable at all times, whatever the methods do, since the type has no other values.
[Ledger.lean](../examples/Ledger.lean) is written this way.

To compare a canister with its source, build it again. The same sources give the same bytes, wherever they
are, and `build-info.json` has the hash that the system shows as the canister's module hash.

## Tests

`lake test` runs all of them, and GitHub does so [for every pull request](../.github/workflows/tests.yml), on
Linux. `tests` and `examples` are Lake packages of their own, which use the library in the folder above them. If
their modules belonged to the library's package, a project that uses it could not import modules of its own with
the same names, such as `Types` or `Counter`.

- *When Lean compiles the tests*: code that must be accepted, code that must be refused and what is said about
  it ([Rejected.lean](../tests/Tests/Rejected.lean)), `import_candid` for the examples in DFINITY's Candid
  repository, for the standard ICRC-3 and for names that collide, the code that `lake exe ic import` writes,
  `IC.Management` against the interface in the specification, and a proof about tree maps that are read.
- *A program without canisters* compares `IC.Candid` with the specification, with random data and with known
  values. `lake exe tests <seed> <rounds>` in `tests` takes other random data, or more of it. It also tries the
  HTTP client that speaks to PocketIC, with a server that cuts its answers in two at any place
  ([Http.lean](../tests/Tests/Http.lean)).
- *`html!` and `url!`*: random HTML with a text at a random place, made while Lean compiles the tests, and random texts. A
  reader of HTML that shares nothing with the library has to find each text where it stands, and nothing else may change
  ([Html.lean](../tests/Tests/Html.lean)). Once, Chromium has read 7,500 such pieces, with the same result.
- *Web pages*: random paths for random sets of pages, for which the nearest page has to answer, with the arguments of which the
  path was made ([Pages.lean](../tests/Tests/Pages.lean)). What Lean says of functions that cannot be pages
  ([PagesRejected.lean](../tests/Tests/PagesRejected.lean)), and of links and forms that lead nowhere
  ([PagesLinks.lean](../tests/Tests/PagesLinks.lean)). Behind the gateway that is in PocketIC, pages of all types, forms,
  parameters, and links that lead to users with odd names ([Pages.lean](../tests/Tests/PocketIC/Pages.lean)).
- *Proofs of web pages*: random trees that change, in which a dishonest node looks for a wrong page for random requests
  ([Places.lean](../tests/Tests/Places.lean)). And 360 random requests, responses and trees with what DFINITY's libraries say
  of them, which gateways use: the hashes, and whether the proof is right ([Responses.lean](../tests/Tests/Responses.lean)). In
  PocketIC ([PageProofs.lean](../tests/Tests/PocketIC/PageProofs.lean)) a canister changes variables of all kinds at random,
  also around traps and upgrades. After each change it makes all pages with a proof once more, to compare. Other tests have
  pages that fail in six ways, forms, methods and timers at the same time, snapshots, strangers who ask for thousands of names,
  hardly any cycles, and a dishonest node that gives each page with its proof as the answer for a hundred other addresses. Who
  is told when a variable changes is also compared with a simple model ([Views.lean](../tests/Tests/Views.lean)).
- *The trees of `stable state`*: `lake build Proofs` in `tests` checks the proofs, and
  `lake exe stable-tree-test <bytes in a page> <seed> <rounds>` compares trees with maps of the standard library while
  memory runs out, and looks at every page. There entries also come in the worst orders that we have found, and must not
  take many pages, or need many to be written. `lake test` writes and reads random keys and values, and takes types
  through many versions, of which some are earlier ones again. What old values should be then, a program says that
  converts all of them in every upgrade, and what old keys mean, a second reader that knows only the bytes of each
  format.
- *In [PocketIC](https://github.com/dfinity/pocketic)*, which runs the code of the real replica: what
  canisters do there, the examples among them. `IC.Candid` writes and reads the messages of these tests, so
  they would not show a mistake that it makes in both directions. The comparison with the specification would,
  and so would [Types.lean](../tests/Tests/PocketIC/Types.lean): there the specification writes and reads the
  messages, and some are from DFINITY's library for JavaScript. With `WASM64=1` in the environment the
  canisters have 64-bit addresses. [Wasm64.lean](../tests/Tests/PocketIC/Wasm64.lean) has both kinds: it fills
  their heaps, and upgrades from one to the other. What PocketIC cannot show yet, a heap of more than 6 GiB,
  it tries in Node. Lake compiles these canisters, and only if something in them has changed. The
  [lakefile](../lakefile.lean) has a facet for that, `lake build Main.lean:canister`, which projects that use
  this library have too.
- *Versions one after the other*: [Versions.lean](../tests/Tests/PocketIC/Versions.lean) takes a canister at random
  through versions with a `state`, a `stable state`, both or neither under the same names. In between there are
  hooks that are skipped or trap, and snapshots. After each step it compares what is there with a simple model.
- *What earlier versions of this library have written*: [formats](../tests/formats) has the stable memory of a
  canister with values and keys of all kinds and a saved `state`, and
  [StableFormat.lean](../tests/Tests/PocketIC/StableFormat.lean) reads it with the present code. When the bytes
  change, another file is added, and none is ever replaced.
- *The client for PocketIC in Lean*, with canisters of the other tests: each of its functions, a server that
  hangs, fails or cannot be started, and how PocketIC is installed
  ([PocketIC.lean](../tests/Tests/PocketIC.lean), `lake exe pocketic` in `tests`).
- *`IC.Test`*, with which users write tests: what its functions do, what Lean says of slips in a test
  ([Slips.lean](../tests/Tests/PocketIC/Slips.lean)), and what `lake test` says of more than a hundred others,
  most of them [wrong on purpose](../tests/wrong/Tests). The comment of each says what should come of it.
  Some end their process, take too long, or stop PocketIC, and the others in the run must not suffer from it. If
  somebody ends a run, no program of it may stay behind ([Runner.lean](../tests/Tests/PocketIC/Runner.lean)).
- *The documentation* ([Docs.lean](../tests/Tests/PocketIC/Docs.lean)): every piece of Lean code in the guide
  and the README is compiled, and every example in the comments of `IC.Test` and of the client. The guide's
  first canister is built as it says, installed and upgraded, and so is the one with `stable state`. The tests and
  the program in its chapter on tests run.
- *Certified data*, in each of these: when Lean compiles the tests, proofs about the maps, and that a witness
  cannot show anything that is not in the map ([Proofs.lean](../tests/Tests/Proofs.lean) has examples).
  `lake test` compares the maps with simpler ones. In PocketIC the client in Lean checks the certificates, and so
  does the one in the guide, with DFINITY's library ([Client.lean](../tests/Tests/PocketIC/Client.lean)).
- *Certificates*: some in which all is right but one thing, and recorded ones of the real network and of
  PocketIC ([Certificate.lean](../tests/Tests/Certificate.lean)). These may not be accepted if one of their bits
  is changed, which is tried with 500 bits of each.
- *Signatures* of subnets ([Bls12381](../tests/Tests/Bls12381)) and of canisters
  ([Ecdsa.lean](../tests/Tests/Ecdsa.lean), [Bip340.lean](../tests/Tests/Bip340.lean),
  [Ed25519.lean](../tests/Tests/Ed25519.lean)): the tests try what has to hold for random numbers and points, the
  examples of the standards, and signatures from others, such as those of
  [Wycheproof](https://github.com/C2SP/wycheproof), which collects attacks and known mistakes of programs. The
  threshold keys of PocketIC sign as well ([Management.lean](../tests/Tests/PocketIC/Management.lean)).

### How `lake test` works

In a project that uses this library, `lake test` starts the program [IC.Test.Run](../IC/Test/Run.lean).

It lets Lake compile the tests, and then the canisters that they use. `import_canister` needs only what Lean has
compiled of a canister, in which `export_canister` has left the interface. So the editor shows mistakes in a test
before there is a WebAssembly module.

Then it starts PocketIC, and for each file with tests a process, which loads the compiled file and lets Lean's
interpreter run it. So files can use the same names, and nothing has to be linked. If a test crashes or never
ends, that ends the process of its file, and no other. The tests that ran in it at the time run again in a new
one, one after another, to see which of them is to blame.

Each test has a PocketIC instance of its own, whose clock only moves when the test says so. That it can move by
days has a price: PocketIC forgets a message that had no round within five minutes, and an answer five minutes
after it came. So before the clock moves, the library makes a round for messages that had none, and it keeps the
answers that are there.

A test fails if something has gone wrong that it has not looked at: a call that was rejected, an answer that is an
`.error`, a message that was submitted and still has no answer at the end, or a panic in Lean, which otherwise only
prints a line. A trap that no answer tells of, such as one in a timer, is a note below the test, since it can be
what the test is about.

## Costs

On a subnet of 13 nodes an instruction costs one cycle. An update that a user sends costs 6.2 million cycles
before it begins, and 2,000 for each byte of the message. With all of this:

| Million cycles | 32 bits | 64 bits |
| --- | --- | --- |
| `add` in [Counter.lean](../examples/Counter.lean) | 7.3 | 8.1 |
| `icrc1_transfer` in [Ledger.lean](../examples/Ledger.lean), with 1,000 accounts | 8.1 | 9.4 |
| … with 100,000 accounts | 10.2 | 13.6 |
| an upgrade of this ledger with 100,000 accounts to a new version | 5,370 | 5,160 |

Of the upgrade, about 3,920 are for compiling the new module, 450 for sending it, and 990 for the state. The
64-bit module is smaller, which saves 210.

With 64-bit addresses an instruction costs two cycles, except in installations and upgrades. The same work
takes as many instructions, within 2%. An access to memory counts as two of them in a 64-bit module and as one in
a 32-bit module, but there it needs another one before it, which makes 32 bits of the address.

And reading a message, and adding up what is in it:

| | Million instructions |
| --- | --- |
| a `blob` of 1 MB | 5 |
| a `vec nat64` with 100,000 elements | 66 |
| a `vec nat` with 100,000 elements | 58 |
| 10,000 records of a text, a number and an `opt` | 59 |

A certified map costs more than a `Std.TreeMap`, above all in an upgrade, which has to make all hashes again.
Whole messages, with texts of 20 bytes in a map of 10,000:

| Million instructions | `Std.TreeMap` | `CertifiedMap` |
| --- | --- | --- |
| an update that adds an entry | 2.3 to 2.8 | 2.6 to 3.9 |
| a query for an entry, here with the proof | 1.2 | 1.8 |
| what each entry adds to an upgrade | 0.012 | 0.050 |

An upgrade may take 300 billion instructions. That is enough for more than five million such entries.

A map in stable memory costs a small message less than one in the heap, whose entries are spread over many blocks
of memory. Here are messages with one operation, on accounts of three fields, above one that does nothing:

| Million cycles | `Std.TreeMap`, with 100,000 entries | … with 1,000,000 | `StableMap`, with 100,000 | … with 1,000,000 |
| --- | --- | --- | --- | --- |
| look up | 1.1 | 1.4 | 0.18 | 0.18 |
| change | 2.0 | 2.4 | 0.27 | 0.27 |
| add | 3.5 | 5.2 | 0.34 | 0.34 |
| remove | 4.0 | 6.0 | 0.33 | 0.35 |
| what the entries add to an upgrade | 1,130 | 12,900 | 0 | 0 |

Without any entries the upgrade costs 3,600 million cycles with the `Std.TreeMap`, and 6,200 with the `StableMap`,
whose module is larger. Most of this is for compiling it.

A message that uses many entries has to read each of them from its bytes. A loop takes 11,000 instructions for each of
these accounts, where the `Std.TreeMap` takes 1,900. (If only the keys are read, it is 3,500.) Each version that
changes the type of the values adds to that almost as much as it takes to read a value: after one it is about twice as
long, and after five more than five times, until the value is written again. An upgrade that moves a map from the heap
to stable memory takes 35,000 instructions for each account of five fields.

A web page with a proof costs its visitors nothing, and the canister has to make it again after a change:

| | |
| --- | --- |
| a query for a small page | 1.5 million instructions, 3.5 million if 1,000 pages have a proof, 5.5 million with 9,900 |
| making it in an update call, with its proof | 1.3 million, 5 million with 1,000 pages, 8 to 13 million with 9,900 |
| a query for a page of 1 MB | 127 million, and 3 million if it never changes |
| a change that takes all proofs away | 7 million with 1,000 pages, 52 million with 9,900 |
| a change that takes the proofs of some pages away | 0.4 to 0.6 million for each. If that would be more than 2 billion, all lose them |
| a new entry in [Guestbook.lean](../examples/Guestbook.lean) | 22 million cycles, 23 million with 100 entries, and 8 million if no page showed it |
| a visit of this guestbook with 100 entries | nothing, and 12 million cycles if it took an update call |

To read a variable that no page shows and to change it costs 176 instructions, which is 56 more than without all this. In the
code of a page, each entry that it reads from a map costs about 2,000 instructions more, and 10,000 if no page has read it before.

What a small message costs is mostly memory. The replica counts 80,000 instructions for each block of 64 KiB
that a message execution touches in the heap, and in an update another 80,000 for each that it changes. A
query that does nothing touches six: there are Lean's constants and variables, the stack, and what the memory
manager knows of the heap.

The module of a small canister has 0.65 MiB, of which 0.43 are Lean's runtime, and that of `Ledger.lean` 0.95
MiB. The first `stable state` adds 0.63 MiB, and each further one 10 to 40 KiB. Compressed all of this takes a
quarter, or a little less.

## What is missing

- *An agent*, for programs in Lean that ask canisters on the real network. There is only the part that checks a
  certified answer.
- *Use.* No canister that was made with this has run on the real network. Everything is tested in PocketIC, on
  Linux with an x86-64 processor. An earlier version has also passed all tests on macOS with Apple's, but they do
  not run there for every change. Lasm supports Linux on ARM64, macOS on x86-64 and Windows too, but nobody has
  tried this library there. The commands for `icp` in the guide follow DFINITY's documentation and have not been
  run.
- *An audit.*

And some limits that are known:

- If the keys of a map have two instances of `Hashable`, one in the file that reads an entry and another in the file that changes
  it, a page can keep an old proof. Nothing checks this.
- If a snapshot of a canister that is not stopped is loaded, pages that were about to be made again at that moment wait for their
  visitors.
- What is in `stable state` cannot be certified, and all of it together has at most 252 GiB, since the regions are
  laid out as in Rust.
- `Locks` is a list. It is meant for as many keys as there are calls open, not for many thousands.
- In the last part of `try … finally`, after a trap, the system does not allow everything. `acceptCycles`
  traps there, and `setCertifiedData` takes effect a moment later.
- If a future is never awaited, an error in it goes unnoticed.
- Recursion takes stack, and a canister that uses up its 5 MiB traps. They are enough for about 100,000 levels
  of a simple function, and for 20,000 to 40,000 of one that may wait. (WebAssembly's tail calls would help in
  some cases, but not where Lean has to release an argument after the call.)
- A canister whose stable memory has other contents than regions cannot be upgraded to one with `state` or
  `stable state`. One in Rust that has something in the regions 253 or 254 has to
  [copy it to another one](guide.md#regions) first.
- Constants that take long to compute are computed when they are first needed. If that is in a query, the
  result is lost with the query's other changes, and the next one computes it again.

## What others could take over

Lasm could have the target. It is written so that it can: it does not depend on this library, and has
documentation of its own. The two edits to the initializers and to compiling would help its other targets as
well.

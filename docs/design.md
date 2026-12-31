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
- [Timers](#timers)
- [Certified data](#certified-data)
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
| [IC.System](../IC/System.lean) | the System API as it is: 54 functions on Lean's types, which check nothing |
| [IC.Execution](../IC/Execution.lean), [IC.Api](../IC/Api.lean) | the types of canister code, and the System API with these types |
| [IC.Call](../IC/Call.lean) | calls of other canisters, `await`, futures, locks |
| [IC.State](../IC/State.lean), [IC.Stable](../IC/Stable.lean) | variables that outlast upgrades, and stable memory |
| [IC.Timer](../IC/Timer.lean) | timers |
| [IC.CertifiedMap](../IC/CertifiedMap.lean), [IC.HashTree](../IC/HashTree.lean), [IC.Sha256](../IC/Sha256.lean), [IC.Certified](../IC/Certified.lean) | certified data: maps with a hash tree, and answers with a proof |
| [IC.Agent.Certificate](../IC/Agent/Certificate.lean), [IC.Cbor](../IC/Cbor.lean), [IC.Bls12381](../IC/Bls12381.lean) | the client's part: certificates, and the signatures of subnets in them. `import IC` does not contain it |
| [IC.Secp256k1](../IC/Secp256k1.lean), [IC.Secp256r1](../IC/Secp256r1.lean), [IC.Ed25519](../IC/Ed25519.lean) | check the signatures that canisters make with threshold keys. `import IC` does not contain them either |
| [IC.Curve](../IC/Curve) | the arithmetic for all of these signatures |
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

`lasm/src/ic` adds a target for this, 1,300 lines of C and JavaScript. [Its documentation](../lasm/docs/IC.md)
describes it. It knows nothing of this library: a function with the C name `canister_query__greet` becomes the
query `greet`, and that is about all.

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
upgrade can skip the `pre_upgrade` hook. A byte in page 0 of stable memory says that there is a state, so a
canister with a `state` has this page from its installation on.

There is one trap to know of. Saving itself can fail, if there is too much state for the 300 billion
instructions of an upgrade, or for the heap. Then the canister cannot be upgraded until it has less. Skipping
the hook does not help, and reinstalling the canister erases its regions as well. In
[Ledger.lean](../examples/Ledger.lean) an account takes about 11,000 instructions, most for reading its key and
its balance. So the heap is full first: in a test 13 million accounts survived an upgrade, and 14 million needed
more than the 3 GiB that the setting `wasm_memory_limit` allows at first. Large byte arrays take few
instructions, but much of the heap: the message with a variable is made there, in an array that is copied into
one of twice the size when it is full. In tests, upgrades with an array of files failed from 640 MiB on if the
files had been put together from pieces, which leaves them room for twice their size, and from 680 on if not.
With 64-bit addresses they failed from 1,000 on. What can grow without limit belongs into a `Region`.

Stable memory is divided into regions as by the `MemoryManager` of
[ic-stable-structures](https://github.com/dfinity/stable-structures), and the saved state is in region 254. If
a canister uses neither regions nor `state`, stable memory is left alone.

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
`certified state` or `setCertifiedData` can have no `@[global_timer]` of its own and cannot call
`System.globalTimerSet`, just like one that sets timers. Nor can it call `System.certifiedDataSet`, which does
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
- *This library.* Its codec for Candid, the compression function of SHA-256, the CBOR of witnesses, and that
  `HashTree.lookup` finds what the specification says, are tested, not proved correct. So are the client that
  checks certificates, and everything that checks signatures. What the functions of the System API do is
  described nowhere in Lean. In four places the code that runs is not the definition but another
  (`implemented_by`): for the conversions between contexts, and for what the decoder remembers of a message's
  types.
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
  first canister is built as it says, installed and upgraded, and the tests and the program in its chapter on
  tests run.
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

What a small message costs is mostly memory. The replica counts 80,000 instructions for each block of 64 KiB
that a message execution touches in the heap, and in an update another 80,000 for each that it changes. A
query that does nothing touches six: there are Lean's constants and variables, the stack, and what the memory
manager knows of the heap.

The module of a small canister has 0.66 MiB, of which 0.43 are Lean's runtime, and that of `Ledger.lean` 0.93
MiB. Compressed it is a quarter of that.

## What is missing

- *Maps in stable memory*, as in `ic-stable-structures`. There are only regions of bytes.
- *An agent*, for programs in Lean that ask canisters on the real network. There is only the part that checks a
  certified answer.
- *Use.* No canister that was made with this has run on the real network. Everything is tested in PocketIC, on
  Linux with an x86-64 processor. An earlier version has also passed all tests on macOS with Apple's, but they do
  not run there for every change. Lasm supports Linux on ARM64, macOS on x86-64 and Windows too, but nobody has
  tried this library there. The commands for `icp` in the guide follow DFINITY's documentation and have not been
  run.
- *An audit.*

And some limits that are known:

- `Locks` is a list. It is meant for as many keys as there are calls open, not for many thousands.
- In the last part of `try … finally`, after a trap, the system does not allow everything. `acceptCycles`
  traps there, and `setCertifiedData` takes effect a moment later.
- If a future is never awaited, an error in it goes unnoticed.
- Recursion takes stack, and a canister that uses up its 5 MiB traps. They are enough for about 100,000 levels
  of a simple function, and for 20,000 to 40,000 of one that may wait. (WebAssembly's tail calls would help in
  some cases, but not where Lean has to release an argument after the call.)
- A canister whose stable memory has other contents than regions cannot be upgraded to one with `state`.
- Constants that take long to compute are computed when they are first needed. If that is in a query, the
  result is lost with the query's other changes, and the next one computes it again.

## What others could take over

Lasm could have the target. It is written so that it can: it does not depend on this library, and has
documentation of its own. The two edits to the initializers and to compiling would help its other targets as
well.

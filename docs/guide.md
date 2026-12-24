# Writing canisters in Lean

This guide is for those who know some Lean and have heard of the Internet Computer. It goes from an empty
directory to canisters that call others and keep money apart, with proofs where they help.
[design.md](design.md) says how it all works inside.

- [What you need](#what-you-need)
- [A first canister](#a-first-canister)
- [Deploying it](#deploying-it)
- [Methods](#methods)
- [Data](#data)
- [State and upgrades](#state-and-upgrades)
- [Errors](#errors)
- [Calling other canisters](#calling-other-canisters)
- [Timers and other hooks](#timers-and-other-hooks)
- [What the system can do for you](#what-the-system-can-do-for-you)
- [Web pages](#web-pages)
- [A lot of data](#a-lot-of-data)
- [Proofs](#proofs)
- [Tests](#tests)
- [Limits and costs](#limits-and-costs)
- [When something is wrong](#when-something-is-wrong)

## What you need

- [elan](https://lean-lang.org/install/), which installs the version of Lean that a project asks for.
- [Node.js](https://nodejs.org) 24 or newer. The compiler from Lean to WebAssembly runs on it.
- git, with which Lake (Lean's build tool) fetches this library.

That is all. The first build installs the compiler, [Lasm](https://github.com/Millillion/lasm), in a cache of
its own. Everything has so far been tested on Linux with an x86-64 processor only; Lasm also supports ARM64,
macOS and Windows.

Nix is not needed. With Nix, `nix develop` in this repository gives a shell with these programs and those for
the [tests](#tests). On NixOS some of the compiler's programs, which are downloaded, need
[nix-ld](https://github.com/nix-community/nix-ld): `programs.nix-ld.enable = true;`.

## A first canister

A canister is a Lake project. Make a directory with these three files.

`lean-toolchain`, the version of Lean, which has to be the one that this library uses:

```
leanprover/lean4:v4.35.0
```

`lakefile.toml`:

```toml
name = "greeter"
defaultTargets = ["Main"]

[[require]]
name = "laconic"
git = "https://github.com/basvandijk/laconic"
rev = "main"

[[lean_lib]]
name = "Main"
```

Lake notes in `lake-manifest.json` which commit of the library it took, and stays with it until you run
`lake update`. For a copy of the library on your own disk, write `path = "../laconic"` instead of the lines
with `git` and `rev`.

`Main.lean`:

```lean
import IC
open IC

/-- The greeting's first word. -/
state greeting : String := "Hello"

/-- Greets somebody. -/
@[query] def greet (name : String) : Query String := do
  return s!"{← greeting.get}, {name}!"

/-- Changes the greeting. -/
@[update] def setGreeting (word : String) : Update Unit := greeting.set word

export_canister
```

A query is answered by one node of the network, at once, and changes nothing. An update goes through
consensus, which takes a second or two, and its changes last. `export_canister` stands at the end of the main
file. It makes a canister of all methods in the file and in the modules that it imports.

Now build it:

```bash
lake exe ic build
```

The first time this takes a few minutes, since it installs the compiler: a download of 600 MB, which takes 3.5
GB of disk space in `~/.cache/laconic` and `~/.cache/lasm`. Later builds take about 10 seconds. The result is
in `build/Main`:

| File | |
| --- | --- |
| `main.wasm.gz` | the canister's module, to install |
| `main.wasm` | the same, not compressed |
| `main.did` | its interface in [Candid](https://docs.internetcomputer.org/references/candid-spec), which is also a part of the module |
| `build-info.json` | the hashes of both modules and what they were made with |
| `THIRD_PARTY_NOTICES.txt` | the licenses of what is in the module |

In an editor, or with `lake build`, Lean checks the same code without compiling it, in a second or so. The
command `#candid` shows the interface so far.

A project can have several canisters. Each has a main file with an `export_canister`: `lake exe ic build
Ledger.lean` writes to `build/Ledger`.

## Deploying it

DFINITY's [`icp`](https://docs.internetcomputer.org/getting-started/quickstart) runs a local network and
deploys to it and to the real one. Its configuration, `icp.yaml`, says how the canister is built:

```yaml
canisters:
  - name: greeter
    build:
      steps:
        - type: script
          commands:
            - lake exe ic build
            - cp build/Main/main.wasm.gz "$ICP_WASM_OUTPUT_PATH"
```

```bash
icp network start -d
```

```bash
icp deploy
```

```bash
icp canister call greeter greet '("Lean")'
```

Deploying again upgrades the canister, and it keeps its state. `icp deploy -e ic` deploys to the real network,
which costs cycles.

Put `/build/` and `/.lake/` into `.gitignore`.

## Methods

A method is a Lean function with an attribute. Its parameters and result have types that a message can carry
(see [Data](#data)). It gives a value, or code that computes one, and the type of the code says what it may
do:

| Type | May |
| --- | --- |
| `Query α` | read the state |
| `Update α` | read and change the state, call other canisters, and use the cycles that came with the call |
| `CompositeQuery α` | read the state, and call queries of other canisters on the same subnet |
| `Read α` | read the state: for functions that are used in all of the above |
| `Write α` | also change it, but not wait for anything: for functions that are used in updates, timers and hooks |
| `Async α` | also call other canisters: for functions that are used in updates and timers |

`Read` code can be used in `Write` code, that in `Async`, and that in `Update`. A query that tries to change
the state does not compile.

```lean
state total : Nat := 0

/-- What comes in the comment before a method is also in the interface. -/
@[query] def current : Query Nat := total.get

def raise (n : Nat) : Write Unit := total.modify (· + n)

/-- Adds up the numbers, and gives the new total. -/
@[update] def add (numbers : Array Nat) : Update Nat := do
  raise numbers.sum
  total.get

/-- A method without code: it computes its result of its parameters. -/
@[query] def double (n : Nat) : Nat := 2 * n

/-- The interface has the name `reset-total`. The guard runs before the arguments are read. -/
@[update "reset-total" (guard := requireController)] def reset : Update Unit := total.set 0

/-- Who calls? -/
@[query] def whoami : Query Principal := caller

/-- A method that has to be paid for. -/
@[update] def premium : Update String := do
  requireCycles 1_000_000_000
  return "Thank you!"
```

A guard is `requireController`, `requireSigned` (anybody but the anonymous user), or a `Read Unit` of your own
that throws an error if the caller may not do this.

`IC.Api` has what a canister can ask the system: `caller`, `canisterSelf`, `time` (in nanoseconds since 1970),
`cycleBalance`, `isController`, `environmentVariable?`, `print` for the canister's log, and more.

## Data

| Lean | Candid |
| --- | --- |
| `Nat`, `Int`, `UInt8` … `UInt64`, `Int8` … `Int64` | `nat`, `int`, `nat8` … `nat64`, `int8` … `int64` |
| `Float`, `Float32`, `Bool`, `String` | `float64`, `float32`, `bool`, `text` |
| `Principal`, `ByteArray`, `Unit` | `principal`, `blob`, `null` |
| `Option α`, `Array α`, `List α` | `opt α`, `vec α`, `vec α` |
| `α × β × γ` | `record { α; β; γ }` |
| `Std.TreeMap κ α`, `Std.HashMap κ α` | `vec record { κ; α }` |
| `Except ε α` | `variant { Ok : α; Err : ε }` |
| your structures and inductive types, with `deriving CandidType` | `record` and `variant` |
| `MethodRef .query (α → β)` | `func (α) -> (β) query` |

```lean
structure Profile where
  name : String
  /-- Left out by those who do not want to say. -/
  age : Option UInt8 := none
  deriving CandidType

inductive Shape where
  | Point
  | Circle (radius : Float)
  | Polygon (_ : Array (Float × Float))
  deriving CandidType

/-- A party that fits at a table. -/
structure Party where
  guests : Nat
  fits : 0 < guests ∧ guests ≤ 8
  deriving CandidType

@[query] def tablesFor (party : Party) : Nat := 8 / party.guests
```

In the interface, which has only the types that some method uses, these are

```candid
type Profile = record { name : text; age : opt nat8 };
type Shape = variant { Point; Circle : record { radius : float64 }; Polygon : vec record { float64; float64 } };
type Party = record { guests : nat };
```

The proof in `Party` is not in the interface. It is checked when a message is read: a call with no guests, or
with nine, is refused before `tablesFor` runs, and the function can rely on what it proves. For a type that is
not a structure or an inductive type of its own there is `CandidType.via`, which represents it by another type
and may refuse values. [Ledger.lean](../examples/Ledger.lean) uses it for subaccounts of 32 bytes.

**Changing an interface.** Clients that know an older version of the interface can go on calling the canister
if the new one only *adds*: methods, fields in results, `Option` fields in parameters. Lean can check this. If
`v1.did` is the interface of the version that is in use, end the file with

    export_canister implements "v1.did"

and it is an error if a client of that interface could not use the canister. The same serves to implement a
standard: [Ledger.lean](../examples/Ledger.lean) `implements "icrc1.did"`.

One thing Lean does not check: the limit for the values of a message. A client that sends thousands of small
records at once can be refused after you have added many `Option` fields to them. [Limits and
costs](#limits-and-costs) says how to avoid it.

## State and upgrades

`state` declares a variable of the canister. Between messages it keeps its value, and in upgrades as well.

```lean
state scores : Std.TreeMap Principal Nat := {}

/-- Starts again at every upgrade. -/
transient state visits : Nat := 0

@[query] def scoreOf (player : Principal) : Query Nat := return (← scores.get).getD player 0

@[update (guard := requireSigned)] def win : Update Nat := do
  let player ← caller
  visits.modify (· + 1)
  scores.modify fun s => s.insert player (s.getD player 0 + 1)
  scoreOf player
```

The type of a variable needs a `CandidType` instance, since an upgrade saves the variable as a Candid value
and reads it again. A `transient state` does not.

**Upgrades.** A new version may have new variables, which begin with their initial values. The type of an old
one may change as a Candid type may: a structure can get a new `Option` field, a `Nat` can become an `Int`. If
the new version cannot read a variable, or does not have it, the upgrade fails, and the canister goes on with
the old version. So nothing gets lost by mistake. To remove or rename a variable, say so with `former state`.
In this version of a canister `owner` has become `owners`:

```lean
former state owner : Principal
state owners : Array Principal := #[]

@[post_upgrade] def migrate : Init Unit := do
  if let some principal ← owner.get? then owners.set #[principal]
```

In the version after that both lines about `owner` can go. `former state owner`, without a type, drops the
value.

Three pieces of advice:

- *Stop a canister before you upgrade it*, or before you load a snapshot (`icp canister stop`). It then
  finishes the calls that are open. Otherwise their responses come to a version that does not know them: they
  are ignored, and the code after the `await` never runs.
- For a map whose keys come from callers, use `Std.TreeMap`. Callers can choose keys that make a `Std.HashMap`
  slow.
- State that is too large to save in one go belongs into [stable memory](#a-lot-of-data).

## Errors

There are three ways to say no, and they differ in what remains of the changes that the method has made.

```lean
state balances : Std.TreeMap Principal Nat := {}

inductive WithdrawError where
  | InsufficientFunds (balance : Nat)
  | NotPositive
  deriving CandidType

/-- `throw` of an error of your own is an answer, `variant { Err = … }`. It undoes nothing: check first, then change. -/
@[update] def withdraw (amount : Nat) : ExceptT WithdrawError Update Nat := do
  let user ← caller
  let balance := (← balances.get).getD user 0
  if amount = 0 then throw .NotPositive
  if balance < amount then throw (.InsufficientFunds balance)
  balances.modify (·.insert user (balance - amount))
  return balance - amount

/-- `fail` undoes what the message execution has done, as if the call had never come. The caller gets the text. -/
@[update] def strict (amount : Nat) : Update Unit := do
  let user ← caller
  balances.modify fun b => b.insert user (b.getD user 0 - amount)
  if amount > 100 then fail "at most 100 at a time"

/-- `reject` also gives the caller an error with a text, but keeps the changes. -/
state refused : Nat := 0
@[update] def closed : Update Unit := do
  refused.modify (· + 1)
  reject "we are closed"
```

- Use the first for errors that a caller will want to handle, `fail` for those that should not happen.
- `fail` and errors of awaited calls can be caught with `try … catch`. *Catching an error undoes nothing*:
  what the code has changed before the error stays changed.
- `panic!`, an index out of bounds with `[i]!`, and running out of instructions end the message execution like
  `fail`, but cannot be caught.
- What is undone is the *message execution*, which begins after the last `await`. More on this in the next
  chapter.

## Calling other canisters

`import_candid` reads a `.did` file and makes Lean types and functions of it. The file has to be in the
directory of the Lean file. This one, the interface of a standard for tokens, is among the examples:
[icrc1.did](../examples/icrc1.did).

```lean
import_candid Token from "icrc1.did"

/-- What the caller has on a ledger with the standard ICRC-1. -/
@[update] def myBalance (ledger : Principal) : Update Nat := do
  let token : Token := ⟨ledger⟩
  await (token.icrc1_balance_of { owner := ← caller })
```

To have Lake notice when the file changes, declare it in `lakefile.toml`:

```toml
[[lean_lib]]
name = "Main"
needs = ["token"]

[[input_file]]
name = "token"
path = "icrc1.did"
text = true
```

`lake exe ic import icrc1.did` prints the code that this makes, if you want to see it or to have it in a file
instead. For a method or two, `remote` does without a description. It takes the types from the Lean type of
the function:

```lean
def balanceOf (ledger : Principal) : Token.Account → Call Nat := remote ledger "icrc1_balance_of"
```

A `Call` is a value, and making one does nothing. `await` makes the call, and the rest of the method runs when
the response is there. Several calls can be made at a time:

```lean
/-- Asks all ledgers at once. -/
@[update] def balances (ledgers : Array Principal) (account : Token.Account) : Update (Array Nat) :=
  awaitAll (ledgers.map (balanceOf · account))

@[update] def balanceAndFee (ledger : Principal) (account : Token.Account) : Update (Nat × Nat) :=
  both (await (balanceOf ledger account)) (await (Token.mk ledger).icrc1_fee)
```

`await` throws an error if the call fails. `tryAwait` gives an `Except CallError α`, to look at what happened.
`(someCall).withCycles n` sends cycles along. `send` makes a call and does not wait.

### What happens at an `await`

This is the part of the Internet Computer where most money has been lost, so it is worth knowing exactly ([all
the rules](https://docs.internetcomputer.org/references/message-execution-properties/)).

1. A method that awaits runs in several *message executions*: one up to the first `await`, one for each
   response. Each is atomic, and nothing else runs during it.
2. Between two of them the canister works on other messages. **What you have read of the state before an
   `await` may be out of date after it.** The same user may even call the same method again.
3. If a message execution fails, what it did is undone. **What was done before the last `await` is not.**
4. If a call fails, that does not mean in every case that the other canister did nothing. For
   `CallError.isClean` it is certain.

Here is a method that breaks rule 2, and one that heeds it.

```lean
state stock : Nat := 100

/-- WRONG: two calls at the same time can both see a stock of 1, and both sell it. -/
@[update] def buyWrong (ledger : Principal) (payment : Token.TransferArgs) : Update Unit := do
  if (← stock.get) = 0 then fail "sold out"
  let .ok _ ← await ((Token.mk ledger).icrc1_transfer payment) | fail "not paid"
  stock.modify (· - 1)

/-- Right: the item is reserved before the `await`, in the same message execution as the check, and given back if the
sale comes to nothing, whatever the reason. -/
@[update] def buy (ledger : Principal) (payment : Token.TransferArgs) : Update Unit := do
  if (← stock.get) = 0 then fail "sold out"
  stock.modify (· - 1)
  if let .ok (.ok _) ← tryAwait ((Token.mk ledger).icrc1_transfer payment) then return
  stock.modify (· + 1)
  reject "not paid"
```

(It ends with `reject` and not with `fail`, which would undo the giving back.)

To keep one caller out while an earlier call of theirs is still being worked on, take a lock:

```lean
transient state locks : Locks Principal := {}

@[update (guard := requireSigned)] def oneAtATime (ledger : Principal) : Update Nat := do
  locks.withLock (← caller) do
    await (balanceOf ledger { owner := ← canisterSelf })
```

The lock is given back when the code ends, also if it fails or traps after an `await`. So is anything in the
`finally` of `try … finally`.

A canister that waits for a response cannot be stopped, and so not be upgraded safely. A canister that never
answers can thus hold yours up. `(someCall).boundedWait` waits for five minutes at most. After that the error
`isUnknown`: the other canister may have done what it was asked for, or not. Use it for calls that only ask
for something, or that can be repeated without harm.

[Vault.lean](../examples/Vault.lean) puts this together: deposits and withdrawals of tokens on a ledger, in
which nobody's tokens get lost or doubled.

## Timers and other hooks

```lean
state news : Array String := #[]
state owner : Principal := default

/-- Runs when the canister is installed. Its parameters are what the canister has to be installed with. -/
@[canister_init] def setup (who : Principal) : Init Unit := owner.set who

/-- Every ten minutes, also after upgrades. -/
@[every minutes 10] def tidy : Async Unit := news.modify fun n => n.extract (n.size - 100)

/-- Once, in an hour. -/
@[update] def remind (text : String) : Update Unit := do
  let _ ← setTimer (hours 1) do news.modify (·.push text)

/-- Before an update call of a user is accepted, and before it costs the canister anything. One node decides, so this
is no protection: the method has to check for itself. -/
@[inspect_message] def accept : Inspect Bool := return (← caller) != .anonymous
```

An upgrade removes timers that were set with `setTimer` and `setInterval`. Set them again in a
`@[post_upgrade]` hook if they have to outlast it. `canister_init` does not run in an upgrade.

There are also `@[pre_upgrade]`, `@[heartbeat]` and `@[on_low_wasm_memory]`.

## What the system can do for you

The [management canister](https://docs.internetcomputer.org/references/ic-interface-spec/management-canister)
makes canisters, asks web servers, signs, and gives randomness. Its methods are functions in `IC.Management`:

```lean
import IC
import Lean.Data.Json
open IC Management

/-- Every node gets its own response, and they have to agree. So this leaves out what differs, such as dates in the headers. -/
@[query] def strip (args : HttpTransformArgs) : HttpRequestResult := { args.response with headers := #[] }

/-- The server answers `{"price": 12.5}`. -/
@[update] def price : Update Float := do
  let response ← await (httpRequest {
    url := "https://example.com/price.json"
    max_response_bytes := some 2000
    transform := some { function := ← methodRef% strip } })
  let some text := String.fromUTF8? response.body | fail "that is not text"
  match Lean.Json.parse text >>= (·.getObjVal? "price") >>= (·.getNum?) with
  | .ok price => return price.toFloat
  | .error e => fail s!"that is not a price: {e}"

/-- Nobody can know the result before the call, not even the nodes. -/
@[update] def dice : Update Nat := do
  let bytes ← await rawRand
  return bytes[0]!.toNat % 6 + 1

export_canister
```

The functions send the cycles that a request costs. What is left of them comes back. `Lean.Data.Json` is
Lean's own; `deriving Lean.FromJson, Lean.ToJson` works as well.

The Bitcoin methods of the management canister are deprecated. In their place there are the Bitcoin canisters,
`ghsi2-tqaaa-aaaan-aaaca-cai` and `g4xu7-jiaaa-aaaan-aaaaq-cai` for the test network: use `import_candid` with
their interface.

## Web pages

A canister can answer browsers. An HTTP gateway turns a request to `https://<canister id>.icp.net` into a call
of the query `http_request`, and if that asks for it, of the update `http_request_update`.
[Guestbook.lean](../examples/Guestbook.lean) is a site with a form, in one file. Its pages come from updates,
which all nodes of the subnet have agreed on. Queries are faster, but one node answers them, so gateways want
a certificate with the answer (`setCertifiedData` and `dataCertificate?`). This library does not have the hash
trees for that yet.

## A lot of data

What `state` holds is in the heap, which has 4 GiB (3 until the setting `wasm_memory_limit` is raised), and an
upgrade has to copy it. The old version writes each variable to stable memory as a Candid message, which it
first makes in the heap, and the new one reads it. The heap has room for that with about 600 MiB in byte arrays,
or with 13 million accounts in [Ledger.lean](../examples/Ledger.lean), and the 300 billion instructions of an
upgrade are enough for tens of millions of entries of a map. A canister with more goes on, but can no longer be
upgraded without losing its state. So what can grow without limit belongs into stable memory, which has 500 GiB
and stays where it is. It is divided into regions, which are byte arrays that grow:

```lean
def log : Region := region 0
state length : Nat := 0

@[update] def append (entry : ByteArray) : Update Unit := do
  let offset ← length.get
  log.write offset entry
  length.set (offset + entry.size)

@[query] def readLog (start size : Nat) : Query ByteArray := log.read start size
```

The regions are laid out as by `MemoryManager` of the Rust library `ic-stable-structures`, so a canister in
Rust can be upgraded to one in Lean and keep them. There are no maps in stable memory yet.

**A larger heap.** With 64-bit addresses a canister can have a heap of 18 GiB. That takes an option of the build,
and a setting of the canister, without which updates stop at 3 GiB. Both are in `icp.yaml`:

```yaml
    build:
      steps:
        - type: script
          commands:
            - lake exe ic build --wasm64
            - cp build/Main/main.wasm.gz "$ICP_WASM_OUTPUT_PATH"
    settings:
      wasm_memory_limit: 16gib
```

The code stays the same, and an upgrade can change a canister from one to the other. (To go back, also write
`wasm_memory_limit: 3gib`: `icp` does not change a setting that is missing in the file.) One message can touch
6 GiB of the heap, so an upgrade can copy at most about twice as much as before. So this is for work that needs
much memory, and for data that an upgrade does not copy, such as an index in `transient state` that is made
again from a region, by a timer in many steps: one message has too few instructions for gigabytes. Local
networks may still have the former limit, 6 GiB.

And instructions cost twice as many cycles, except in installations and upgrades. A transfer in
[Ledger.lean](../examples/Ledger.lean) costs 9 to 14 million cycles instead of 8 to 10, of which 6.2 are the
price of any message from a user.

## Proofs

The logic of a canister can be ordinary Lean functions, about which you can prove what matters. `state` keeps
their data, and methods apply them:

```lean
structure Auction where
  highest : Nat := 0
  bids : Nat := 0
  deriving CandidType

inductive BidError where
  | TooLow (highest : Nat)
  deriving CandidType

def Auction.bid (auction : Auction) (amount : Nat) : Except BidError Auction :=
  if amount ≤ auction.highest then .error (.TooLow auction.highest)
  else .ok { auction with highest := amount, bids := auction.bids + 1 }

/-- The highest bid only grows. -/
theorem Auction.bid_grows {a b : Auction} (h : a.bid amount = .ok b) : a.highest < b.highest := by
  unfold bid at h
  split at h
  · contradiction
  · cases h; simp; omega

state auction : Auction := {}

@[update] def bid (amount : Nat) : Update (Except BidError Unit) := do
  match (← auction.get).bid amount with
  | .ok new => auction.set new; return .ok ()
  | .error e => return .error e
```

A proof can also be a part of the state's type. In [Ledger.lean](../examples/Ledger.lean) a ledger whose
balances do not add up to its supply is not a value that the canister could have, so no method can produce
one. The proof is checked again when the state is read in an upgrade.

What a proof is about is the Lean code. The compiler, the runtime and the system are trusted;
[design.md](design.md#what-has-to-be-trusted) has the list.

## Tests

Functions without canister code can be tested where they stand, with `#guard` and `#eval`. For a canister as a
whole there is [PocketIC](https://github.com/dfinity/pocketic), a small Internet Computer in one program, with
libraries for JavaScript, Python and Rust. Install `build/Main/main.wasm.gz` in it, and call its methods.

The tests of this library do so from JavaScript; [examples.test.mjs](../tests/examples.test.mjs) tests the
examples. To run them:

```bash
npm ci --prefix tests
```

```bash
node tests/run.mjs
```

They need `pocket-ic` in the `PATH`, or its place in `POCKET_IC_BIN`; `nix develop` has it.

## Limits and costs

- An update has 40 billion instructions for each message execution, a query 5 billion, an upgrade 300 billion.
  `instructionCounter` tells how many were used.
- Loops can have any number of rounds, but recursion takes stack, of which there are 5 MiB. They are enough
  for about 100,000 levels of a simple function, and for 20,000 of one that can `await`. Some functions of the
  standard library recurse too, such as `List.sum`.
- An update costs 5 million cycles, 1.2 million more if a user sends it, and one for each instruction (two
  [with 64-bit addresses](#a-lot-of-data)). In small messages most of these are for memory: 80,000
  instructions for each block of 64 KiB that is touched, and in updates as many again for each that is
  changed. A query that does nothing takes half a million, a transfer in
  [Ledger.lean](../examples/Ledger.lean) two to four million.
- A GiB of memory costs 10 trillion cycles a year. The heap stays as large as it ever was until the next upgrade.
- A message can have 2 MiB; calls between canisters on the same subnet 10 MiB; the answer of a query 3 MiB.
- A message can have 10,000 values, and 16 more for each of its bytes. One that has more is refused, with the
  error "more values than the limit". After the first 10,000 values, what takes room in the heap without bytes
  counts for more: a `null` in an array for 15, and a record for 3 for each field of its structure, also for
  those that the sender leaves out, and for 14 more if it has no bytes. What is in the `state` has no such limit.
- So thousands of records with few bytes can be refused if their structure has many `Option`s: a record needs
  about a byte for every three fields, with those of the records in it. If you add many fields to a small
  structure, put them into a structure of their own, in one `Option` field.
- Lean allows 255 fields in a structure. `Bool`s and numbers of a fixed size do not count, but have to take less
  than 1 KiB, so there can be 127 `UInt64`. A type can have about 500 fields in all, with those of the structures
  in it, but without those in arrays and maps, and a method about 40 parameters. With more, the network can
  refuse the module, because one of its functions is too complex.
- A small canister takes 0.6 MiB (0.16 compressed), a ledger 1.1 MiB (0.24). Most of the first is Lean's
  runtime.
- An `Array` or `HashMap` in the state is changed in place if nobody else refers to it: `x.modify (·.push a)`
  does that, while `let a ← x.get; x.set (a.push b)` copies all of it.
- A `ByteArray` or `String` of 200 bytes or more takes 1 to 1.4 times its size in the heap. One that was put
  together with `++` has room for up to twice its content, and takes as much as one of that size.
- There is one thread, no files and no sockets, and `IO.sleep` traps. `IO.println` prints to the log.
- Every node has to compute the same, so `IO.rand` gives numbers that everybody can predict, and
  `IO.getRandomBytes` is an error. Use `rawRand`.
- A canister contains only the modules of which it uses something when it runs. So put macros and tactics,
  which `import Lean`, into modules of their own: Lean's compiler would not fit.

## When something is wrong

- *`lake exe ic build` says that Node.js could not be run.* It has to be in the `PATH`, in version 24 or
  newer.
- *The build stops with "No such file or directory" for a file that exists, on NixOS.* The compiler's programs
  need nix-ld (see [What you need](#what-you-need)).
- *The replica refuses the module, since a function has a complexity that exceeds the maximum.* A type has too
  many fields, or a method too many parameters (see [Limits and costs](#limits-and-costs)), or a function of
  yours is very long.
- *The replica refuses the module for another reason.* That should not happen, and is a bug of this library.
- *The canister traps.* The error has the message, and `icp canister logs` what the canister printed before.
- *An upgrade fails with "the old version has a variable …".* Then the canister still has its old version and
  all its data. The message says what to do; see [State and upgrades](#state-and-upgrades).
- *The canister traps with "stack overflow".* A function has called itself too often, one call within the
  other. Make it a loop.
- *A method needs too many instructions.* Print `← instructionCounter` at some places to see where they go.

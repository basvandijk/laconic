# Writing canisters in Lean

This guide is for those who know some Lean and have heard of the Internet Computer. It goes from an empty
directory to canisters that call others and keep money apart, with proofs where they help.
The [API reference](https://basvandijk.github.io/laconic/reference.html) lists all commands, types and
functions, and [the design](design.md) says how it all works inside.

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
- [Certified answers](#certified-answers)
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
its own. Everything is tested on Linux with an x86-64 processor. An earlier version of this library has also
passed all tests on macOS with Apple's, but they do not run there for every change. Lasm also supports Linux on
ARM64, macOS on x86-64, and Windows.

Nix is not needed. With Nix, `nix develop` in [the repository](https://github.com/basvandijk/laconic) gives a
shell with these programs and those for the [tests](#tests). On NixOS some of the compiler's programs, which
are downloaded, need [nix-ld](https://github.com/nix-community/nix-ld): `programs.nix-ld.enable = true;`.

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

[leanOptions]
relaxedAutoImplicit = false

[[require]]
name = "laconic"
git = "https://github.com/basvandijk/laconic"
rev = "main"

[[lean_lib]]
name = "Main"
```

With `relaxedAutoImplicit = false`, Lean reports a type that it does not know, such as a misspelled one.
Otherwise it takes the name for a variable.

Lake notes in `lake-manifest.json` which commit of the library it took, and stays with it until you run
`lake update`. For a copy of the library on your own disk, write `path = "../laconic"` instead of the lines
with `git` and `rev`.

`Main.lean`:

```lean
import IC
open IC (Query Update)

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

`open IC (Query Update)` lists the names that come from this library. The code in the other chapters has such
lists too. A file needs only one, with all the names that it uses. A plain `open IC` makes all names in `IC`
available. Commands such as `state`, attributes such as `@[query]` and functions that are called on a value,
such as `greeting.get`, need no `open`.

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

`lake build Main.lean:canister` compiles the same canister, and is done at once if nothing in it has changed. The
result is in `.lake/build/canister/Main`, and `lake query Main.lean:canister` prints where the module is.
`canister64` instead of `canister` makes one with [64-bit addresses](#a-larger-heap). For a second canister Lake
has to know its main file: add `roots = ["Main", "Ledger"]` below `name = "Main"` in `lakefile.toml`. Then
`lake build Main.lean:canister Ledger.lean:canister` compiles both, at the same time if there is enough memory,
and `lake build` checks `Ledger.lean` too. Other files that these import have to be in `roots` as well.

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
| `View α` | read variables of the canister, and nothing else, such as the time: for these too, and for [web pages](#web-pages) |
| `Write α` | also change it, but not wait for anything: for functions that are used in updates, timers and hooks |
| `Async α` | also call other canisters: for functions that are used in updates and timers |

`View` code can be used in `Read` code, that in `Write` code, that in `Async`, and that in `Update`. A query that tries
to change the state does not compile.

```lean
open IC (Principal Query Update Write caller requireController requireCycles)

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

`IC` also has what a canister can ask the system: `caller`, `canisterSelf`, `time` (in nanoseconds since 1970),
`cycleBalance`, `isController`, `environmentVariable?`, `print` for the canister's log, and more, all in
[Api.lean](../IC/Api.lean).

## Data

| Lean | Candid |
| --- | --- |
| `Nat`, `Int`, `UInt8` … `UInt64`, `Int8` … `Int64` | `nat`, `int`, `nat8` … `nat64`, `int8` … `int64` |
| `Float`, `Float32`, `Bool`, `String` | `float64`, `float32`, `bool`, `text` |
| `Principal`, `ByteArray`, `Unit` | `principal`, `blob`, `null` |
| `Option α`, `Array α`, `List α` | `opt α`, `vec α`, `vec α` |
| `α × β × γ` | `record { α; β; γ }` |
| `Std.TreeMap κ α`, `Std.HashMap κ α`, `CertifiedMap κ α` | `vec record { κ; α }` |
| `Except ε α` | `variant { Ok : α; Err : ε }` |
| your structures and inductive types, with `deriving CandidType` | `record` and `variant` |
| `MethodRef .query (α → β)` | `func (α) -> (β) query` |

```lean
open IC (CandidType)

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
not a structure or an inductive type of its own there is `CandidType.via`, which represents it by another type.
It may refuse values, and then it says which ones it takes, as [Ledger.lean](../examples/Ledger.lean) does for
subaccounts of 32 bytes.

A structure that `extends` another one has it as a field, and not its fields: `structure Member extends Profile`
becomes a record with the field `toProfile`. With `extends profile : Profile` that field is called `profile`. If
the record is to have the fields of both side by side, write them all in `Member`.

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
open IC (Principal Query Update caller requireSigned)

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

If a variable is a map, `scores.get? player` reads one entry, and `scores.insert player 5` and `scores.erase player`
change one. [Web pages](#fast-pages) that show other entries then stay as they are.

The type of a variable needs a `CandidType` instance, since an upgrade saves the variable as a Candid value
and reads it again. A `transient state` does not.

**Upgrades.** A new version may have new variables, which begin with their initial values. The type of an old
one may change as a Candid type may: a structure can get a new `Option` field, a `Nat` can become an `Int`. (The field
is `none` then, whatever its default value is. For any other new field a default value is not enough here.) If the
new version cannot read a variable, or does not have it, the upgrade fails, and the canister goes on with the old
version. It fails as well if a value does not fit in an `Option`, which would be `none` in a message, or if some keys
of a map or a set are equal now. So nothing gets lost by mistake, except for fields that are not in the new type. To
remove or rename a variable, say so with `former state`. In this version of a canister `owner` has become `owners`:

```lean
open IC (Init Principal)

former state owner : Principal
state owners : Array Principal := #[]

@[post_upgrade] def migrate : Init Unit := do
  if let some principal ← owner.get? then owners.set #[principal]
```

In the version after that both lines about `owner` can go. `former state owner`, without a type, drops the
value.

The old version saves its variables in its `pre_upgrade` hook, after what the canister's own function `@[pre_upgrade]`
does. If this always traps, or the values are too large to be saved, no new version can be installed any more. What
helps then is a version with `former state x`, without a type, for every variable `x`, and an upgrade that skips the
hook. (If a `stable state` has the name `x` now, write `former "x" state old`, and remove the clause `from state`.)
All values are lost with that, but what is in [stable memory](#a-lot-of-data) stays. The version after that can have
the variables again. (Do not reinstall the canister: that erases stable memory as well. `icp` has no option to skip a
hook. The method `install_code` of the management canister has one: `skip_pre_upgrade`, in the mode `upgrade`. A
controller can call it with DFINITY's libraries `ic-utils` for Rust and `@icp-sdk/canisters` for JavaScript, and a
canister that controls this one with `IC.Management.installCode`.)

Three pieces of advice:

- *Stop a canister before you upgrade it*, and before you take or load a snapshot (`icp canister stop`). It
  then finishes the calls that are open. Otherwise the code after the `await` never runs: the responses come
  to a version that does not know them, or came before the snapshot was loaded. And an `@[every]` whose turn
  was not over when the snapshot was taken does not run again until an upgrade, even if it has no `await`.
- For a map whose keys come from callers, use `Std.TreeMap`. Callers can choose keys that make a `Std.HashMap`
  slow.
- What is too large to save in one go belongs in [stable memory](#a-lot-of-data), as `stable state`.

## Errors

There are three ways to say no, and they differ in what remains of the changes that the method has made.

```lean
open IC (CandidType Principal Update caller fail reject)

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

`import_candid` reads a `.did` file and makes Lean types and functions of it. The file is found relative to the
directory of the Lean file. This one, the interface of a standard for tokens, is among the examples:
[icrc1.did](../examples/icrc1.did).

```lean
open IC (Principal Update await caller)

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
open IC (Call Principal remote)

def balanceOf (ledger : Principal) : Token.Account → Call Nat := remote ledger "icrc1_balance_of"
```

A `Call` is a value, and making one does nothing. `await` makes the call, and the rest of the method runs when
the response is there. Several calls can be made at a time:

```lean
open IC (Principal Update await awaitAll both)

/-- Asks all ledgers at once. -/
@[update] def balances (ledgers : Array Principal) (account : Token.Account) : Update (Array Nat) :=
  awaitAll (ledgers.map (balanceOf · account))

@[update] def balanceAndFee (ledger : Principal) (account : Token.Account) : Update (Nat × Nat) :=
  both (await (balanceOf ledger account)) (await (Token.mk ledger).icrc1_fee)
```

`await` throws an error if the call fails. `tryAwait` gives an `Except CallError α`, to look at what happened.
`(someCall).withCycles n` sends cycles along. `(someCall).send` makes the call and does not wait.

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
open IC (Principal Update await fail reject tryAwait)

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
open IC (Locks Principal Update await caller canisterSelf requireSigned)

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
open IC (Async Init Inspect Principal Update caller hours minutes setTimer)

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
`@[post_upgrade]` hook if they have to outlast it. `canister_init` does not run in an upgrade. `@[inspect_message]` is not
asked about the requests of browsers, which come without a signature, for everybody (see [Web pages](#web-pages)).

There are also `@[pre_upgrade]`, `@[heartbeat]` and `@[on_low_wasm_memory]`.

## What the system can do for you

The [management canister](https://docs.internetcomputer.org/references/ic-interface-spec/management-canister)
makes canisters, asks web servers, signs, and gives randomness. Its methods are functions in `IC.Management`:

```lean
import IC
import Lean.Data.Json
open IC (Update await fail)
open IC.Management (HttpRequestResult HttpTransformArgs httpRequest rawRand)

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

[Signatures](#signatures) has a canister that signs, and a test that checks what it has signed.

The Bitcoin methods of the management canister are deprecated. In their place there are the Bitcoin canisters,
`ghsi2-tqaaa-aaaan-aaaca-cai` and `g4xu7-jiaaa-aaaan-aaaaq-cai` for the test network: use `import_candid` with
their interface.

A canister can contain the module of another one, and install it in the canisters that it makes. Give each of the
two a library of its own in `lakefile.toml`, and add `needs = ["+Child:canister"]` to that of the first. Then Lake
compiles the canister `Child.lean` before `Main.lean`, also in an editor, so `Main.lean` can read the module while
Lean compiles it, and give the bytes to `installCode`:

```lean
/-- The module of `Child.lean` -/
def childModule : ByteArray := include_bytes ".lake/build/canister/Child/main.wasm.gz"
```

## Certified answers

One node answers a query, and it could lie. A client that has to trust the answer can call the query as an
update: then all nodes work it out, which takes a second or two. Or the answer comes with a proof:

```lean
open IC (Certified CertifiedMap Principal Query Update caller certified fail)

/-- The name of every user who has set one. -/
certified state names : CertifiedMap Principal String := {}

@[update] def setName (name : String) : Update Unit := do
  if name.length > 100 then fail "too long"
  names.modify (·.insert (← caller) name)

@[query] def nameOf (user : Principal) : Query (Certified (Option String)) := certified (names.at user)
```

A `certified state` is a variable like any other `state`. But the canister also keeps a *hash tree* of what is
in such variables, and gives the subnet the hash at its root, which the subnet signs. This happens at the
installation, after each change, and after an upgrade. A `CertifiedMap` has the hash tree of its entries in
it. It is used like a `Std.TreeMap`, though it has fewer functions: `insert`, `erase`, `alter`, `modify`,
`m[k]?`, `getD`, `contains`, `size`, `isEmpty`, `foldl`, `toList`, `ofList`, `range`, and `for`.

`names.at user` is what the map has at a key, and `certified` makes a record of three things:

- the `value`,
- the `certificate`, with the subnet's signature, the root hash and the time,
- the `witness`: the part of the hash tree that leads to the value, with hashes in place of all other parts.
  If there is no value, it shows the labels on both sides of the place where it would be.

There is a certificate only if a user calls the method as a query, for which `icp canister call` has
`--query`. In a composite query it is there until the first `await`. Without one `certified` fails, and
`certified?` gives `none`.

If a method fails or traps after an `await`, what its `finally` changes in a `certified state` is certified a
moment later, because the system does not allow it at that point. Until then `certified` still proves the old
value, while `names.get` already gives the new one.

What is certified is public, even if a query gives callers only what is theirs: a proof that there is no value
has the hashes of the values beside that place, and a number or a short text can be found from its hash by
trying.

In an upgrade a `state` can become a `certified state`, and a `Std.TreeMap` or `Std.HashMap` in it a
`CertifiedMap`. But give the certified answer a method of its own. A client that still expects an `opt` reads
`null` from a `Certified`, and `implements` does not notice.

### The client's part

The proof is worth nothing if the client does not check it. This does, with `@icp-sdk/core` 6.1.4 or later.
(Earlier versions can be deceived. A client in another language has to refuse a witness with a hash that does
not have 32 bytes.)

```js
import { Cbor, Certificate, LookupPathStatus, LookupSubtreeStatus, NodeType, flatten_forks, lookup_path, lookup_subtree,
  reconstruct } from '@icp-sdk/core/agent';

/** The hash tree in an answer. Throws if it is not what the canister has certified in the last five minutes. */
export async function verify({ certificate, witness }, { canisterId, rootKey }) {
  // Copies, since the library reads a `Buffer` of Node wrongly.
  [certificate, witness] = [new Uint8Array(certificate), new Uint8Array(witness)];
  const signed = await Certificate.create({ certificate, rootKey, principal: { canisterId } });
  const rootHash = signed.lookup_path(['canister', canisterId.toUint8Array(), 'certified_data']);
  const tree = Cbor.decode(witness);
  if (rootHash.status !== LookupPathStatus.Found || compare(await reconstruct(tree), rootHash.value) !== 0)
    throw new Error('the answer does not belong to the certificate');
  return tree;
}

/** The bytes at a path of labels, or `undefined` if there is nothing. Throws if the tree does not show which. */
export function lookup(tree, path) {
  const result = lookup_path(path.map(label), tree);
  if (result.status === LookupPathStatus.Found) return result.value;
  if (result.status === LookupPathStatus.Absent) return undefined;
  throw new Error('the answer does not prove anything about this');
}

/** The bytes of a label. For other values a tree would seem to have nothing. */
const label = x => {
  if (typeof x === 'string') return new TextEncoder().encode(x);
  if (x instanceof Uint8Array) return x;
  throw new TypeError('a label has to be a text or a Uint8Array');
};

const compare = (a, b) => {
  for (let i = 0; i < a.length && i < b.length; i++) if (a[i] !== b[i]) return a[i] - b[i];
  return a.length - b.length;
};
```

```js
const tree = await verify(await canister.nameOf(user), { canisterId, rootKey: agent.rootKey });
const name = lookup(tree, ['names', user.toUint8Array()]); // The bytes of the text, or `undefined`.
```

Take the value from the tree, as here, or compare `value` with it: by itself `value` is only what the node
says. The path has the full name of the variable, which is `Shop.prices` for `prices` in the namespace `Shop`,
and then the keys. If the path is wrong, `lookup` gives `undefined` as well.

`agent.rootKey` is the key of the Internet Computer, which the library contains, unless the agent was told to
fetch it (`shouldFetchRootKey`, `fetchRootKey`). Do that only with a local network: a node that also sends the
key can prove anything.

An answer can be up to five minutes old, and the node chooses which one it shows. Parts of a list that you ask
for one after another can come from different moments, and an entry that has moved may be in none of them.
Where that matters, put a certified number of changes into each answer, like `changes` below, and compare, or
call an ordinary query as an update.

`verifyCertification` in version 4 of DFINITY's package `@dfinity/certificate-verification` checks the same,
if it uses `@icp-sdk/core` 6.1.4 or later and gets `maxCertificateTimeOffsetMs: 300_000`. Without that it
accepts answers of any age.

For clients in Lean, this library has the same in [`IC.Agent.Certificate`](../IC/Agent/Certificate.lean):

```lean
import IC.Agent.Certificate
open IC (Certificate Principal)

/-- The name that the canister has certified for a user, or `none` if there is no name. `now` is in nanoseconds
since 1970. -/
def certifiedName (certificate witness rootKey : ByteArray) (canister user : Principal) (now : Nat) :
    Except String (Option String) := do
  let key ← Certificate.publicKey rootKey
  let tree ← Certificate.verifyWitness certificate witness key canister now
  tree.text? ["names", user]
```

A certificate or a witness that is not right is an error, and so is a tree that does not show what is at the
path. For the Internet Computer, `rootKey` is `Certificate.mainnetKey`. The time is `← IC.time` in a canister,
and in other programs, with `import Std.Time`, it is
`(← Std.Time.Timestamp.now).toNanosecondsSinceUnixEpoch.toInt.toNat`. How the program gets the answer is up to
you: this library has no agent for that yet. [Tests](#answers-with-a-proof) are clients too, and have a shorter
way to do this.

### What can be proved

- `x.at key` is an entry of a map, or `none`, which is proved as well.
- `x.range first last` has the entries from one key to another, with both of them, and a proof that there are
  no others. An answer can have 3 MiB, so do not let callers ask for more.
- `x.reveal` is all of a variable.
- `x.revealOnly part` is that as well, but the witness shows only a part: `part` makes the hash tree of the
  value, with `.pruned` hashes in place of the rest. Take care that the answer depends on nothing else.

What `certified` gets is a `Witnessed` value: code that can do nothing but read certified variables. The
witness shows all that it reads, except with `revealOnly`. (What the code makes of that is not proved.
`certified (return 5)` compiles too.) So an answer can be about several variables. If there is a map in a map,
`at` finds the inner one, of which nothing is shown until you ask for one of its entries:

```lean
open IC (Certified CertifiedMap Principal Query certified)

/-- For every token the balances of its owners. -/
certified state balances : CertifiedMap Principal (CertifiedMap Principal Nat) := {}
/-- How often a balance has changed. -/
certified state changes : Nat := 0

@[query] def balanceOf (token owner : Principal) : Query (Certified (Option Nat × Nat)) := certified do
  let some owners ← balances.at token | return (none, ← changes.reveal)
  return (← owners.at owner, ← changes.reveal)
```

The client finds the balance at `['balances', token, owner]`, both as bytes, and the number of changes at
`['changes']`. If there is no such token, the answer proves that. An error would prove nothing: any node can
make one up.

For a range the client goes through the labels itself:

```js
/** The labels from `first` to `last` below a path, and the tree below each. Throws if one could be left out. */
export function entriesBetween(tree, path, first, last) {
  const map = lookup_subtree(path.map(label), tree), entries = [];
  [first, last] = [label(first), label(last)];
  if (map.status === LookupSubtreeStatus.Absent || compare(first, last) > 0) return entries;
  if (map.status !== LookupSubtreeStatus.Found) throw new Error('the answer does not prove anything about this');
  let previous, hidden = false; // Is something left out since the previous label?
  const pass = next => {
    if (hidden && (!next || compare(next, first) > 0) && (!previous || compare(previous, last) < 0))
      throw new Error('something is left out');
    hidden = false;
  };
  for (const node of flatten_forks(map.value)) {
    if (node[0] !== NodeType.Labeled) { hidden = true; continue; }
    const [, key, subtree] = node;
    pass(key);
    if (compare(key, first) >= 0 && compare(key, last) <= 0) entries.push([key, subtree]);
    previous = key;
  }
  pass();
  return entries;
}
```

With it `entriesBetween(tree, ['names'], first, last).map(([user, name]) => [user, lookup(name, [])])` are the
users and their names, as bytes. In Lean, `tree.entries` gives the labels and the tree at each of them:

```lean
import IC.Agent.Certificate
open IC (HashTree Principal)

/-- The names of the users from `first` to `last`. If one could be left out, that is an error. -/
def certifiedNames (tree : HashTree) (first last : Principal) : Except String (List (Principal × String)) := do
  (← tree.entries ["names"] first last).mapM fun (user, name) => do
    let (some user, some name) := (Principal.ofBytes? user, ← name.text? []) | throw "that is no name of a user"
    return (user, name)
```

### Keys and values

The keys of a `CertifiedMap` are texts, byte arrays, principals, hashes, `UInt32` and `UInt64`. Their bytes
are the labels, a number's highest byte first. A type of your own needs a proof that different keys have
different labels: `instance : ToLabel UserId := .via UserId.number` finds it. For a key of two parts take a
map in a map.

If strangers can choose a key, limit its length. A long key, and others that begin like it, can make a proof
long, with up to nine levels for each byte, and some clients refuse more than 127. A principal that comes as
an argument is such a key as well, since any 29 bytes are one. If that matters, take the hash of the key.

Texts, byte arrays, principals and hashes are in the tree as their bytes, and `Nat`, `UInt32` and `UInt64` in
LEB128. For `none` and for an empty map there is nothing: clients cannot tell them from what was never there.
For a type of your own you say what clients find:

```lean
open IC (CandidType CertifiedMap Digest ToHashTree Update requireController)

structure Document where
  type : String
  contents : ByteArray
  sha256 : Digest
  deriving CandidType

/-- The hash of the contents, so that a proof does not have to contain them. -/
instance : ToHashTree Document := .fields fun d => [("type", .of d.type), ("sha256", .of d.sha256)]

certified state documents : CertifiedMap String Document := {}

@[update (guard := requireController)]
def addDocument (name type : String) (contents : ByteArray) : Update Unit := do
  documents.modify (·.insert name { type, contents, sha256 := .of contents })
```

- `.fields` has a label for each part. Here clients find the type at `['documents', name, 'type']`. That the
  contents of the answer belong to the hash they have to check themselves.
- `.via (·.sha256)` is one part only, or what a function gives. It adds no label: the hash would be at
  `['documents', name]`.
- `.candid` is the Candid message of the whole value, which `IDL.decode([Document], bytes)` reads.

If you make a tree yourself, its labels have to be in ascending order, each only once, and no side of a `fork`
may be `empty` or a `leaf`. Otherwise clients can take for absent what a node has only left out. `.fields` and
`HashTree.ofList` see to that.

```js
import { PipeArrayBuffer, lebDecode } from '@icp-sdk/core/candid';

/** The number in LEB128. */
export const number = bytes => lebDecode(new PipeArrayBuffer(Uint8Array.from(bytes)));
/** The label of a `UInt64`. */
export const label64 = n => {
  if (BigInt.asUintN(64, n) !== n) throw new RangeError('a `UInt64` is from 0 to 2^64 - 1');
  const bytes = new Uint8Array(8);
  new DataView(bytes.buffer).setBigUint64(0, n);
  return bytes;
};
```

In Lean, `tree.nat?` reads a number, and `tree.get?` gives the bytes of anything else, for example for
`IC.decodeCandid Document bytes`. There a label can be of any type that can be a key, but it has to be the type
of the map's keys: `tree.nat? ["scores", (7 : UInt64)]`. With another one, as with a wrong name, the result can
be `none`.

A structure can have a map in it. With `instance : ToHashTree Ledger := .via (·.balances)` the balance of a
user is `(ledger.view (·.balances)).at user`. So a variable can be certified whose type [has a proof in
it](#proofs), and `import IC.CertifiedMap.Laws` has the theorems about maps for that. In a map of such ledgers
`ledgers.at token` would show all balances of one. With `instance : CertifiedView.Entry Ledger (CertifiedView
Ledger) := .view` it shows nothing yet, like a map in a map.

The name of a variable is a part of what clients know. `certified "documents" state files : …` keeps the label
of a variable that has a new name, and gives a variable the label that a standard asks for.

### If you know Rust or Motoko

| Rust | Motoko | here |
| --- | --- | --- |
| `RbTree` in a `thread_local!` | `CertTree.newStore`, `CertTree.Ops` | `certified state names : CertifiedMap … := {}` |
| `insert`, `delete`, `modify` | `put`, `delete` | `names.modify (·.insert key value)`, `erase`, `alter` |
| `certified_data_set(&tree.root_hash())` in `init`, in `post_upgrade` and after each change | `setCertifiedData` | happens by itself |
| `witness(key)`, `nested_witness` | `reveal(path)` | `names.at key` |
| `value_range` | | `names.range first last` |
| `merge_hash_trees` | `reveals(paths)` | several of these in one `certified do` |
| `data_certificate()`, and your own record | `getCertificate`, `encodeWitness`, and your own record | `certified`, or `certified?` for your own record |
| `ic-http-certification`, `ic-asset-certification` | | happens by itself for [web pages](#fast-pages) |

Here the path begins with the name of the variable. If clients look for a key at the root of the tree, as
those of the official examples do, a canister can also do it as in Rust: with a `CertifiedMap` in an ordinary
`state`, and `setCertifiedData (← names.get).rootHash` in a `@[canister_init, post_upgrade]` function that is
called after each change too. A query gets its proof from `dataCertificate?` and `(names.witness key).toCbor`,
and `HashTree.ofList` joins several trees. [CertifiedByHand.lean](../tests/canisters/CertifiedByHand.lean) is
such a canister. It cannot have a `certified state` or web pages as well. If its `finally` changes the map after a trap,
the proofs do not fit until that is certified, a moment later.

## Web pages

A canister can answer browsers, at `https://<canister id>.icp.net`. A function becomes a page with `@[get]`, and takes what
a form sends with `@[post]`:

```lean
open IC (Update View)
open IC.Http (Response)

state entries : Array String := #[]

@[get "/"] def home : View Response := do
  return html!"<!DOCTYPE html>
<title>Guestbook</title>
<ul>{(← entries.get).map fun text => html!"<li>{text}</li>"}</ul>
<form method='post'><input name='text'> <button>Write</button></form>"

@[post "/"] def write (text : String) : Update Response := do
  entries.modify (·.push text)
  return .redirect "/"
```

`html!` is for HTML what `s!` is for texts, and a text in it stays a text (see [HTML](#html)).
[Guestbook.lean](../examples/Guestbook.lean) is such a site in one file.

An HTTP gateway turns the requests of browsers into calls of `http_request`, a query, and if that asks for it, of
`http_request_update`. `export_canister` makes both methods of the functions with these attributes. A canister can also
have them as methods of its own, but not both kinds together.

**What a page depends on** is in its type:

| Type | It depends on |
| --- | --- |
| `Response` | its address |
| `View Response` | and the canister's variables |
| `Update Response` | and whatever else an update call can find out or do, such as the time |

`View` code reads the state, and can find out nothing else, except for `canisterSelf`. So a page with this type changes only
if a variable does. Functions that help such a page have the type `View` too, and other code can use them as well. What
reads a variable, such as `entries.get`, is `View` code.

Pages of the first two types come from queries, which are [fast](#fast-pages). Those of the third come from update calls, which
take a second or two.

### Addresses

The parameters of the function are in the path, or behind the `?`:

```lean
open IC (Update View)
open IC.Http (FromText Html Response)

state profiles : Std.TreeMap String String := {}

inductive Language where
  | english | german

instance : ToString Language := ⟨fun | .english => "en" | .german => "de"⟩
instance : FromText Language := ⟨fun | "en" => some .english | "de" => some .german | _ => none⟩

/-- `/en/hello` and `/de/hello` -/
@[get "/{language}/hello"] def hello (language : Language) : Response := match language with
  | .english => html!"Hello! <a href='/{Language.german}/hello'>Deutsch</a>"
  | .german => html!"Hallo! <a href='/{Language.english}/hello'>English</a>"

/-- `/users/Ada` -/
@[get "/users/{name}"] def profile (name : String) : View (Option Response) := do
  let some text ← profiles.get? name | return none
  return some html!"<h1>{name}</h1><p>{text}</p>"

/-- `/search?word=canister&page=2` -/
@[get "/search"] def search (word : String) (page : Option Nat) : View Response := do
  let found := (← profiles.get).toArray.filter fun (_, text) => text.contains word
  let start := 10 * (page.getD 1 - 1)
  let links := (found.extract start (start + 10)).map fun (name, _) => html!"<li><a href='/users/{name}'>{name}</a></li>"
  return html!"<h1>Who writes about {word}?</h1><ol start='{start + 1}'>{links}</ol>"

@[post "/users/{name}"] def describe (name text : String) : Update Response := do
  profiles.insert name text
  return .redirect url!"/users/{name}"

@[get "/style.css"] def style : Response := .text "h1 { color: teal }" (type := "text/css")

/-- For all addresses that have no page. -/
@[get "/*"] def missing : Response := .html html!"<h1>There is nothing here.</h1>" (status := 404)
```

- A parameter is a `String`, a `Nat`, an `Int`, a `Bool` or a `Principal`, or it has a type of yours with an instance of
  `FromText`, such as `Language` above. Links write its values with `ToString`. An `Option` is `none` if the parameter is
  missing, or if the field of the form was left empty. A `Bool` is for a checkbox.
- If the answer is `none`, there is nothing at this address. Then the page for `/*` is shown, or a plain text if there is
  none, or if the function has the type `Update`. A value in the path that is not possible is as if there were nothing.
- If a value behind the `?` or in a form is missing or not possible, the browser gets a message, with the status 400.
- `/users/me` comes before `/users/{name}`, whatever their order in the file is. `/docs/*` is for `/docs` and for all
  addresses below it that have no page of their own.

**Links are checked.** `export_canister` compares the addresses in `html!`, in `url!` and in `.redirect "…"` with the pages, and
the fields of a form with the parameters of the function that takes it. Lean warns of a link to a page that is not there, of a
field that no function reads, and of one that is missing, though not in `url!`, to which code can add something. Let addresses
begin with `/`: others, such as `edit` or `../`, are not checked. A page for `/*` counts as the page of every address if its code
does not have the status 404, or if it takes the `Request`. `set_option linter.pages false` turns these warnings off.

### Forms, and who sends them

The fields of a form are the parameters of its function that are not in the path. For scripts there are also `@[put]`,
`@[patch]` and `@[delete]`. All these have the type `Update Response`. After a form, `.redirect "/"` sends the browser to another
page. Reloading that one does not send the form again.

A function that needs more has a parameter of the type `Request`. `request.json? NewTodo` reads JSON, `request.form` has all
fields, also several with the same name, such as the boxes of a group, and `request.body` has the bytes of a file that a script
sends. `request.url` is the address, and `request.header? "cookie"` a header. Without such a parameter, a function takes nothing
but the fields of a form. So a form with `enctype='multipart/form-data'`, in which browsers send files, gets a message with the
status 415.

The requests of browsers have no identity: `caller` is the anonymous user. And no `@[inspect_message]` is asked about them. So
everybody can send everything to a `@[post]` function, also without your form, and it has to check what it gets.

### Answers

`html!"…"` can stand where a `Response` is expected. The others are

| | |
| --- | --- |
| `.html html!"…" (status := 404)` | HTML with another status |
| `.text "…"`, `.text css (type := "text/css")` | a text |
| `.json (← todos.get)` | a value of any type that has an instance of `Lean.ToJson` |
| `.file "image/png" (include_bytes "logo.png")` | bytes, here those that the file has when Lean compiles the canister |
| `.redirect url!"/users/{name}"` | another address, to which the browser goes |
| `(html!"…" : Response).header "x-frame-options" "DENY"` | the same response with one more header |

Browsers and gateways can keep a page for a while. So if a page depends on more than its address, the library adds the header
`cache-control: no-cache`, which makes them ask for it each time. A header `cache-control` of your own stays.

Lake notices that `logo.png` has changed if `lakefile.toml` declares it, as with [the interface of another
canister](#calling-other-canisters). Otherwise the canister keeps the old picture until its file is compiled again.

An answer has at most 2 MiB, with its headers, or 3 MiB if the page has the type `Response` and no parameters. A site with many
files is better in DFINITY's asset canister, which also compresses them.

### Fast pages

One node answers a query, so gateways want a proof with the answer. It has the same parts as that of [other
answers](#certified-answers), but there is nothing to write for it: the library makes proofs for all pages of the types
`Response` and `View Response`. A message that changes a variable takes the proof away from each page that shows it, and until
such a page has the next one, its visitors get it from an update call.

| A page | gets a proof |
| --- | --- |
| without parameters | right after an installation, an upgrade or a change of what it shows |
| to which a form leads, with an address that begins with `/` | right after the form |
| of another kind, such as `/users/Ada` | when somebody asks for it. This visitor waits for the update call, and those who come later do not |

A page for `/docs/*` is one without parameters only if no page with a parameter can answer there, such as `/docs/{name}` or
`/{name}`. Otherwise each address below `/docs` gets a proof of its own, when somebody asks for it.

- **What a page shows** is what its code has read. If it reads a whole map, as in `(← profiles.get).toArray`, each change of
  the map counts. If it reads an entry, as in `← profiles.get? name`, only a change of this entry does, or one of the whole
  map, such as `profiles.modify (·.erase name)`. The keys have to be texts, numbers or principals for that, or those of a
  `StableMap`. In a map with other keys an entry counts as the whole map, unless their type has the instances `Hashable` and
  `Std.LawfulEqOrd` (`LawfulBEq` for a `Std.HashMap`). A part of a stable map, such as `notes.under user`, counts as the whole
  map too, and so do `size`, `minEntry?` and `maxEntry?`.
- **No page can stop a method.** Pages are made again in a message of their own, which comes right after the one with the
  change. If the code of a page fails, its visitors get the status 503 and the message of the error. The change stays, and the
  other pages get their proofs. But if you lower the setting `wasm_memory_limit`, leave room for your pages: the system does not
  stop this message at the limit, and refuses all later ones.
- **A change costs more, and a visit of a page with a proof nothing.** A new entry in the guestbook costs about 22 million
  cycles, instead of 8 million if no page shows it. Changes in the same round share this. If a change takes the proofs of many
  other pages away, each can cost half a million more. A visit that takes an update call costs 10 to 12 million, also if there is
  nothing at the address.
- **Some pages are never fast**: those whose code takes more than 3 billion instructions, those whose path has more than 32
  parts, and those where the path, or what comes after the `?`, has more than 1,024 bytes. And after a change, a page without
  parameters waits for a visitor as well if its code takes more than 100 million instructions, or if other pages have taken a
  billion just before it.

The canister never has a proof of an old page. But a query asks one node, and that can be a moment behind the others. So after a
form, a browser can show the old page until it is loaded again. And a dishonest node can show one that is up to five minutes
old, as with all [certified answers](#certified-answers).

In a [test](#tests), `(← browser.get "/").header? "ic-certificate"` is there if the page came with a proof.

### HTML

Each `{…}` in `html!` is a value, and so it is in `url!`, which writes only an address.

```lean
open IC.Http (Html)

structure Friend where
  name : String
  greeting : String
  visits : Nat
  isNew : Bool

def card (f : Friend) : Html :=
  html!"<li title='{f.greeting}'><a href='/users/{f.name}'>{f.name}</a> ({f.visits} visits)
    <input type='checkbox' checked='{f.isNew}'></li>"

def page (friends : Array Friend) : Html := html!"<!DOCTYPE html>
<html lang='en'>
<title>Friends</title>
<style>li { margin: 1em }</style>
<ul>{friends.map card}</ul>
</html>
"
```

**A text stays a text.** If somebody is called `<script>`, this name is on the page, and no script runs. What is
written for a value depends on its place:

| Place | What the value may be |
| --- | --- |
| between tags | everything that can be written as a text, such as numbers and principals. A piece of `Html` stays as it is. Of a list, an array or an `Option` all elements are written |
| in the quotes of an attribute | the same without `Html`. The elements of a list or an array have a space between them, as in `class='{classes}'` |
| in an address, such as that of a link or a form | the same. It is encoded so that whoever answers gets just this text, also if it contains a `/` or a `?` |
| the whole address | a text that is an address already. It stays if it has no scheme, or `http`, `https`, `mailto` or `tel`, or if it is a picture (`data:image/png;base64,…`), but not one in SVG, which can contain scripts. Any other becomes `about:invalid`, since a browser could take it for a script |
| in `checked`, `selected`, `disabled` and the like | a `Bool`, which says whether the attribute is there |

In all other places it is an error of the compiler, which says what to do instead. In `onclick`, in `style` and behind
`javascript:`, a text could do more than be shown, and so it could without quotes. Who chooses the whole address of a
script or a style sheet chooses what runs in the page, so such an address has to begin with text. Between `<style>`
and `</style>` braces are just braces, and in a `<script>` too. A script can read a value from an attribute, such as
`data-name='{name}'`. Elsewhere `\{` is a brace.

`Html.time` shows a moment: `2026-12-31 14:05 UTC`, in a `<time>` from which a script can read it, for example to write "3
minutes ago" in its place. `Html.raw` makes HTML of a text as it is. Never do that with a text that comes from somebody else.

**Addresses.** In a path of your canister a value is encoded twice, since gateways decode a path before they divide it at each
`/`. Other sites decode it once. So write the name of another site as text, as in `https://example.org/users/{name}`. An
address that begins with a value, such as `{site}/users/{name}`, counts as one of your canister. A script in a page has to
encode a value twice too: `encodeURIComponent(encodeURIComponent(name).replaceAll('.', '%2E')) || '%25'`.

## A lot of data

What `state` holds is in the heap, which has 4 GiB (3 until the setting `wasm_memory_limit` is raised), and an
upgrade has to copy it. The old version writes each variable to stable memory as a Candid message, which it
first makes in the heap, and the new one reads it. The heap has room for that with about 600 MiB in byte arrays,
or with 13 million accounts in [Ledger.lean](../examples/Ledger.lean), and the 300 billion instructions of an
upgrade are enough for tens of millions of entries of a map (of a `CertifiedMap` for five million, since all
hashes are made again). A canister with more goes on, but can no longer be upgraded. So what can grow without
limit belongs in stable memory, which is larger, and stays where it is.

`stable state` declares a map, a set or an array there:

```lean
open IC (CandidType Principal Query StableMap Time Update caller requireSigned time)

structure Note where
  time : Time
  text : String
  deriving CandidType

/-- The notes of all users, each under its author and a number. -/
stable state notes : StableMap (Principal × Nat) Note

@[update (guard := requireSigned)] def write (text : String) : Update Nat := do
  let number := match ← (notes.under (← caller)).reverse.keys.first? with
    | some (_, last) => last + 1
    | none => 0
  notes.insert (← caller, number) { time := ← time, text }
  return number

/-- The last twenty notes of a user, the newest first. -/
@[query] def latest (user : Principal) : Query (Array Note) := do
  return (← (notes.under user).reverse.take 20).map (·.2)
```

An entry is read when it is asked for, and written at once. So a message pays only for the entries that it uses,
and an upgrade takes no longer if there are more of them. If a message traps, what it did here is undone, as in
the heap. (In Motoko the word `stable` once said that a variable survives upgrades. Here every `state` does.)

| | `state` | `stable state` |
| --- | --- | --- |
| has room for | 4 GiB in all, but an upgrade can copy much less (see above) | 252 GiB in all, together with the [regions](#regions) |
| has the type | any with a `CandidType` instance | `StableMap κ α`, `StableSet κ` or `StableArray α` |
| is in an upgrade | copied | left where it is |
| costs a message that looks up one of 100,000 accounts | 1.1 million instructions | 0.2 million |
| costs a loop through all of them, for each | 1,900 instructions | 11,000 |
| can be [certified](#certified-answers) | yes | no, but [web pages](#fast-pages) that show it are |
| can have proofs about | the whole value | each entry |

So large maps of which a message needs a few entries belong in `stable state`. What is small, or mostly read as
a whole, is better off in `state`.

Each map, set or array is declared by itself. No value in a `state` or in another map can contain one, and no function
can make one, though it can have one as a parameter. So there is no map for each user, but one with the user in its
keys, as above.

**Maps.** `size`, `isEmpty`, `contains`, `get?`, `getD`, `minEntry?` and `maxEntry?` read, also in queries.
`insert`, `erase`, `modify`, `alter` and `clear` change the map. All of them are actions, so what is
`(← scores.get)[k]?` for a `state` is `← scores.get? k` here.

**Parts.** `notes[a...b]` are the entries from the key `a` to before `b`, and Lean's other ranges work too.
`notes.under user` are those whose keys begin with `user`. This can be the first component or field of the keys, or a
tuple of the first few. If the keys are texts, `startingWith` is for those that begin with another one. (If the text
is the first component of a tuple, take a range: for words with a number, `index[("lea", 0)...("leb", 0)]` has all
that begin with `lea`.) `reverse` gives the other order, and `keys` leaves the values out. A part has `toArray`, `take
n`, `first?`, `count`, `isEmpty` and `clear`, and parts of its own: `(notes.under user)[(user, 7)<...*]` are the notes
of a user after the number 7.

**Loops** go through a map or a part of it. They may change it, and may wait for other canisters: each step takes
the next entry that there is at that moment. What `map`, `filter` and `foldl` do for an array, a loop does here,
without having all entries in the heap.

```lean
open IC (Time Update requireController)

@[update (guard := requireController)] def removeBefore (limit : Time) : Update Unit := do
  for (key, note) in notes do
    if note.time < limit then notes.erase key
```

**Sets and arrays.** A `StableSet κ` is a map without values, with `min?` and `max?`. A `StableArray α` is one whose
keys are 0, 1, 2 and so on. It grows and shrinks only at its end, with `push` and `pop`, and `clear` empties it.
`a.get? i` and `a.back?` read an element, and `a.set i x` and `a.modify i f` change one. `a[i...j]` is a part, which
has the elements without their numbers, and all of the above except for `keys`, `clear` and parts of its own.
`a.reverse.take 10` are the last ten elements, the last one first.

**Keys** are whole numbers, `Bool`s, characters, texts, byte arrays, principals, hashes (`Digest`), tuples, `Option`s,
and your own types with `deriving StableKey`. They can have 8 KiB, and to look for a longer one finds nothing. The map
is in the order of its keys: texts by their characters, tuples and structures by the first component, then by the
second. `Down α` is in the opposite order, so a set of `Down Nat × String` begins with the highest number, which is
the `value` of the `Down`. **Values** have any type with a `CandidType` instance.

Give ids types of their own, such as `structure UserId where id : Nat`. Then Lean does not take one for another, and
an upgrade notices if two of them have changed places in a key. It cannot tell the two numbers of a `Nat × Nat` apart,
nor two ids whose instances make numbers of them with `StableKey.via`.

### When a type changes

An upgrade compares the types of the values, and leaves the values as they are. An old one is converted when it
is read. For that, a type may get

- a new field that is an `Option` or, in a structure, has a default value, which the old values have from then on (but
  not one that depends on other fields, or that a tactic makes: then the upgrade fails, also for an `Option`);
- a new case, if it is an inductive type, and new arguments that are `Option`s, without a default value other than
  `none`, for a case that has none, or whose arguments have names;
- an `Int` for a `Nat`, or an `Option α` for an `α` that is no `Option` itself.

If something would get lost, or it is not clear what to do, the upgrade fails. The message names the field, and the
old version goes on with all its data. So a field cannot just disappear, as it can from a `state`. Give one that you
do not need any more the type `Reserved`, as in `note : Reserved := .mk`. The version after that can leave it out. (If
the field is in the keys of a map that is a part of a value, or in the elements of a set, two of them could be equal
without it, so this needs a clause, as below.) Do not give its name to another field later. As long as there are
values from before, such an upgrade fails until there is a clause for them. Or it brings the old contents back: if the
type is the one of an earlier version and nothing has been written since, or if the canister has skipped the version
with `Reserved`. And if an earlier version is installed again, it takes the new contents for its own.

What the field held stays in stable memory until the value is written again, and even longer: bytes that are not
needed any more are not wiped. Like those of an entry that `erase` has removed, they are there, and in snapshots, until
others take their place.

For every other change, say how to make a new value of an old one:

```lean
open IC (CandidType Principal StableMap Update requireController)

structure Account where
  balance : Nat
  limit : Nat := 1000
  deriving CandidType

/-- In the first version, the values were the balances. -/
stable state accounts : StableMap Principal Account
  from (old : Nat) => { balance := old, limit := 1000 }

@[update (guard := requireController)] def writeAgain : Update Unit := do
  for (owner, account) in accounts do accounts.insert owner account
```

The clause is for values that had exactly the type `Nat`, and there can be several, for several earlier versions. (If
no version of the canister had this type, the log says so.) It runs each time that an old value is read. So let it set
all fields: for one that it leaves out, the default value of the running version counts, which can be another one
later. Without a clause that is not so. If a field came with a wrong default value, another one in the next version
changes nothing for the old values, except in a canister that skips the version with the wrong one. What helps in all
of them is a clause for the type without the field. (It is not for values that have been written since. These have the
wrong value in them.)

A structure that has changed is needed twice, as it is and as it was. What the old one is called now makes no
difference, but its fields do, with their types, default values and proofs. (A structure that extends another one has
a field for it that is called after it, such as `toBase` for `extends Base`. If the old one extends `Base'`, write
`extends toBase : Base'`.) A proof is known by the text of what it proves. So the functions and types in it have to
keep their names, while a constant counts by its value. (If that has changed, the copy of the old type needs a constant
with the old value, such as `def oldLimit := 100`, and not the number itself, which is another text. The namespace of a
type does not count, since the copy of an old type is usually in another one.) If such a function gets another
definition, or if such a type loses a field, the upgrade does not notice, and a value that does not fit any more is an
error when it is read. So give the function or the type another name then. If a proof cannot be written any more, for
instance because the next version of Lean does not have a function in it, upgrade to a version without this proof first.

A new proof in a structure needs a clause as well, since nobody has checked the old values for it. So does an array
that becomes a map or a set, since it could have a key twice.

In values, the names of fields and cases count, but not those of types. So an upgrade does not notice if `amount :
Cents` has become `amount : Dollars`, or if the parts of a `UserId × PostId` have changed places. Take a structure
instead of such a tuple, and give a field that means something else now another name.

A type has to mean the same whenever values have it. Say the balances were `Nat`s in dollars at first, then they
became structures, and now they are to be numbers of cents. Then they must not be `Nat`s again, not even with a
clause: the first version would take them for dollars if it is installed again. A structure with a field `cents` is
another type.

If a type comes back, the log says so. If that version has a clause for the type in between, let it write all values
again, as above, but only if it reads all of them as they should be: what it has no place for is lost then. As long as
values are left that had this type before, no later version can have a clause for it, since nothing would say whether
it is for these or for the new ones.

An upgrade does not notice either if the functions of a `CandidType.via` or a `StableKey.via` have become others: the
bytes stay, and mean something else. For values, let `CandidType.via` go through another type then, such as a structure
with one field, and write a clause. Keys need a new map. Nor does it notice if a `Std.TreeMap` in a value compares its
keys in another way. If two of them are equal then, this value cannot be read.

A clause has to stay until all of its values have been written again, in every canister that gets the new version. One
of these may skip versions, also because some of them were undone there. So write a clause for each type that the values
of a canister can still have, and not only for that of the version before. If the values mean something else now, there
has to be one for every earlier type, also if no value has it: a version with that type could be installed again, and
would take the new values for its own. (If some values have no clause, but there is one for a type that they could have
had in between, it is not clear whether they need one as well. In most cases, the upgrade fails then.)

A loop like the one above can write 800,000 accounts in one message. Without the clause an upgrade looks at the
beginning of all values, and fails if one is left that needs it. (It can read 8 GiB, in blocks of 4 KiB. So with more
than two million large values, or a hundred million small ones, the clause can never go.) Values that are not written
again take longer to read with each version that changes their type. So such a loop is useful without a clause as
well.

If a version was a mistake, the one before it can be installed again. If the mistake was only about the types of
values, all of these are as they were, unless it has written some already. Then the upgrade fails, except if the old
version can read these too, and its own values have lost nothing. The way out is a third version whose type for the
values is another one again, with clauses for both. (One more field is enough, such as `extra : Reserved := .mk`.) If
only a clause was wrong, correct it in the next version. That reads all values with the new clause, except for those
that have been written since. (To leave the clause out instead is refused, as long as there are values that it is for.)

If the mistake has added, moved or dropped variables, maps, sets or arrays, the earlier version does not find their
entries where they were. For one upgrade it needs a [`former state` or a `former stable
state`](#moving-renaming-and-dropping) for each one that the mistake has and it does not have, with its type, and a
`@[post_upgrade]` function that copies the entries back. (If the mistake has moved a `state x` to stable memory, the
earlier version has an `x` itself. Then this is `former stable "x" state moved : StableMap …`.) Without a type they are
dropped. What the mistake itself has dropped is only in a snapshot from before the upgrade, and that does not have what
came later.

Keys are not converted, since the map finds them by their bytes. Their type can get new cases after the others, but no
new fields, and what there is keeps its place. It can also lose a proof, and a text or a principal can become a byte
array. None of this can be undone, so it has to stay, also if it was a mistake. A field or a type can get another
name, unless a proof mentions it or another part of the key had that name until now. A case has to keep its name. If
it needs another one, let `StableKey.via` give the type the keys of one with the old names:

```lean
open IC (StableKey)

/-- The names of the first version. -/
inductive OldCurrency where
  | dollar
  | euro
  deriving StableKey

inductive Currency where
  | usd
  | eur

instance : StableKey Currency := .via
  (fun | .usd => OldCurrency.dollar | .eur => .euro)
  (fun | .dollar => some .usd | .euro => some .eur)
```

For other keys declare a new map, and copy.

### Moving, renaming and dropping

```lean
open IC (Init Principal StableArray StableMap)

/-- This was a `state`, which has become too large. The upgrade moves its entries. -/
stable state players : StableMap Principal Nat
  from state (old : Std.TreeMap Principal Nat)

/-- This had the name `messages`. -/
stable "messages" state posts : StableArray String

/-- These are the `points` of earlier versions, with other keys. -/
stable state scores : StableMap (String × Principal) Nat
former stable state points : StableMap Principal Nat

@[post_upgrade] def migrate : Init Unit := do
  for (player, n) in points do scores.insert ("chess", player) n
  points.clear
```

In the next version, the clause `from state` can go, and so can the last lines, from `former stable state` on. The
name in quotation marks has to stay. (If a declaration is in a `namespace`, that belongs to its name.)

If the variable gets another name as well, its old one is in quotation marks, as in `stable "ranking" state players :
…`. In the clause `from state`, write exactly the type that the variable had: a field that is missing there is lost,
and nothing tells you so. If the entries are to become others, a function follows, as in `from state (old : Array Nat)
=> old.map (· * 100)`. It runs once, in the upgrade, so a later version cannot correct it. If two entries had the same
key then, one of them would be lost, so the upgrade fails.

An upgrade fails if a `former stable state` still has entries at the end, because the next one would copy them
again, over newer ones. Without a type, `former stable state points` drops them all, and the log says how many there
were. The other maps, sets and arrays then use what it had in stable memory, which itself never gets smaller.

An upgrade has enough instructions to move or copy about eight million entries with five fields, or thirteen million
numbers as in this example. If there are more, let a version have both variables, copy the entries in many messages,
and drop the old variable in the version after that.

### Regions

Stable memory can also be used directly. It is divided into regions, `region 0` to `region 252`, which are byte arrays
that grow:

```lean
open IC (Query Region Update region)

def log : Region := region 0
state length : Nat := 0

@[update] def append (entry : ByteArray) : Update Unit := do
  let offset ← length.get
  log.write offset entry
  length.set (offset + entry.size)

@[query] def readLog (start size : Nat) : Query ByteArray := log.read start size
```

The regions are laid out as by `MemoryManager` of the Rust library `ic-stable-structures`, so a canister in Rust can
be upgraded to one in Lean and keep them, if its `MemoryManager` begins at page 0. But a `StableMap` cannot open a
`StableBTreeMap`. Only what is in regions stays: the first version in Lean with a `state` or a `stable state` takes
the pages behind the last region for it, whatever is in them. So a last version in Rust has to copy other data into a
region first. The library itself uses the regions 253 and 254. If the canister in Rust has something in one of these,
that version has to copy it to another one as well. A region never gets smaller, so then it writes the text `unused`
to the start of the old one.

### A larger heap

With 64-bit addresses a canister can have a heap of 18 GiB. That takes an option of the build, and a setting of
the canister, without which updates stop at 3 GiB. Both are in `icp.yaml`:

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
open IC (CandidType Update)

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
theorem Auction.bid_grows {a b : Auction} {amount : Nat} (h : a.bid amount = .ok b) :
    a.highest < b.highest := by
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
[the design](design.md#what-has-to-be-trusted) has the list.

## Tests

Functions without canister code can be tested where they stand, with `#guard` and `#eval`. For a canister as a
whole there is `lake test`. These are two tests of [the first canister](#a-first-canister), in the file
`Tests.lean`:

```lean
import IC.Test
open IC.Test (deploy upgrade)

import_canister Greeter from Main

test "it greets with the word that was set last" do
  let greeter ← deploy Greeter
  check (← greeter.greet "Lean") == "Hello, Lean!"
  greeter.setGreeting "Good day"
  check (← greeter.greet "Lean") == "Good day, Lean!"

test "an upgrade keeps the word" do
  let greeter ← deploy Greeter
  greeter.setGreeting "Good morning"
  upgrade greeter
  check (← greeter.greet "Lean") == "Good morning, Lean!"
```

In `lakefile.toml`, this line has to stand at the top, below the `name` of the project:

```toml
testDriver = "laconic/testRunner"
```

And the tests need a library of their own, at the end of the file:

```toml
[[lean_lib]]
name = "Tests"
needs = ["Main"]
```

`needs` names the library of the canister, so that Lake compiles the tests again if the canister's interface
has changed. Now `lake test` compiles the canister, unless it is up to date, and runs the tests:

```
✓ it greets with the word that was set last (212 ms)
✓ an upgrade keeps the word (240 ms)
2 tests, 2 passed, 0 failed, 1103 ms
```

If `greeting` were a `transient state`, the second one would fail, and say why:

```
✗ an upgrade keeps the word (233 ms)
  Tests.lean:16: check (← greeter.greet "Lean") == "Good morning, Lean!"
    left:  "Hello, Lean!"
    right: "Good morning, Lean!"
```

The canisters run in [PocketIC](https://github.com/dfinity/pocketic), a small Internet Computer in one program.
If there is none, `lake test` installs it first, in `~/.cache/laconic`. That is a download of 50 MB. It takes
your own if a `pocket-ic` of version 16 is in the `PATH`, or if `POCKET_IC_BIN` names one.

- Each test has an Internet Computer of its own. So no test depends on what another one has done.
- `import_canister` makes the type `Greeter` from the interface of `Main.lean`, with a function for each method,
  and with the interface's own types, as [`import_candid`](#calling-other-canisters) does. For a canister that
  is no part of the project it takes two files, whatever it is written in:
  `import_canister Ledger from "icrc1.did" "icrc1.wasm.gz"`.
- A call waits for its answer by itself, without `await`. The test fails if the call is rejected, for example
  because the method traps. It also fails if a call on a line of its own gets an `.error` as its answer.
  `discard <| …` drops the answer on purpose.
- `check` ends the test if something does not hold. It shows both sides of `==`, `<` and the like, or the
  answers in the condition, and the variables. `check x matches .ok _` compares with a pattern.

### Users, errors, and web servers

These tests are for two canisters from other chapters. The code of [Errors](#errors) is in the file `Bank.lean`,
with `import IC` before it and `export_canister` after it, and that of
[What the system can do for you](#what-the-system-can-do-for-you) is in `Shop.lean`. (For that, the library
`Main` needs `roots = ["Main", "Bank", "Shop"]`.)

```lean
open IC.Test (TestM as expectReject outcall submit user)

import_canister Bank from Bank
import_canister Shop from Shop

def alice := user "alice"

test "nobody can withdraw what they do not have" do
  let bank ← deploy Bank
  let answer ← as alice (bank.withdraw 5)
  check answer == .error (.InsufficientFunds (balance := 0))
  expectReject "at most 100" (as alice (bank.strict 101))

/-- Asks for the price, and is the web server that says it. -/
def Shop.priceFrom (shop : Shop) (response : String) : TestM Float := do
  let price ← submit shop.price
  (← outcall).answer response
  price.result

test "the price comes from a web server" do
  let shop ← deploy Shop
  check (← shop.priceFrom "{\"price\": 12.5}") == 12.5
  expectReject "that is not a price" (shop.priceFrom "{}")
```

A function for tests, such as `Shop.priceFrom`, gives a `TestM`. Since it is the web server, it cannot wait for
the answer to `shop.price`: it only submits the call, answers the request that the canister makes, and then asks
for the result.

| | |
| --- | --- |
| `let news ← deploy News alice` | makes a canister and installs its code, here with the argument `alice` |
| `upgrade news`, `upgradeTo NewNews news` | replaces the code by the same, or by that of another `import_canister`, and keeps the state |
| `as alice (…)`, `as alice do …` | alice makes these calls. All others are from the anonymous user, and canisters are installed and controlled by the `developer` |
| `expectReject "too long" (…)` | the call has to be rejected, with this in the text. `expectFailure` also takes an answer that is an `.error` |
| `let sent ← submit (…)`, `sent.result` | makes a call and does not wait, so that several can be open at the same time. As alice: `as alice do submit (…)` |
| `let request ← outcall` | the request that a canister makes to a web server. `request.answer` and `request.reject` answer it |
| `wait (days 1)` | lets time pass, and timers run. Without it the clock stands still, but for a nanosecond in each round |
| `let browser ← browse site`, `browser.get "/"` | a browser that shows the canister's [web pages](#web-pages). `browser.post "/" "text=Hello" "application/x-www-form-urlencoded"` sends a form |
| `logs news`, `cycles news` | what a canister has printed, with the messages of its traps, and how many cycles it has |

[`IC.Test.Basic`](../IC/Test/Basic.lean) has all of them, and `Principal`, `seconds`, `minutes`, `hours` and
`days` are in `IC.Test` as well. The functions of `IC.Management` that users can call are steps of a test too:
`as developer (Management.stopCanister { canister_id := news })`.

Two pieces of advice:

- *Write out what you expect.* A test can import the files of a canister, except for the main one, and use what
  is in them. But a mistake there is then in both: `check fee == 10_000` finds a wrong fee, and
  `check fee == Ledger.fee` does not.
- *Name the fields in a variant*, as in `.InsufficientFunds (balance := 0)`. If a field gets another name,
  clients that know the old one cannot read it any more. Then this test does not compile, but one with
  `.InsufficientFunds 0` would still pass.

Tests can also be in several files, in the folder `Tests`. What they share is in one that the others import,
also `import_canister`. `lake test -- upgrade` runs only the tests with this word in their name, or in the name
of their file, and `lake test -- --help` lists the options. With `WASM64=1` in the environment the canisters have
64-bit addresses.

### Answers with a proof

Clients of a canister with [certified answers](#certified-answers) trust what is proved, and not what the node
says. So a test should look at both. This one is for the first canister of that chapter, in a file `Names.lean`,
with `import IC` before it and `export_canister` after it. (So `roots` needs `"Names"` as well.) The test has a
file of its own too, `Tests/Names.lean`:

```lean
import IC.Test
import IC.Test.Certified
open IC.Test (as deploy user verify)

import_canister Names from Names

test "clients get a proof of a name, and of the lack of one" do
  let names ← deploy Names
  let (alice, bob) := (user "alice", user "bob")
  as alice (names.setName "Alice")
  for (who, name) in [(alice, some "Alice"), (bob, none)] do
    let answer ← names.nameOf who
    let tree ← verify names answer.certificate answer.witness
    check (← tree.text? ["names", who]) == name
    check answer.value == name
```

`verify` does what [a client has to do](#the-clients-part), and gives the hash tree that the answer shows. The
test fails if the certificate is not from the subnet of the canister, or is older than five minutes, if the
witness does not belong to it, or if the tree does not show what is at the path. To expect such a failure, take
`expectFailure`, since `expectReject` is only for calls: after `wait (minutes 6)` it is
`expectFailure "seconds old" (verify names answer.certificate answer.witness)`.

A certificate is for all that is certified, and not for one answer. So the witness of another answer fits as
well, if nothing has changed in between.

A client of your own in Lean needs the key and the time of the test:
`certifiedName answer.certificate answer.witness (← rootKey) names alice (← time)`.

### Signatures

A canister can sign with a key that nobody else has. Not even the nodes have it: each of them has a part, and
they sign together. This canister makes such signatures, of the kind Ed25519, which Solana and many others use.
Its file is `Notary.lean`, so `roots` needs `"Notary"` as well:

```lean
import IC
open IC (Update await)
open IC.Management (SchnorrKeyId schnorrPublicKey signWithSchnorr)

def key : SchnorrKeyId := { algorithm := .ed25519, name := "key_1" }

@[update] def publicKey : Update ByteArray :=
  return (← await (schnorrPublicKey { key_id := key })).public_key

@[update] def sign (text : String) : Update ByteArray :=
  return (← await (signWithSchnorr { message := text.toUTF8, key_id := key })).signature

export_canister
```

Here everybody can have a text signed. Each signature costs the canister 26 billion cycles, so look at who calls
before you sign.

A test can check the signatures, as everybody can. This one is in `Tests/Notary.lean`:

```lean
import IC.Ed25519
import IC.Test
open IC.Test (deploy)

import_canister Notary from Notary

test "everybody can check what the canister has signed" (replica := { ii := true }) do
  let notary ← deploy Notary
  let (key, signature) := (← notary.publicKey, ← notary.sign "Hello")
  check IC.Ed25519.verify key "Hello".toUTF8 signature
```

`(replica := { ii := true })` adds the subnet that has such keys. As on the real network, they are called
`key_1`.

For the other kinds of signatures there are these functions:

- `IC.Secp256k1.verifyEcdsa key hash signature` checks those of `signWithEcdsa`, which Bitcoin and Ethereum
  take. They are for a hash of 32 bytes and not for the message itself, for example for `IC.sha256 message`.
  Calculate the hash yourself: whoever may choose it can make a signature for it without the secret key.
- `IC.Secp256r1.verifyEcdsa key hash signature` does so for the curve `.secp256r1`. Passkeys use this curve too,
  but their keys and signatures come in other forms, and have to be converted first.
- `IC.Secp256k1.verifySchnorr key message signature` checks those of `signWithSchnorr` with `.bip340secp256k1`,
  which Bitcoin takes as well.

`import IC.Secp256k1` and `import IC.Secp256r1` give them. A canister can call these functions too. Each check
takes 90 to 130 million instructions there, and more for a long message: with Ed25519 1.2 billion for each
megabyte, and with BIP 340 less than 0.1 billion.

### A program with PocketIC

Tests are made with a client for PocketIC, [`IC.PocketIC`](../IC/PocketIC.lean). In a test `(← replica)` is that
client, for what there is no word for. A program can use it too. For the first canister it can be this one, in
the file `Try.lean`:

```lean
import IC
import IC.PocketIC
open IC (PocketIC)

import_candid Greeter from ".lake/build/canister/Main/main.did"

def main : IO Unit := do
  let server ← PocketIC.Server.start
  let pic ← PocketIC.new server
  let greeter : Greeter := ⟨← pic.createCanister⟩
  let wasm ← IO.FS.readBinFile ".lake/build/canister/Main/main.wasm"
  pic.installCode greeter.canister wasm
  pic.update (greeter.setGreeting "Good morning")
  IO.println (← pic.query (greeter.greet "Lean"))
  server.stop
```

With these lines in `lakefile.toml`, `lake exe try` prints `Good morning, Lean!`:

```toml
[[lean_exe]]
name = "try"
root = "Try"
needs = ["+Main:canister"]
```

Because of `needs`, Lake first compiles the canister into `.lake/build/canister/Main`, if it has changed. The
program gets the canister's types and methods from its interface, with
[`import_candid`](#calling-other-canisters). It cannot import `Main.lean`, since `export_canister` makes a `main`
there. If there is no PocketIC, it installs it like `lake test`.

PocketIC also has libraries for JavaScript, Python and Rust. With them you can test the module that `lake exe ic
build` has written, `build/Main/main.wasm.gz`.

### The tests of this library

[Tests.lean](../examples/Tests.lean) tests the examples: a counter, a ledger, a vault that keeps tokens on it,
and a web site. The tests of the library itself are in [`tests`](../tests/Tests). A few of them run the code for
web pages in this guide, with DFINITY's library for JavaScript, which `npm` installs. To run all tests, in a
copy of [the repository](https://github.com/basvandijk/laconic):

```bash
npm ci --prefix tests/node
```

```bash
lake test
```

## Limits and costs

- An update has 40 billion instructions for each message execution, a query 5 billion, an upgrade 300 billion.
  `instructionCounter` tells how many were used.
- An update can read 2 GiB of stable memory, a query 1 GiB, an upgrade 8 GiB. So go through a map with large values
  in parts, or through its `keys`.
- Loops can have any number of rounds, but recursion takes stack, of which there are 5 MiB. They are enough
  for about 100,000 levels of a simple function, and for 20,000 of one that can `await`. Some functions of the
  standard library recurse too, such as `List.sum`.
- Reading a value takes stack for each structure, array, `Option` or case of an inductive type that lies in another
  one. Only a type that contains itself can have many of them, as answers to answers do. In a `stable state` a value
  with more than 1,000 structures, arrays and cases in one another is refused when it is written. That is 500 answers,
  if each is a structure with an array of answers. In a `state` one with more than about 4,000, `Option`s included,
  can make upgrades fail. So limit how deeply callers can nest something.
- An update costs 5 million cycles, 1.2 million more if a user sends it, and one for each instruction (two
  [with 64-bit addresses](#a-larger-heap)). In small messages most of these are for memory: 80,000
  instructions for each block of 64 KiB that is touched, and in updates as many again for each that is
  changed. A query that does nothing takes half a million, a transfer in
  [Ledger.lean](../examples/Ledger.lean) two to four million.
- A GiB of memory costs 10 trillion cycles a year. The heap stays as large as it ever was until the next upgrade.
  Stable memory never gets smaller. It grows by 8 MiB at a time: for each region, for all `stable state` together, and
  for what saves the `state`. If the canister does not have the cycles for that, the message traps, and `try … catch`
  does not catch this.
- A message can have 2 MiB; calls between canisters on the same subnet 10 MiB; the answer of a query 3 MiB.
- A message can have 10,000 values, and 16 more for each of its bytes. One that has more is refused, with the
  error "more values than the limit". After the first 10,000 values, what takes room in the heap without bytes
  counts for more: a `null` in an array for 15, and a record for 3 for each field of its structure, also for
  those that the sender leaves out, and for 14 more if it has no bytes. What is in the `state` has no such limit.
- So thousands of records with few bytes can be refused if their structure has many `Option`s: a record needs
  about a byte for every three fields, with those of the records in it. If you add many fields to a small
  structure, put them into a structure of their own, in one `Option` field.
- Lean allows 255 fields in a structure. `Bool`s and numbers of a fixed size do not count, but have to take less
  than 1 KiB, so there can be 127 `UInt64`. A type can have about 1,000 fields in all, with those of the types in
  it. With more, `export_canister` reaches Lean's "maximum recursion depth". A method can have about 40
  parameters, and a tuple as many values. With more, the network can refuse the module, because one of its
  functions is too complex.
- A small canister takes 0.6 MiB (0.16 compressed), and a ledger 0.9 MiB (0.22). Most of the first is Lean's
  runtime. The first `stable state` adds 0.6 MiB (0.13), the first [web page](#web-pages) 0.5 MiB (0.12), and others little.
- At most 50,000 web pages have a proof at a time, and their code has read at most 1,000,000 variables and entries. If more are
  asked for, all begin again without a proof, except those of the type `Response` without parameters. Each takes 1 to 2 KB of the
  heap, and up to 12 KB if strangers choose the longest addresses.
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

- *Lean says "Unknown identifier".* Probably the name, such as `Principal`, is missing in `open IC (…)`, or
  misspelled. If `lakefile.toml` lacks the option `relaxedAutoImplicit = false` (see [A first
  canister](#a-first-canister)), Lean takes a type that it does not know for a variable. Then it says that a
  field "contains universe level metavariables", or that a type "is not in `Type`".
- *`lake exe ic build` says that Node.js could not be run.* It has to be in the `PATH`, in version 24 or
  newer.
- *The build stops with "No such file or directory" for a file that exists, on NixOS.* The compiler's programs
  need nix-ld (see [What you need](#what-you-need)).
- *The build says that the file has no `main` function.* Then `export_canister` is missing at its end.
- *The replica refuses the module, since a function has a complexity that exceeds the maximum.* A method has too
  many parameters, or a tuple too many values (see [Limits and costs](#limits-and-costs)), or a function of
  yours is very long.
- *The replica refuses the module for another reason.* That should not happen, and is a bug of this library.
- *The canister traps.* The error has the message, and `icp canister logs` what the canister printed before.
- *A browser shows the status 503 instead of a page.* The code of the page has failed. The gateway shows the message of the
  error. It is in the canister's log as well, unless the code has taken too many instructions, or more memory than
  `wasm_memory_limit` allows.
- *A page takes a second or two at each visit.* It has the type `Update Response`, or something that it reads changes all the
  time, or its code takes too much work (see [Fast pages](#fast-pages)).
- *An upgrade fails with a message about a variable or a `stable state`.* Then the canister still has its old
  version and all its data. The message says what to do; see [State and upgrades](#state-and-upgrades), also if the old
  version cannot save its variables, and [When a type changes](#when-a-type-changes).
- *The canister traps with "stack overflow".* A function has called itself too often, one call within the
  other. Make it a loop.
- *A method needs too many instructions.* Print `← instructionCounter` at some places to see where they go.

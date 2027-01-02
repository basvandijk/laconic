<h1>
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="logo/laconic-dark.svg">
    <img alt="Laconic" src="logo/laconic.svg" height="60">
  </picture>
</h1>

A Canister Development Kit for the [Internet Computer](https://internetcomputer.org) in [Lean
4](https://lean-lang.org): write smart contracts in a functional language, and prove what they have to do.

```lean
import IC
open IC (Query Update)

/-- It keeps its value when the canister is upgraded. -/
state count : Nat := 0

/-- The present count. -/
@[query] def get : Query Nat := count.get

/-- Adds `n`, and gives the new count. -/
@[update] def add (n : Nat) : Update Nat := do
  count.modify (· + n)
  count.get

export_canister
```

```bash
lake exe ic build
```

This makes `main.wasm`, a module of 0.6 MiB that imports nothing but the Internet Computer's System API, and
its Candid interface, `main.did`.

- **The types say what code may do.** A query that changes the state, or waits for another canister, does not
  compile.
- **Calls are functions.** `import_candid Token from "icrc1.did"` turns the interface of another canister into
  Lean types and functions, and `await` waits for their results.
- **State outlasts upgrades** without code for it, and an upgrade that would lose a variable fails and changes
  nothing.
- **Large maps stay where they are.** `stable state accounts : StableMap Principal Account` is a map in stable
  memory, with room for 252 GiB. An upgrade leaves it alone, also if `Account` has a new field that is an `Option` or
  has a default value. The search tree in it is proved correct.
- **Proofs go where the data is.** A structure can have a field that is a proof. It is checked when a message
  is read, and when an upgrade reads the state. [Ledger.lean](examples/Ledger.lean) is a token ledger whose
  balances provably add up to its supply.
- **Queries can prove their answers.** `certified state` keeps a hash tree of a variable, and `certified`
  answers with a proof that clients can check. No change stays uncertified because somebody forgot it.
- **Web pages are functions.** `@[get "/users/{name}"]` makes a page of a function, and its parameter comes from the
  address. In `html!"<h1>{name}</h1>"` a name stays a name, also if somebody is called `<script>`. Pages come from
  queries, with a proof. The library makes it, and takes it away when something changes that the page shows.
- **Tests are in Lean too.** In a test, methods are functions: `check (← counter.add 5) == 5`. `lake test` runs
  each on a small Internet Computer of its own, where a day is over when the test says so.
- **Nothing is left out.** All of the System API, the management canister with threshold signatures and HTTP
  requests, timers, stable memory, composite queries, best-effort calls.

## Getting started

You need [elan](https://lean-lang.org/install/), [Node.js](https://nodejs.org) 24 or newer and git, and you do
not need Nix. [The guide](docs/guide.md) begins with an empty directory. The [API
reference](https://basvandijk.github.io/laconic/reference.html) lists all commands, types and functions. The
[examples](examples) are

| | |
| --- | --- |
| [Counter.lean](examples/Counter.lean) | state, methods, a timer |
| [Ledger.lean](examples/Ledger.lean) | an ICRC-1 token, with proofs |
| [Vault.lean](examples/Vault.lean) | a canister that keeps other people's tokens: calls, locks, and what can go wrong |
| [Guestbook.lean](examples/Guestbook.lean) | a web site with a form |
| [Tests.lean](examples/Tests.lean) | the tests of all four |

## What it is made of

- [Lasm](https://github.com/Millillion/lasm) compiles Lean to WebAssembly. It does not have the Internet
  Computer as a target yet. [`lasm/`](lasm) adds one ([documentation](lasm/docs/IC.md)) to a pinned release,
  which `lake exe ic build` installs.
- [Candid in Lean](https://github.com/dfinity/candid/tree/master/lean), DFINITY's reference implementation,
  reads `.did` files and checks subtyping. The library has a codec of its own, made for speed, which is tested
  against that specification.
- The names and ideas of DFINITY's [Rust CDK](https://github.com/dfinity/cdk-rs), where they fit Lean.

[The design](docs/design.md) has the reasons, what has to be trusted, and what is missing.

## Status

It works, and it is new: nobody has used it for anything real. It is tested in PocketIC, on Linux with an
x86-64 processor. An earlier version has also passed all tests on macOS with Apple's, but they do not run
there for every change. It has not been on the real network yet, and there has been no audit.

## Development

```bash
nix develop
```

gives a shell with the tools. Without Nix, install elan and Node.js. A few tests run the guide's code for web
pages, with DFINITY's library for JavaScript. This installs it, once:

```bash
npm ci --prefix tests/node
```

This runs all tests, in about ten minutes on a fast computer, or in three if nothing has changed:

```bash
lake test
```

The first time it also installs [PocketIC](https://github.com/dfinity/pocketic) in `~/.cache/laconic`, unless a
`pocket-ic` of version 16 is in the `PATH`, or `POCKET_IC_BIN` names one. `lake test -- +Tests.PocketIC.Calls`
runs only the tests in `tests/Tests/PocketIC/Calls.lean`, and `lake test -- upgrade` only those with this word in
their name, or in the name of their file. GitHub [runs all tests](.github/workflows/tests.yml) for every pull
request, on Linux, without Nix.

```bash
node site/build.mjs
```

makes the [website](https://basvandijk.github.io/laconic/) in `build/site`: this page, the guide, the design and
the API reference. It needs [mdBook](https://rust-lang.github.io/mdBook/) and a C compiler too, which
`nix develop` has. The reference takes four minutes at first, and `--no-api` leaves it out. To look at it, serve
the folder, for example with `python3 -m http.server --directory build/site`, since a browser does not load all
of it from files. GitHub [publishes](.github/workflows/website.yml) the website after each change of `main`.

## License

[Apache License 2.0](LICENSE). Some parts come from other projects, above all from Candid and Lasm.
[NOTICE](NOTICE) lists them, with their licenses, and [tests/NOTICE](tests/NOTICE) those of the data in tests.

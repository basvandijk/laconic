import IC
-- What `IC` leaves out, because most canisters do not need it: proofs, the part of clients, what checks signatures, tests and the client for PocketIC, and
-- the program `ic`.
import IC.Agent.Certificate
import IC.CertifiedMap.Range
import IC.CertifiedMap.Sound
import IC.Ed25519
import IC.Http.Sound
import IC.Http.Sound.Routes
import IC.PocketIC
import IC.Secp256k1
import IC.Secp256r1
import IC.Test
import IC.Test.Certified
import IC.Test.Run
import IC.Tool

/-!
# API reference

`import IC` gives a canister everything that is listed here, except for the proofs, what checks signatures, and what is for clients and tests. [`IC.Tool`](IC/Tool.html) is the program `lake exe ic`, and the other modules are what these are made of. [The search of the reference](search.html) finds single functions.

## Commands and attributes

- [`state`](##IC.StateCommand.state), `transient state`, `former state` and `certified state` declare variables.
- [`stable state`](##IC.StateCommand.stableState) declares maps, sets and arrays that stay in stable memory.
- [`@[update]`](##IC.Export.update), [`@[query]`](##IC.Export.query) and [`@[composite_query]`](##IC.Export.composite_query) make functions methods.
- [`@[every …]`](##IC.Export.every), [`@[canister_init]`](##IC.Export.canister_init), [`@[pre_upgrade]`](##IC.Export.pre_upgrade), [`@[post_upgrade]`](##IC.Export.post_upgrade), [`@[heartbeat]`](##IC.Export.heartbeat), [`@[on_low_wasm_memory]`](##IC.Export.on_low_wasm_memory), [`@[global_timer]`](##IC.Export.global_timer) and [`@[inspect_message]`](##IC.Export.inspect_message) make functions hooks, which the system calls. [`IC.Meta.Export`](IC/Meta/Export.html) says when.
- [`export_canister`](##IC.Export.export_canister) comes at the end of a canister's main file, and [`#candid`](##IC.Export.candid) shows its interface.
- [`import_candid`](##IC.Import.import_candid) declares functions for the methods in a `.did` file.
- `deriving CandidType` ([`IC.Candid.Derive`](IC/Candid/Derive.html)) is for the types in messages and in the state, and `deriving StableKey` ([`IC.StableKey.Derive`](IC/StableKey/Derive.html)) for those of keys in stable memory.
- [`@[get "/…"]`](##IC.Http.Attribute.httpGet), [`@[post "/…"]`](##IC.Http.Attribute.httpPost), [`@[put "/…"]`](##IC.Http.Attribute.httpPut), [`@[patch "/…"]`](##IC.Http.Attribute.httpPatch) and [`@[delete "/…"]`](##IC.Http.Attribute.httpDelete) let functions answer the requests of browsers.
- [`html! "…"`](##IC.Http.HtmlSyntax.html) and [`url! "…"`](##IC.Http.HtmlSyntax.url) are HTML and addresses with values in them.
- [`principal! "…"`](##IC.termPrincipal!_), [`hex! "…"`](##IC.termHex!_), [`include_bytes "…"`](##IC.termInclude_bytes_) and [`args(…)`](##IC.«termArgs(_)») are values, and [`← methodRef% f`](##IC.Export.methodRef) is a reference to the method `f`.

## Canisters

- [`IC.Meta.Export`](IC/Meta/Export.html): methods, hooks, and what exports them.
- [`IC.Execution`](IC/Execution.html): the types of code, such as `Query` and `Update`, and what each of them may do.
- [`IC.State`](IC/State.html): variables that keep their values between messages and in upgrades.
- [`IC.View`](IC/View.html): code that reads variables and nothing else, of which web pages are made.
- [`IC.Api`](IC/Api.html): what a canister can ask of the system, such as who calls, the time, and its cycles.
- [`IC.Timer`](IC/Timer.html): code that runs later, or again and again.
- [`IC.StableMap`](IC/StableMap.html), [`IC.StableSet`](IC/StableSet.html) and [`IC.StableArray`](IC/StableArray.html): maps, sets and arrays that an upgrade leaves where they are. [`IC.StableKey.Class`](IC/StableKey/Class.html) says which types their keys can have, and in which order they are.
- [`IC.Stable`](IC/Stable.html): stable memory as regions of bytes.

## Web pages

- [`IC.Meta.Pages`](IC/Meta/Pages.html): the attributes that make functions pages.
- [`IC.Http.Message`](IC/Http/Message.html): what browsers ask, and what a page answers.
- [`IC.Http.Route`](IC/Http/Route.html): which function answers a request, and the types of its parameters.
- [`IC.Meta.Html`](IC/Meta/Html.html): `html!` and `url!`, in which each text stays a text.
- [`IC.Http.Html`](IC/Http/Html.html): pieces of HTML, and which values can be in them.
- [`IC.Http.Path`](IC/Http/Path.html): how values are written in addresses, and how to read them.
- [`IC.Http.Serve`](IC/Http/Serve.html): the methods `http_request` and `http_request_update`, which `export_canister` makes.
- [`IC.Http.Keep`](IC/Http/Keep.html): which pages have a proof, and when they get the next one.
- [`IC.Http.Pages`](IC/Http/Pages.html): the hash tree of a canister's pages. It is made of [`IC.Http.Coverage`](IC/Http/Coverage.html), what a proof covers, [`IC.Http.Tree`](IC/Http/Tree.html), entries at paths, and [`IC.Http.Place`](IC/Http/Place.html), where each page stands. What holds for it is proved in [`IC.Http.Tree.Laws`](IC/Http/Tree/Laws.html), [`IC.Http.Sound`](IC/Http/Sound.html) and [`IC.Http.Sound.Routes`](IC/Http/Sound/Routes.html).

## Other canisters

- [`IC.Principal`](IC/Principal.html): the identities of canisters and users.
- [`IC.Call`](IC/Call.html): calls to other canisters.
- [`IC.Meta.Import`](IC/Meta/Import.html): functions for the methods in a `.did` file.
- [`IC.Management`](IC/Management.html): the management canister, which makes canisters, sends HTTP requests, signs, and more.
- [`IC.Secp256k1`](IC/Secp256k1.html), [`IC.Secp256r1`](IC/Secp256r1.html) and [`IC.Ed25519`](IC/Ed25519.html): checks of the signatures that canisters make in this way.

## Candid

In names, `IC.Candid` is this library's, and `Candid` alone is DFINITY's package, which it uses.

- [`IC.Candid.Class`](IC/Candid/Class.html): the Lean types that messages can carry, and the Candid type of each.
- [`IC.Candid.Derive`](IC/Candid/Derive.html): `deriving CandidType`, for types of your own.
- [`IC.Candid.Containers`](IC/Candid/Containers.html): maps and sets.
- [`IC.Candid.Reference`](IC/Candid/Reference.html): references to methods and to canisters.

## Certified data

- [`IC.Certified`](IC/Certified.html): variables whose contents queries can prove.
- [`IC.CertifiedMap`](IC/CertifiedMap.html): the maps for them. What holds for these is proved in [`IC.CertifiedMap.Laws`](IC/CertifiedMap/Laws.html), [`IC.CertifiedMap.Range`](IC/CertifiedMap/Range.html) and [`IC.CertifiedMap.Sound`](IC/CertifiedMap/Sound.html).
- [`IC.HashTree`](IC/HashTree.html): hash trees and witnesses, with the proof in [`IC.HashTree.Sound`](IC/HashTree/Sound.html) that witnesses do not lie.
- [`IC.Sha256`](IC/Sha256.html): the hash function.
- [`IC.Agent.Certificate`](IC/Agent/Certificate.html): for clients, which check such answers and read them. For that it has a reader of [CBOR](IC/Cbor.html), and checks the [signatures](IC/Bls12381.html) of subnets.

## Tests

- [`IC.Test`](IC/Test.html): tests of canisters, which `lake test` runs.
- [`IC.Test.Commands`](IC/Test/Commands.html): the commands [`import_canister`](##IC.Test.Internal.importCanister), [`test`](##IC.Test.Internal.Syntax.test) and [`check`](##IC.Test.Internal.Syntax.check).
- [`IC.Test.Basic`](IC/Test/Basic.html): what a test can do, such as [`deploy`](##IC.Test.deploy), [`submit`](##IC.Test.submit) and [`wait`](##IC.Test.wait).
- [`IC.Test.Certified`](IC/Test/Certified.html): [`verify`](##IC.Test.verify), for tests of answers with a proof.
- [`IC.PocketIC`](IC/PocketIC.html): a client for PocketIC, a small Internet Computer in one program. With it a program installs canisters, and calls them.
-/

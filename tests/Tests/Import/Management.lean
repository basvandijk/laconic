/-
`IC.Management` against the interface of the management canister, which `tests/Tests/did/ic.did` has from
<https://docs.internetcomputer.org/references/ic.did>.
-/
import Tests.Import
import IC.Management

namespace Tests.Import

-- There are no functions for the five Bitcoin methods, which are deprecated.
check_functions IC.Management "../did/ic.did" 5
check_import Specification "../did/ic.did"

open IC IC.Management

-- `httpRequest` pays for this version.
#guard ({ url := "" } : HttpRequestArgs).pricing_version == some 2
-- Without `arg` the new canister gets a message without values. Zero bytes would not be a message.
#guard ({ mode := .install, canister_id := .anonymous, wasm_module := .empty } : InstallCodeArgs).arg == encodeCandid ()
#guard ({ mode := .install, target_canister := .anonymous, chunk_hashes_list := #[], wasm_module_hash := .empty } : InstallChunkedCodeArgs).arg ==
  encodeCandid ()

end Tests.Import

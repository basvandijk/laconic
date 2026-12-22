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

end Tests.Import

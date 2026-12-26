/-
`import_candid`, and the code that `lake exe ic import` writes, for an interface with names that Lean could take
for something else, or that two things would have. The names of the imports are some of them.
-/
import Tests.Import

-- What `lake exe ic import` writes is a file of its own, so this is not in a namespace.
check_text Tricky "../did/tricky.did" 4
check_text Ledger "../did/names.did"
check_text Mint "../did/names.did"

namespace Tests.Import

check_import Ledger "../did/names.did"
check_import Folder "../did/names.did"
check_import Account "../did/names.did"

-- The name can have several parts, and `«»`.
check_import Outer.Inner.Ledger "../did/other.did"
check_import Outer.«my ledger» "../did/other.did"
import_candid _root_.Outer.Ledger from "../did/other.did"
example : _root_.Outer.Ledger → Nat → IC.Call Unit := _root_.Outer.Ledger.burn

end Tests.Import

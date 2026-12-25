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

end Tests.Import

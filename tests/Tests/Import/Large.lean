/-
`import_candid`, and the code that `lake exe ic import` writes, for types that are so large that Lean does not find their
instances with its default options.
-/
import Tests.Import

check_text Large "../did/large.did"

namespace Tests.Import

check_import Large "../did/large.did"

-- The type of a large function has an instance of its own, so that the types of a canister can have it without an option.
structure Subscriber where
  name : String
  callbacks : Array Large.Callback
  deriving IC.CandidType, Repr, BEq, Inhabited

end Tests.Import

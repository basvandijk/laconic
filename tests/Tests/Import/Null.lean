/-
`import_candid` for results that are `(null)`. They become `Unit`, like the result `()`. This shows that a message with one
can be read as the other.
-/
import IC

namespace Tests.Import

open IC

import_candid Null from "../did/null.did"

example : Null → Call Unit := Null.one
example : Null → Call Unit := Null.named
example : Null → Call Unit := Null.none
example : Null → MethodRef .query (Nat → Unit) → Call Null.Callback := Null.subscribe

-- The exact types, with which another canister writes and reads.
abbrev One := Args Unit
abbrev Exact := MethodRef .query (Nat → One)

/-- Can a value of `β` be read from a message with `a`? -/
def isReadAs [CandidArgs α] (a : α) (β : Type) [CandidArgs β] : Bool := (decodeCandid β (encodeCandid a)).toOption.isSome

#guard (encodeCandid (⟨()⟩ : One)).toList != (encodeCandid ()).toList
#guard isReadAs (⟨()⟩ : One) Unit && isReadAs () One
#guard isReadAs (default : Exact) Null.Callback && isReadAs (default : Null.Callback) Exact

end Tests.Import

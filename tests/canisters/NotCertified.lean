import IC
open IC

/-! `Certified`, when nothing in it was certified yet, or is not any more. -/

state names : Std.TreeMap Principal String := {}
former state scores
former state profiles
former state ledger
former state ledgers
former state rings
former state «house rules»

@[update] def setName (name : String) : Update Unit := do names.modify (·.insert (← caller) name)
@[query] def certificate : Query (Option ByteArray) := dataCertificate?
@[update] def getRootKey : Update ByteArray := rootKey

export_canister

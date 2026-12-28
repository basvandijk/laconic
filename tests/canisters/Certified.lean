import IC
import IC.CertifiedMap.Laws
open IC

/-! Answers with a proof: variables that certify themselves. -/

certified state names : CertifiedMap Principal String := {}
certified "games" state scores : CertifiedMap String (CertifiedMap UInt32 Nat) := {}
/-- Each version of the canister brings its own. -/
certified "last_block_hash" transient state lastHash : Option Digest := none

@[update] def setName (name : String) : Update Unit := do names.modify (·.insert (← caller) name)
@[update] def removeName : Update Unit := do names.modify (·.erase (← caller))
@[update] def setScore (game : String) (player : UInt32) (score : Nat) : Update Unit :=
  scores.modify (·.alter game fun players => some ((players.getD {}).insert player score))
@[update] def setLastHash (block : ByteArray) : Update Unit := lastHash.set (some (.of block))

@[query] def nameOf (user : Principal) : Query (Certified (Option String)) := certified (names.at user)
@[query] def scoreOf (game : String) (player : UInt32) : Query (Certified (Option Nat)) := certified do
  let some players ← scores.at game | return none
  players.at player
/-- The players of a game with numbers from `first` to `last`. -/
@[query] def players (game : String) (first last : UInt32) : Query (Certified (List (UInt32 × Nat))) := certified do
  let some players ← scores.at game | return []
  players.range first last
/-- All with one proof. -/
@[query] def together (user : Principal) (game : String) (player : UInt32) : Query (Certified (Option String × Option Nat × Option Digest)) := certified do
  let some players ← scores.at game | fail "there is no such game"
  return (← names.at user, ← players.at player, ← lastHash.reveal)
/-- What failed is in the proof as well. -/
@[query] def nameOrNot (user : Principal) : Query (Certified String) := certified do
  try
    let some name ← names.at user | fail "none"
    return name
  catch _ => return "nobody"
/-- A loop can have any number of rounds. -/
@[query] def rounds (n : Nat) : Query (Certified Nat) := certified do
  let mut found := 0
  for i in [0:n] do if i % 1000 == 0 then if (← scores.at "chess").isSome then found := found + 1
  return found

/-- Its label is `house rules`: clients know nothing of the marks that Lean needs around such a name. -/
certified state «house rules» : String := "be kind"
@[update] def setRules (rules : String) : Update Unit := «house rules».set rules
@[query] def rules : Query (Certified String) := certified «house rules».reveal
-- But it is saved with the marks. Canisters that have saved a variable with such a name could not be upgraded otherwise.
example : «house rules».persistent.name = "«house rules»" := rfl

structure DataCertificate where
  certificate : ByteArray
  hash_tree : ByteArray
  deriving CandidType
/-- In the format of ICRC-3. -/
@[query] def tip : Query (Option DataCertificate) := do
  let some tip ← certified? lastHash.reveal | return none
  return some { certificate := tip.certificate, hash_tree := tip.witness }

/-! ## Structures -/

/-- Each field has its label. -/
structure Profile where
  name : String
  age : Nat
  deriving CandidType
instance : ToHashTree Profile := .fields fun p => [("name", .of p.name), ("age", .of p.age)]

certified state profiles : CertifiedMap Principal Profile := {}
@[update] def setProfile (profile : Profile) : Update Unit := do profiles.modify (·.insert (← caller) profile)
@[query] def profileOf (user : Principal) : Query (Certified (Option Profile)) := certified (profiles.at user)
/-- Does not show the age. -/
@[query] def nameInProfile (user : Principal) : Query (Certified (Option String)) := certified do
  let all ← profiles.revealOnly (·.witness user fun p => .ofList [("name", toHashTree p.name), ("age", .pruned (ToHashTree.digest p.age))])
  return all[user]?.map (·.name)

/-! ## A state with an invariant -/

/-- A ledger whose balances add up to its supply. -/
structure Ledger where
  balances : CertifiedMap Principal Nat := {}
  supply : Nat := 0
  adds_up : (balances.toList.map (·.2)).sum = supply := by rfl
  deriving CandidType

/-- Clients get proofs of balances. -/
instance : ToHashTree Ledger := .via (·.balances)

namespace Ledger

def balance (l : Ledger) (user : Principal) : Nat := l.balances[user]?.getD 0

def mint (l : Ledger) (user : Principal) (n : Nat) : Ledger where
  balances := l.balances.insert user (l.balance user + n)
  supply := l.supply + n
  adds_up := by
    rw [(CertifiedMap.toList_insert_perm.map _).sum_nat, ← l.adds_up]
    unfold balance
    cases h : l.balances[user]? with
    | none => rw [CertifiedMap.erase_eq h]; simp; omega
    | some a => rw [((CertifiedMap.toList_perm h).map _).sum_nat]; simp; omega

end Ledger

certified state ledger : Ledger := {}

@[update] def mint (user : Principal) (amount : Nat) : Update Unit := ledger.modify (·.mint user amount)
@[query] def balanceOf (user : Principal) : Query (Certified (Option Nat)) := certified ((ledger.view (·.balances)).at user)

/-- Many of them. Of each, clients get a proof that shows one balance. -/
certified state ledgers : CertifiedMap String Ledger := {}
instance : CertifiedView.Entry Ledger (CertifiedView Ledger) := .view

@[update] def mintIn (token : String) (user : Principal) (amount : Nat) : Update Unit :=
  ledgers.modify (·.alter token fun l => (l.getD {}).mint user amount)
@[query] def balanceIn (token : String) (user : Principal) : Query (Certified (Option Nat)) := certified do
  let some ledger ← ledgers.at token | return none
  (ledger.view (·.balances)).at user

/-- The part has to be one of the variable's hash tree. -/
@[query] def revealWrong : Query (Certified Ledger) := certified (ledger.revealOnly fun _ => toHashTree 1)
/-- The code can catch that. Then the witness is as if it had not tried. -/
@[query] def nameAfterWrong (user : Principal) : Query (Certified (Option String)) := certified do
  try
    discard <| ledger.revealOnly fun _ => toHashTree 1
    return none
  catch _ => names.at user

/-! ## Traps -/

state rings : Array Nat := #[]
/-- Sets one of the library's timers. -/
@[update] def ringAfter (n : Nat) : Update Unit := do discard <| setTimer (nanoseconds n) do rings.modify (·.push n)
@[query] def getRings : Query (Array Nat) := rings.get

/-- Its hash takes long. -/
certified transient state page : ByteArray := .empty
@[update] def setPage (contents : ByteArray) : Update Unit := page.set contents

@[update] def nothing : Update Unit := return
/-- Traps after an `await`. Then the system runs the last part, but does not allow it to certify. -/
@[update] def trapsLater (name : String) (changes : Nat) (andRingsAfter : Option Nat) : Update Unit := do
  let user ← caller
  try
    discard <| await (Call.raw (← canisterSelf) "nothing" (encodeCandid ()))
    trap "later"
  finally
    for _ in [0:changes] do
      names.modify (·.insert user name)
      page.modify (·.push 0)
    if let some n := andRingsAfter then discard <| setTimer (nanoseconds n) do rings.modify (·.push n)

@[update] def getRootKey : Update ByteArray := rootKey

export_canister

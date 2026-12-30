import IC.Agent.Certificate
import IC.Test.Basic

/-!
Tests of certified answers: `import IC.Test.Certified`, besides `IC.Test`. In a test, `verify` does what a client has to do with such an answer:

    let answer ← names.nameOf alice
    let tree ← verify names answer.certificate answer.witness
    check (← tree.text? ["names", alice]) == some "Alice"
    check answer.value == some "Alice"

The tree is the part of the canister's hash tree that the answer shows. `["names", alice]` is a path of labels: the name of the `certified state`,
and the key in its map. `text?`, `nat?`, `get?` and `entries`, which gives a range, are in `IC.Agent.Certificate`. If the answer does not prove what they
are asked for, that is an error, and the test fails.
-/

namespace IC

/-- Whether no fork has `empty` or a `leaf` on one of its sides, as `fork` asks for. -/
private def HashTree.forksAreFull : HashTree → Bool
  | fork left right => !(left matches .empty | .leaf _) && !(right matches .empty | .leaf _) && left.forksAreFull && right.forksAreFull
  | labeled _ tree => tree.forksAreFull
  | _ => true

namespace Test

/-- The public key of the root subnet, with which clients check certificates. The real network has another one, `IC.Certificate.mainnetKey`. -/
def rootKey : TestM ByteArray := do (← replica).rootKey

/-- The hash tree in an answer, if a client can trust it: the subnet of this canister has signed the certificate, which is at most five minutes old by the
clock of the test, and the witness belongs to it. The tree also has to be made as `IC.HashTree.fork` asks for, which matters if the canister has made it
by hand. -/
def verify (canister : Principal) (certificate witness : ByteArray) : TestM HashTree := do
  let tree ← Certificate.verifyWitness certificate witness (← Certificate.publicKey (← rootKey)) canister (← time)
  unless tree.forksAreFull do fail "in the hash tree of the answer, one side of a fork is `empty` or a `leaf` (see `HashTree.fork`)"
  return tree

end Test

end IC

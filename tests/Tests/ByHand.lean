/-
What `export_canister` says about canisters that certify by hand.
-/
import IC
open IC

namespace Tests.ByHand

def certify (hash : ByteArray) : Write Unit := setCertifiedData hash
def direct (hash : ByteArray) : Write Unit := System.certifiedDataSet hash
/-- error: `Tests.ByHand.direct` calls `System.certifiedDataSet`, and `Tests.ByHand.certify` calls `setCertifiedData`. In a `finally` after a trap, `setCertifiedData` takes effect a moment later, and would then undo what `System.certifiedDataSet` has set since. Use `setCertifiedData` for both -/
#guard_msgs in
export_canister

end Tests.ByHand

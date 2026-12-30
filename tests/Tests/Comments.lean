/-
The comments of types in the text of an interface. Two of them are only in a field that has a default value, or a condition.
-/
import IC
open IC

namespace Tests.Comments

/-- What it looks like. -/
inductive Color where
  /-- Like blood. -/
  | red
  | green
  deriving CandidType, DecidableEq

/-- What form it has. -/
inductive Shape where
  | circle
  | square
  deriving CandidType, DecidableEq

/-- Something on paper. -/
structure Drawing where
  /-- Can be left out in Lean. -/
  color : Color := .red
  shape : Shape
  isRound : shape = .circle
  deriving CandidType

/-- Who sees it? -/
@[query] def draw (x : Drawing) : Nat := if x.color == .red then 1 else 2

/-- info: // Something on paper.
type Drawing = record {
  // Can be left out in Lean.
  color : Color;
  shape : Shape;
};
// What it looks like.
type Color = variant {
  // Like blood.
  red;
  green;
};
// What form it has.
type Shape = variant {
  circle;
  square;
};
service : {
  // Who sees it?
  draw : (x : Drawing) -> (nat) query;
} -/
#guard_msgs in
#candid

end Tests.Comments

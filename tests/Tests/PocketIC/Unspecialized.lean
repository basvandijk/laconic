/-
Large values where the compiler makes no code for their types.
-/
import IC.Test
open IC IC.Test
open _root_.Candid (Value)

import_canister Unspecialized from Unspecialized (untyped := true)

def n := 100_000
def texts : Value := .vec ((List.range n).map fun i => .text (toString i))
def entries : Value := .vec ((List.range n).map fun i => .tuple [.text (toString i), .nat i])
def page : Value := .recordOf [("items", texts), ("next", .null)]

/-- The elements in the order of their texts. They are not sent in this order, since "10" comes before "9", so a tree has to look for their places. -/
def sorted : Value → Value
  | .vec elements =>
    let key : Value → String | .text key | .record ((_, .text key) :: _) => key | _ => ""
    .vec (elements.mergeSort (key · ≤ key ·))
  | value => value

/-- The kinds of values: what is sent, and what comes back. A tree gives its elements in the order of the keys. -/
def kinds : List (String × Value × Value) := [("Array", texts, texts), ("List", texts, texts), ("HashMap", entries, sorted entries), ("HashSet", texts, sorted texts),
  ("TreeMap", entries, sorted entries), ("TreeSet", texts, sorted texts), ("Page", page, page)]

test "with an instance into which the compiler does not see" do
  for (kind, sent, expected) in kinds do
    for (how, upgrades) in [("in messages", 0), ("in an upgrade", 2)] do step s!"{kind}, {how}" do
      let c ← deploy Unspecialized
      ask c s!"set{kind}" [sent]
      for _ in [0:upgrades] do upgrade c
      let answer ← ask c s!"get{kind}" []
      -- A hash table has an order of its own.
      check (if kind.startsWith "Hash" then answer.map sorted else answer) == [expected]

test "with an instance that is an argument" do
  for name in ["numbers", "hashed", "bytes"] do step name do
    check (← ask (← deploy Unspecialized) name [.nat n]) == [.nat n]

/-
A large page that never changes, beside pages whose names strangers choose.
-/
import IC
import Shared.Pages
open IC IC.Http

/-- Only a query can answer with so much. -/
@[get "/files/application-0123456789abcdef0123456789abcdef.js"] def application : Response := .text ("".pushn 'x' 2_500_000)
@[get "/files/{name}"] def file (name : String) : Response := .text s!"This is {name}."

/-- Names that leave the way to the one of the large page after `k` letters, each at another bit. -/
def neighbours (k : Nat) : List String :=
  let name := "application-0123456789abcdef0123456789abcdef.js"
  let start := (name.take k).toString
  let next := (name.toList[k]?.getD 'a').toNat
  (start :: [64, 32, 16, 8, 4, 2, 1].map fun bit => start.push (Char.ofNat (next ^^^ bit))).filter (· != "")
@[update] def ask (first last : Nat) : Update Unit := do
  for k in [first:last] do for name in neighbours k do Shared.ask s!"/files/{Path.encode name}"

export_canister

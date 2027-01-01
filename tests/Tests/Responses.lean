/-
What gateways accept. In `responses/examples.txt` there are requests, responses and hash trees, and what DFINITY's libraries say of them, which gateways use.
`responses/responses.rs` has written them. The functions that the theorems are about have to say the same.
-/
import IC.Agent.Certificate
import IC.Http.Coverage
import IC.Http.Sound
import Tests.Signatures
import Lean.Data.Json

namespace Tests.Responses
open IC IC.Http IC.Http.Internal Lean

/-- A line of the file with a request and the response to it. -/
private structure Example where
  method : String
  url : String
  sent : String
  /-- The segments of its path. -/
  parts : List String
  status : Nat
  headers : Array (String × String)
  body : String
  /-- What the proof covers: `everything`, only the `response`, or `nothing`. -/
  covered : String
  parameters : Option (List String) := none
  /-- The hashes of the expression, the request and the response. -/
  hashes : List String
  labels : List String
  accepted : Bool
  deriving FromJson

/-- What is different, if anything is. -/
private def compare (tree : HashTree) (x : Example) : Except String Unit := do
  let [expression, sent, answer] := x.hashes.map Signatures.unhex | throw "three hashes"
  let request : Request := { method := x.method, url := x.url, body := x.sent.toUTF8 }
  let response : Response := { status := x.status.toUInt16, headers := x.headers, body := x.body.toUTF8 }
  unless request.path? == some x.parts do throw s!"the path is {request.path?}, and not {x.parts}"
  let coverage : Coverage := { parameters := x.parameters.getD [] }
  let q := Coverage.request x.method (coverage.queryText request.parts.2) request.body
  unless q.bytes == sent do throw "the hash of the request"
  if x.covered == "everything" then
    let e := Digest.of coverage.expression.toUTF8
    let r := Coverage.response coverage.expression response
    unless e.bytes == expression do throw "the hash of the expression"
    unless r.bytes == answer do throw "the hash of the response"
    unless accepts tree x.parts x.labels e q r == x.accepted do throw s!"accepted: {x.accepted}"
  else
    -- Laconic makes no such proofs. The theorem `Site.expression_only` says that nobody can pass one off as its own: such a proof has to show its expression.
    let shown := nearest tree x.labels (places x.parts) && has (x.labels.map (·.toUTF8) ++ [expression]) tree
    if x.covered == "nothing" then unless shown == x.accepted do throw s!"accepted: {x.accepted}"
    if x.accepted && !shown then throw "accepted, and the tree does not show the expression"

def examples : IO Unit := do
  let mut tree := HashTree.empty
  let mut accepted := 0
  let mut refused := 0
  for line in ← IO.FS.lines "Tests/responses/examples.txt" do
    let json ← IO.ofExcept (Json.parse line)
    if let .ok hex := json.getObjValAs? String "tree" then
      tree ← IO.ofExcept do HashTree.ofCbor (← Cbor.decode (Signatures.unhex hex))
    else
      let x : Example ← IO.ofExcept (fromJson? json)
      if let .error wrong := compare tree x then throw <| .userError s!"{wrong}: {line}"
      if x.accepted then accepted := accepted + 1 else refused := refused + 1
  unless accepted == 122 && refused == 238 do throw <| .userError s!"the file has {accepted} examples that are accepted, and {refused} that are refused"

end Tests.Responses

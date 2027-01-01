import IC

/-! What tests of web pages look at in a canister. Each canister that imports this has these methods. -/

namespace Shared

open IC IC.Http IC.Http.Internal

/-- Asks for a page, as the gateway does for a visitor if there is no proof. -/
def ask (url : String) : Update Unit := discard <| answerUpdate { method := "GET", url }

/-- All requests that a tree has an answer for, by the labels of their place. -/
def requestsIn : {n : Nat} → Folder n → List (List String × Option ByteArray)
  | 0, _ => []
  | n + 1, t => (CertifiedMap.toList (t : Folder.Map n)).flatMap fun (label, node) => match node with
    | .entry (.page _ answers) => answers.toList.map fun (request, _) => ([label], some request.bytes)
    | .entry .byUpdate => [([label], none)]
    | .folder below => (requestsIn below).map fun (labels, request) => (label :: labels, request)

/-- What is wrong with the proofs: pages that are something else by now, and others than those that are kept. There should be nothing. -/
def mistakes : Read (List String) := do
  let s ← server
  let pages ← s.pages.get
  let mut found := []
  let mut expected := Std.HashSet.ofList (requestsIn s.always.site)
  let mut sum := 0
  for (key, page) in ← kept.get do
    sum := sum + page.reads
    expected := expected.insertMany (key.requests.map fun request => (key.place.labels, some request.bytes))
    let path := if key.place.all then key.place.path ++ ["no such page", "at all"] else key.place.path
    let name := s!"{path.toText}?{key.query}"
    unless ← page.watch.isWaiting do found := s!"{name} waits for no change" :: found
    match ← s.routes.make path key.query, pages.site.get? key.place with
    | some made, some (.page _ answers) =>
      let now := Coverage.response made.coverage.expression made.response
      unless key.requests.all fun request => (answers[request]?).any (·.response == now) do found := s!"{name} is out of date" :: found
    | _, _ => found := s!"{name} has no entry" :: found
  for request in requestsIn pages.site do unless expected.contains request do found := s!"{request.1} should not be there" :: found
  if (← reads.get) != sum then found := s!"they have read {sum} variables and entries, and not {← reads.get}" :: found
  return found

@[query] def findMistakes : Query (List String) := mistakes
/-- How many pages have a proof that they can lose. -/
@[query] def proofs : Query Nat := return (← kept.get).size
/-- What a visitor has to see now: the status of the page and its text. -/
@[query] def pageNow (url : String) : Query (Nat × String) := do
  let request : Request := { method := "GET", url }
  let some path := request.path? | fail "the path is no text"
  let some page ← (← server).routes.make path request.parts.2 | fail "an update call makes this page"
  return (page.response.status.toNat, String.fromUTF8! page.response.body)
@[update] def setLimits (pages reads proof work workAgain workOfAll patience ofMessage : Nat) : Update Unit :=
  limits.set { pages, reads, proof, work, workAgain, workOfAll, patience, ofMessage }

/-- Gives cycles away, until the canister can spend so many. -/
@[update] def leave (cycles : Nat) : Update Unit := do discard <| burnCycles ((← liquidCycleBalance) - cycles)

end Shared

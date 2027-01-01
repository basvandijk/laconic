/-
Random trees of random pages, which change as visitors come and variables change. Whoever asks has to get the right page, whatever a dishonest node does.
-/
import IC.Http.Pages
import IC.Http.Sound
import Tests.Pages
import Std.Data.TreeMap

namespace Tests.Places
open IC IC.Http IC.Http.Internal

/-- What a function shows with these arguments, or `none` if it says that there is nothing. `version` counts the changes of its variables. -/
private def shows (r : Route) (arguments : List (String × Option String)) (version : Nat) : Option Response :=
  if !arguments.isEmpty && hash (r.function, arguments) % 4 == 0 then none else some (.text s!"{r.function} {arguments} {version}")

/-- A page, and where it stands. -/
private structure Page where
  place : Place
  query : String
  coverage : Coverage
  response : Response

/-- What the canister shows at an address. -/
private def page? (t : Routes) (path : Path) (query : String) (version : Nat) : Option Page := do
  let (r, arguments) ← t.page? path query
  let query := r.coverage.queryText query
  match shows r arguments version with
  | some response => return { place := t.place r path, query, coverage := r.coverage, response }
  | none =>
    let below := t.routes.findSome? fun r => do
      guard (r.isRest && r.method == "GET")
      shows r (withFields (← r.fits path) []) version
    return { place := { path }, query, coverage := r.coverage, response := below.getD Routes.nothing }

/-- A path that often fits. -/
private def anyPath (patterns : List (List Piece)) : Gen Path := do
  let some pattern := patterns[← below patterns.length]? | return [""]
  let path ← pattern.flatMapM fun
    | .text s => return [s]
    | .parameter _ => return [← pick #["a", "b", "c"]]
    | .rest => do times (← below 3) (pick #["a", "b", "c"])
  let path := if ← once 8 then path.dropLast else path
  return if path.isEmpty || (← once 8) then path ++ [""] else path

/-- Does the function get what the query string has for its parameters? -/
private def getsAll (t : Routes) (path : Path) (query : String) : Bool := match t.page? path query, t.find "GET" path with
  | some (r, arguments), some (r', inPath) => r.function == r'.function && (withFields inPath []).isPrefixOf arguments &&
    r.fields.all fun name => arguments.lookup name == (withFields inPath (fields query)).lookup name
  | none, none => true
  | _, _ => false

/-- All that gateways can be made to accept for this request, with the header that says what is covered. -/
private def accepted (site : Site) (coverages : List Coverage) (method : String) (path : Path) (query : String) : Except String (List (Coverage × Digest)) := do
  let some (labels, .page expression answers) := site.find path | return []
  coverages.filterMapM fun coverage => do
    let request := Coverage.request method (coverage.queryText query)
    let some answer := answers[request]? | return none
    unless Digest.of coverage.expression.toUTF8 == expression do return none
    let tree := site.witness path request
    unless tree.digest == (toHashTree site).digest && accepts tree path labels expression request answer.response do throw "the proof is not accepted"
    return some (coverage, answer.response)

def trees : Gen (Option String) := do
  let patterns := (← times (1 + (← below 6)) Pages.anyPattern).eraseDups
  let t := Routes.of (← patterns.mapM fun path => do
    let fields ← pick #[[], [], ["q"], ["q", "r"]]
    return {
      function := Pages.written path
      method := "GET"
      path
      fields := if path.contains .rest then [] else fields
      code := fun _ _ => .error ("", "") })
  let wrong (what : String) := some s!"{t.routes.map (·.function)}: {what}"
  let some always := (if valid : t.Valid then some (Pages.start valid) else none) | return wrong "not valid"
  -- Some pages never change, and have their proofs from the start on.
  let isConstant (r : Route) := r.fields.isEmpty && hash r.function % 3 == 0 && t.withoutParameters.any (·.path == r.path)
  let add (pages : Pages t) (key : Key) (page : Page) := pages.add key page.coverage page.response
  let mut always := always
  for r in t.routes do if isConstant r then
    if let (some key, some response) := (Key.of? r.mark "", shows r [] 0) then always := always.add key r.coverage response
  let mut pages := always
  let mut kept : Std.TreeMap Key Page := {}
  let mut version := 1
  let mut visited := []
  for _ in [0:4 + (← below 12)] do
    let path ← anyPath patterns
    let query ← pick #["", "q=1", "x=2&q=1", "q=2&r=", "Q=1"]
    if ← once 3 then
      -- A variable has changed, which some of the pages have read.
      version := version + 1
      for key in kept.keys do if ← once 2 then
        kept := kept.erase key
        pages := pages.remove always key
    else
      let some (r, _) := t.page? path query | return wrong s!"{path.toText}: no function"
      let some page := page? t path query version | return wrong s!"{path.toText}: no page"
      if isConstant r && page.place == r.mark then continue
      let some key := Key.of? page.place page.query | return wrong s!"{path.toText}: no key"
      if kept.contains key then continue
      pages := add pages key page
      kept := kept.insert key page
      visited := (path, query) :: visited
      unless (pages.site.find path).isSome do return wrong s!"{path.toText}: nothing found after a visit"
  -- The tree is the same as one that never had the other pages.
  let root := (toHashTree pages.site).digest
  unless (toHashTree (kept.foldl add always).site).digest == root do return wrong "another tree, if the pages are added"
  unless (toHashTree (kept.keys.foldl (·.copy pages ·) always).site).digest == root do return wrong "another tree, if the pages are copied"
  let coverages := (t.routes.map (·.coverage.parameters)).eraseDups.map fun parameters => { parameters : Coverage }
  for (path, query) in visited ++ (← times 20 (return (← anyPath patterns, ← pick #["", "q=1", "Q=1&x=2", "r=&q=2", "q=2&r="]))) do
    let some (r, arguments) := t.page? path query | return wrong s!"{path.toText}: no function"
    unless getsAll t path query do return wrong s!"{path.toText}?{query}: the function gets only {arguments}"
    let method ← pick #["GET", "HEAD"]
    let all ← match accepted pages.site coverages method path query with
      | .ok all => pure all
      | .error e => return wrong s!"{path.toText}: {e}"
    let some page := page? t path query 0 | return wrong s!"{path.toText}: no page"
    -- The page that the canister has made for this key, which has to be the one of this address, as the variables were then
    let some key := Key.of? page.place page.query | return wrong s!"{path.toText}: no key"
    -- The page of `/b/*` needs another entry for `/b/a`, if the mark of `/b/a/{x}` is in the way.
    let right? := if isConstant r && page.place == r.mark then shows r arguments 0 else (kept[key]?).map (·.response)
    let address := s!"{method} {path.toText}?{query}"
    match right?, all with
    | none, [] => pure ()
    | none, _ => return wrong s!"{address}: accepted, and there is no proof for it"
    | some _, [] => return wrong s!"{address}: refused"
    | some right, all => unless all.all fun (coverage, answer) => answer == Coverage.response coverage.expression right do
        return wrong s!"{address}: another page is accepted"
  return none

/-! One entry is enough for all pages of a function with `*`, if nobody else answers there or is nearer. -/

private def site (functions : List (String × String)) : Routes := Routes.of (functions.map fun (method, path) =>
  { function := path, method, path := (Piece.ofText path).toOption.get!, code := fun _ _ => .error ("", "") })
/-- Where the page for this path stands. -/
private def placeOf (t : Routes) (path : Path) : Option Place := (t.find "GET" path).map fun (r, _) => t.place r path

private def shop := site [("GET", "/"), ("GET", "/docs/me"), ("GET", "/docs/{x}/edit"), ("POST", "/docs/{x}/{y}"), ("GET", "/docs/*"), ("GET", "/{user}/notes"), ("GET", "/*")]
#guard placeOf shop ["docs", "me"] == some { path := ["docs", "me"] }
#guard placeOf shop ["docs", "me", "too"] == some { path := ["docs", "me", "too"] } -- `/docs/{x}/edit` has its mark where this entry would be.
#guard placeOf shop ["nobody"] == some { path := ["nobody"] } -- And `/{user}/notes` where that of `/*` would be.
#guard shop.withoutParameters.map (·.function) == ["/", "/docs/me"]

private def blog := site [("GET", "/"), ("GET", "/docs/me"), ("POST", "/docs/{x}"), ("GET", "/docs/old/*"), ("GET", "/docs/{x}/*"), ("GET", "/*")]
#guard placeOf blog ["docs", "old", "b"] == some { path := ["docs", "old"], all := true }
#guard placeOf blog ["docs", "a", "b"] == some { path := ["docs", "a"], all := true }
#guard placeOf blog ["b", "c"] == some { path := [], all := true }
#guard placeOf blog ["docs"] == some { path := ["docs"] } -- `/docs/{x}/*` has its mark below it.
#guard blog.withoutParameters.map (·.function) == ["/", "/docs/me", "/docs/old/*", "/*"]

end Tests.Places

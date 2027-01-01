import IC.Http.Keep
import IC.Base64
import IC.Entry

/-!
Answers the requests of browsers.

A query makes the page, and sends it with a proof that all nodes of the subnet have made the same one. If there is no proof for it, the gateway asks
again with an update call, which makes the page too, and certifies its hash for those who come later (`IC.Http.Keep`).
-/

namespace IC.Http.Internal

private def useUpdate : Reply := { status_code := 426, upgrade := some true }

/-- A list of texts in CBOR. -/
private def cbor (texts : List String) : ByteArray :=
  texts.foldl (fun bytes text => HashTree.pushHead 3 text.utf8ByteSize bytes ++ text.toUTF8) (HashTree.pushHead 4 texts.length ⟨#[0xd9, 0xd9, 0xf7]⟩)

/-- The hash of a request for a page. -/
private def Routes.hash (t : Routes) (path : Path) (request : Request) : Digest :=
  let coverage := ((t.find "GET" path).map (·.1.coverage)).getD {}
  Coverage.request request.method (coverage.queryText request.parts.2) request.body

/-- The method `http_request`. -/
def answerQuery (request : Request) : Query Reply := do
  unless ["GET", "HEAD"].contains request.method do return useUpdate
  let some path := request.path? | return useUpdate
  -- No longer path has a proof, and the work of looking for one grows with the square of its length.
  if path.length > Path.maxDepth then return useUpdate
  let s ← server
  let hash := s.routes.hash path request
  let some proof ← certified? (s.pages.revealOnly (·.site.witness path hash))
    -- Where all nodes run this, or another canister asks, there is no certificate.
    | return ((← s.routes.make path request.parts.2).map (Reply.of ·.response)).getD useUpdate
  -- Without an entry the page would be made in vain.
  let some (labels, .page _ answers) := proof.value.site.find path | return useUpdate
  let some answer := answers[hash]? | return useUpdate
  if proof.witness.size > (← limits.get).proof then return useUpdate
  let some page ← s.routes.make path request.parts.2 | return useUpdate
  let expression := page.coverage.expression
  -- They are the same. Should this library have a mistake, then the page takes an update call, and gateways need not refuse it.
  if !page.constant && Coverage.response expression page.response != answer.response then return useUpdate
  let field (name : String) (bytes : ByteArray) := s!"{name}=:{Base64.encode bytes}:"
  let certificate := s!"{field "certificate" proof.certificate}, {field "tree" proof.witness}, {field "expr_path" (cbor ("http_expr" :: labels))}, version=2"
  let reply := Reply.of page.response
  return { reply with headers := reply.headers ++ #[(Coverage.header, expression), ("IC-Certificate", certificate)] }

/-- Gateways call without a signature, for everybody. So `@[inspect_message]` is not asked about the requests of browsers. -/
def orOfBrowser (accept : AsyncM .inspect Bool) : AsyncM .inspect Bool := do
  if (← calledMethod) == "http_request_update" then return true else accept

/-- Does the request bring something that is not the fields of a form, such as files or JSON? -/
private def hasOtherBody (request : Request) : Bool := !request.body.isEmpty && (request.header? "content-type").any fun type =>
  ((type.splitOn ";").headD "").trimAscii.toString.toLower != "application/x-www-form-urlencoded"

/-- The method `http_request_update`. -/
def answerUpdate (request : Request) : Update Reply := do
  let s ← server
  let reply ← answer s
  s.renew
  checkSize request.parts.1 reply
  return reply
where
  answer (s : Server) : Update Reply := do
    let some path := request.path? | return .of (.text "The path is not text.\n" (status := 400))
    let t := s.routes
    let method := if request.method == "HEAD" then "GET" else request.method
    let some (r, inPath) := t.find method path
      | let methods := t.methodsOf path
        if methods.isEmpty then return .of (← missing t path)
        return { Reply.of (.text "This page has other methods.\n" (status := 405)) with headers := #[("allow", ", ".intercalate methods)] }
    if r.isPage then return ← page s path
    let arguments := withFields inPath (if method == "GET" then queryOf request else formOf request ++ queryOf request)
    let isOther := method != "GET" && hasOtherBody request
    -- A function whose fields can all be missing would run as if nothing had been sent, and lose it.
    if isOther && !r.fields.isEmpty && !r.takesRequest then return .of noForm
    match r.run arguments request with
    | .ok (.update run) =>
      -- This is not the site's own page for what is not there, since a mistake in that one would undo what this function has changed.
      let response := ((← run).getD Routes.nothing).fresh
      if 300 ≤ response.status && response.status < 400 then
        if let some (_, address) := response.headers.find? (·.1.toLower == "location") then s.expect address
      return .of response
    | .ok (.page ..) => page s path -- never
    | .error (name, message) =>
      if (inPath.lookup name).isSome then return .of (← missing t path)
      return .of (if isOther && (arguments.lookup name).isNone then noForm else wrong message)
  wrong (message : String) : Response := (Response.text message (status := 400)).fresh
  noForm : Response := .text (status := 415)
    "This page reads the fields of a form, and no files or JSON. A form leaves out `enctype`, and a script sends `new URLSearchParams(new FormData(form))`.\n"
  page (s : Server) (path : Path) : Update Reply := do
    -- If the page has a proof, the query did not use it because it is too long.
    let isLong ← s.isLong path (s.routes.hash path request)
    if isLong then s.forgetEmpty
    let some (response, isAlways) ← s.keep path request.parts.2 | return .of (← missing s.routes path)
    if isAlways && (Reply.of response).size > largest then
      -- Only a query can send it, so the proof has to become short again in any case. Then the browser asks once more.
      if isLong then s.startAgain
      return .of (Response.redirect path.toText).fresh
    return .of response
  /-- The answer for a path at which there is nothing. -/
  missing (t : Routes) (path : Path) : Update Response := do
    for (r, code) in t.below path request do
      let response? ← match code with
        | .ok (.page _ make) => (make : Update _)
        | .ok (.update run) => run
        | .error (name, message) => pure (if r.inPath.contains name then none else some (wrong message))
      if let some response := response? then return response.fresh
    return Routes.nothing

end IC.Http.Internal

import IC.Http.Route
import IC.Entry

/-!
Answers the requests of browsers.

A query asks the gateway for an update call, which makes the page: all nodes of the subnet agree on it, so it needs no proof.
-/

namespace IC.Http.Internal

initialize routes : IO.Ref Routes ← IO.mkRef {}

/-- What a canister with pages does at its start, before its own code. -/
def start (all : List Route) : Write Unit := routes.set (Routes.of all)

/-- The method `http_request`. -/
def answerQuery (_ : Request) : Query Reply := return { status_code := 426, upgrade := some true }

/-- Gateways call without a signature, for everybody. So `@[inspect_message]` is not asked about the requests of browsers. -/
def orOfBrowser (accept : AsyncM .inspect Bool) : AsyncM .inspect Bool := do
  if (← calledMethod) == "http_request_update" then return true else accept

/-- Does the request bring something that is not the fields of a form, such as files or JSON? -/
private def hasOtherBody (request : Request) : Bool := !request.body.isEmpty && (request.header? "content-type").any fun type =>
  ((type.splitOn ";").headD "").trimAscii.toString.toLower != "application/x-www-form-urlencoded"

/-- The method `http_request_update`. -/
def answerUpdate (request : Request) : Update Reply := do
  let reply ← answer
  -- An update call can answer with 2 MiB.
  if reply.size > 2_090_000 then fail s!"the page {request.parts.1} has {reply.size} bytes with its headers, and an update call can answer with 2 MiB at most"
  return reply
where
  answer : Update Reply := do
    let some path := request.path? | return .of (.text "The path is not text.\n" (status := 400))
    let t ← routes.get
    let method := if request.method == "HEAD" then "GET" else request.method
    let some (r, inPath) := t.find method path
      | let methods := t.methodsOf path
        if methods.isEmpty then return .of (← missing t path)
        return { Reply.of (.text "This page has other methods.\n" (status := 405)) with headers := #[("allow", ", ".intercalate methods)] }
    let arguments := withFields inPath (if method == "GET" then queryOf request else formOf request ++ queryOf request)
    let isOther := method != "GET" && hasOtherBody request
    -- A function whose fields can all be missing would run as if nothing had been sent, and lose it.
    if isOther && !r.fields.isEmpty && !r.takesRequest then return .of noForm
    match r.run arguments request with
    | .ok (.update run) =>
      -- This is not the site's own page for what is not there, since a mistake in that one would undo what this function has changed.
      return .of ((← run).getD Routes.nothing).fresh
    | .ok (.page constant make) =>
      let some response ← make | return .of (← missing t path)
      return .of (if constant then response else response.fresh)
    | .error (name, message) =>
      if (inPath.lookup name).isSome then return .of (← missing t path)
      return .of (if isOther && (arguments.lookup name).isNone then noForm else wrong message)
  wrong (message : String) : Response := (Response.text message (status := 400)).fresh
  noForm : Response := .text (status := 415)
    "This page reads the fields of a form, and no files or JSON. A form leaves out `enctype`, and a script sends `new URLSearchParams(new FormData(form))`.\n"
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

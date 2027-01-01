import IC.Candid.Derive
import IC.Http.Html
import IC.Http.Path
import Lean.Data.Json.FromToJson
import Lean.Data.Json.Parser

/-!
Requests and responses, as HTTP gateways hand them to canisters.
-/

namespace IC.Http

/-- A request of a browser. -/
structure Request where
  method : String
  /-- The path, and what comes after a `?`. -/
  url : String
  headers : Array (String × String) := #[]
  body : ByteArray := .empty
  deriving CandidType

/-- An answer for a browser. -/
structure Response where
  status : UInt16 := 200
  headers : Array (String × String) := #[]
  body : ByteArray := .empty
  deriving Inhabited, DecidableEq

/-- The fields of a form, or those behind a `?`: `[("q", "a b")]` for `q=a+b`. A value is `none` if it is not text once it is decoded. -/
def Internal.fields (text : String) : List (String × Option String) :=
  (text.splitToList (· == '&')).filterMap fun field =>
    let (name, value) := match field.splitToList (· == '=') with
      | [] => ("", "")
      | name :: rest => (name, "=".intercalate rest)
    if field.isEmpty then none else return (← Path.decode? name (plus := true), Path.decode? value (plus := true))

private def Internal.texts (fields : List (String × Option String)) : List (String × String) := fields.filterMap fun (name, value?) => value?.map (name, ·)

/-- In JSON, a principal is the text that people write. -/
instance : Lean.ToJson Principal := ⟨fun p => .str (toString p)⟩
instance : Lean.FromJson Principal where
  fromJson? j := do
    let text ← j.getStr?
    let some p := Principal.ofText? text | throw s!"{text.quote} is no principal"
    return p

namespace Request

/-- What the url has before and after the first `?`. -/
def parts (r : Request) : String × String :=
  let url := (r.url.splitToList (· == '#')).headD ""
  match url.splitToList (· == '?') with
  | [] => ("", "")
  | path :: rest => (path, "?".intercalate rest)

/-- The path, or `none` if it is not text once it is decoded. -/
def path? (r : Request) : Option Path := Path.ofText? r.parts.1

/-- The fields behind the `?`, and those of a form that was sent, with `none` for what is no text. -/
def _root_.IC.Http.Internal.queryOf (r : Request) : List (String × Option String) := Internal.fields r.parts.2
def _root_.IC.Http.Internal.formOf (r : Request) : List (String × Option String) := (String.fromUTF8? r.body |>.map Internal.fields).getD []

/-- What comes after the `?`: `[("q", "a b")]` for `?q=a+b`. -/
def query (r : Request) : List (String × String) := Internal.texts (Internal.queryOf r)

/-- The fields of a form that was sent. Some can have the same name, such as the boxes of a group. -/
def form (r : Request) : List (String × String) := Internal.texts (Internal.formOf r)

/-- The body as JSON, or what is wrong with it: `request.json? NewTodo`. `deriving Lean.FromJson` lets a type have it. -/
def json? (r : Request) (α : Type) [Lean.FromJson α] : Except String α := do
  let some text := String.fromUTF8? r.body | throw "the body is not text"
  Lean.fromJson? (← Lean.Json.parse text)

/-- The first header with this name. Capital letters do not matter. -/
def header? (r : Request) (name : String) : Option String := (r.headers.find? (·.1.toLower == name.toLower)).map (·.2)

end Request

/-! ## Responses -/

namespace Response

/-- The response with one more header, such as `.header "cache-control" "max-age=3600"`. Gateways refuse a response with a line feed or the like in a
header, so there is a space in its place. -/
def header (r : Response) (name value : String) : Response :=
  { r with headers := r.headers.push (name, value.map fun c => if c < ' ' || c == '\x7f' then ' ' else c) }

private def withType (type : String) (body : ByteArray) (status : UInt16 := 200) : Response := { status, body : Response }.header "content-type" type

/-- A page of HTML: `.html html!"<h1>Hello, {name}!</h1>"`. -/
def html (page : Html) (status : UInt16 := 200) : Response := withType "text/html; charset=utf-8" page.text.toUTF8 status
/-- A text of any type: `.text "h1 { color: teal }" (type := "text/css")`. -/
def text (body : String) (status : UInt16 := 200) (type := "text/plain") : Response := withType s!"{type}; charset=utf-8" body.toUTF8 status
/-- A value as JSON: `.json (← todos.get)`. `deriving Lean.ToJson` lets a type have it. -/
def json [Lean.ToJson α] (a : α) (status : UInt16 := 200) : Response := withType "application/json" (Lean.toJson a).compress.toUTF8 status
/-- Bytes of any type, such as `"image/png"`. -/
def file (type : String) (body : ByteArray) : Response := withType type body
/-- Sends the browser to another page, which it asks for with `GET`. For an address with values in it there is `url!`. The status 301 says that the page
has moved for ever. -/
def redirect (to : String) (status : UInt16 := 303) : Response := { status, headers := #[("location", Path.encodeText to)] }

/-- Gateways keep a page for the next visitors, for 10 seconds if it does not say how long. Then somebody would not see what they have just written.
So a page that can change says `no-cache`, unless its author has chosen something else with `.header "cache-control" "…"`. -/
def fresh (r : Response) : Response := if r.headers.any (·.1.toLower == "cache-control") then r else r.header "cache-control" "no-cache"

/-- `html!"…"` can stand where a response is expected. -/
instance : Coe Html Response := ⟨(html ·)⟩

/-- `#eval` shows a `Response` as a browser gets it. -/
instance : Repr Response where
  reprPrec r _ := "\n".intercalate <| toString r.status :: (r.headers.toList.map fun (name, value) => s!"{name}: {value}") ++
    ["", (String.fromUTF8? r.body).getD s!"({r.body.size} bytes)"]

end Response
end IC.Http

namespace IC.Http.Internal

/-- What the methods `http_request` and `http_request_update` answer. -/
structure Reply where
  status_code : UInt16
  headers : Array (String × String) := #[]
  body : ByteArray := .empty
  /-- The gateway shall call `http_request_update` with the same request, and take that answer. -/
  upgrade : Option Bool := none
  deriving CandidType

/-- Is this a header of the proof? Gateways do not count the one with the certificate as a part of the response, and may refuse two with the expression. So
what an author writes there, such as the headers of another canister's answer, is left out. -/
def isOfProof (header : String) : Bool := ["ic-certificate", "ic-certificateexpression"].contains header.toLower

def Reply.of (r : Response) : Reply := { status_code := r.status, headers := r.headers.filter (!isOfProof ·.1), body := r.body }

/-- The bytes that count for the system's limits. -/
def Reply.size (r : Reply) : Nat := r.headers.foldl (fun n (name, value) => n + name.utf8ByteSize + value.utf8ByteSize) r.body.size

end IC.Http.Internal

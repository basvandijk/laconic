/-
A web site with pages of all kinds.
-/
import IC
open IC IC.Http

structure Entry where
  time : Nat
  text : String
  deriving CandidType

structure Change where
  text : String
  isLoud : Option Bool
  deriving Lean.FromJson, Lean.ToJson

inductive Color where
  | red | green
  deriving Repr

instance : ToString Color := ⟨fun | .red => "red" | .green => "green"⟩
instance : FromText Color := ⟨fun | "red" => some .red | "green" => some .green | _ => none⟩

state entries : Array Entry := #[]
state users : Std.TreeMap String String := {}
state isOpen : Bool := true
state settings : String × Bool := ("plain", true)
certified state motto : String := "no motto yet"
stable state log : StableArray String

/-! ## Pages that show variables -/

/-- What helps a page, guards a method or is one can have this type too. -/
def count : View Nat := return (← entries.get).size
def whileOpen : View Unit := do unless ← isOpen.get do fail "closed"

@[get "/"] def home : View Response := do
  return html!"<!DOCTYPE html>
<title>{← motto.get}</title>
<p>{← count} entries, {← log.size} changes, by {← canisterSelf}</p>
<form method='post'><input name='text'><input name='pieces' type='number'><input name='wrapped' type='checkbox'></form>
<ul>{(← entries.get).map fun e => html!"<li>{e.text}</li>"}</ul>
<ol>{(← users.get).keysArray.map fun name => html!"<li><a href='/users/{name}'>{name}</a><a href='{url!"/search?user={name}"}'></a></li>"}</ol>"

@[get "/entries/{number}"] def entry (number : Nat) (big : Option Bool) : View (Option Response) := do
  let some e := (← entries.get)[number]? | return none
  return some (if big == some true then html!"<h1>{e.text}</h1>" else html!"<p>{e.text}</p>")

@[get "/users/{name}"] def user (name : String) : View (Option Response) := do
  let some text ← users.get? name | return none
  return some (.json (Lean.Json.mkObj [("name", name), ("text", text)]))
@[get "/search"] def search (user : Option String) (exact : Bool) (limit : Option Nat) : View Response := do
  return .text s!"{user.map fun name => (name, exact)}, {limit}: {← user.bindM (users.get? ·)}"

/-- Whoever writes a text chooses what is in this header. -/
@[get "/last"] def last : View Response := return (Response.text "the last one").header "x-last" (((← entries.get).back?.map (·.text)).getD "")
@[get "/log"] def changes : View Response := return .json (← log.toArray)
@[get "/broken"] def broken : View Response := do if ← isOpen.get then fail "this page is broken" else return .text "repaired"
@[get "/large"] def large (size : Nat) : Response := .text ("".pushn 'x' size)

/-! ## Pages that are always the same -/

@[get "/users/me"] def me : Response := .text "you"
@[get "/rate"] def rate (source target : String) : Option Response := do
  return .text (← [(("ICP", "EUR"), "4.20"), (("ICP", "USD"), "4.60")].lookup (source, target))
@[get "/colors/{c}"] def color (c : Color) (other : Option Color) : Response := .text s!"{c} and {other}"
@[get "/who/{id}"] def who (id : Principal) (n : Int) : Response := .text s!"{id} {n}"
@[get "/style.css"] def style : Response := (Response.text "h1 { color: teal }" (type := "text/css")).header "cache-control" "max-age=3600"
@[get "/favicon.ico"] def icon : Response := .file "image/x-icon" (include_bytes "../../logo/favicon.ico")
@[get "/old"] def old : Response := .redirect "/search?limit=2" (status := 301)
@[get "/docs/*"] def docs : Response := .text "a page of the docs"
@[get "/docs/{name}/edit"] def edit (name : String) : Response := .text s!"edit {name}"
/-- There is nothing here. Then the nearest page for many paths is shown, and not the one above. -/
@[get "/docs/old/edit"] def editOld : Option Response := none
@[get "/docs/{n}/parts/*"] def parts (n : Nat) : Response := .text s!"parts of {n}"
@[get "/hello/{name}"] def hello (name : String) : Response := .text s!"hello {name}"
@[get "/files/{i}"] def file (i : Nat) : Option Response := if i == 1 then some (.text "the first file") else none
/-- It also answers for a path that has a function of its own, if that one has nothing there. -/
@[get "/files/*"] def files (token : String) (page : Option Nat) : Update Response := return .text s!"{token} {page}" (status := 404)

/-! ## What an update call does -/

@[post "/"] def write (text : String) (pieces : Option Nat) (wrapped : Bool) : Update Response := do
  whileOpen
  entries.modify (·.push { time := ← time, text := s!"{text}, {pieces.getD 1} pieces, wrapped: {wrapped}" })
  log.push "an entry"
  return .redirect "/"
@[post "/entries/{number}"] def change (number : Nat) (text : String) : Update (Option Response) := do
  log.push s!"entry {number}"
  if number ≥ (← count) then return none
  entries.modify (·.modify number ({ · with text }))
  return some (.redirect url!"/entries/{number}")
@[put "/entries/{number}"] def replace (number : Nat) (request : Request) : Update Response := do
  let .ok change := request.json? Change | return .text "this is no change" (status := 400)
  entries.modify (·.modify number ({ · with text := if change.isLoud == some true then change.text.toUpper else change.text }))
  return .json change
@[delete "/entries/{number}"] def remove (number : Nat) : Update Response := do
  entries.modify (·.eraseIdxIfInBounds number)
  return { status := 204 }
@[patch "/motto"] def setMotto (text : String) : Write Response := do
  motto.set text
  return .text "changed"
/-- It is for everybody, so nobody can be known here. -/
@[get "/caller"] def whoAsks : Update Response := return .text s!"{← caller}, {(← time) != 0}"
@[get "/never"] def never : Update (Option Response) := return none
@[get "/echo/*"] def echo (request : Request) : Update Response := do
  return .text s!"{request.method} {request.url} {request.path?} {request.query} {request.header? "X-Test"}"
@[get "/*"] def missing : View Response := return .html html!"<h1>Nothing here</h1><p>{← count} entries</p>" (status := 404)

/-- Each field can be missing. -/
@[post "/settings"] def set (look : Option String) (isLoud : Bool) (n : Option Nat) : Update Response := do
  settings.set (look.getD "nothing", isLoud)
  return .text s!"{n}"
@[get "/settings"] def theSettings : View Response := return .text s!"{← settings.get}"
/-- It can read more than its field, and needs that one nevertheless. -/
@[post "/notes"] def note (text : String) (request : Request) : Update Response := return .text s!"{text}, {request.form.length} fields"

/-! ## Methods -/

@[update] def setUser (name text : String) : Update Unit := users.insert name text
@[update] def removeUser (name : String) : Update Unit := users.erase name
@[update] def setOpen (yes : Bool) : Update Unit := isOpen.set yes
@[query] def number : View Nat := count
@[query (guard := whileOpen)] def guarded : Query Nat := count
/-- No browser has an identity, and this is not asked about them. -/
@[inspect_message] def notAnonymous : Inspect Bool := return !(← caller).isAnonymous

export_canister

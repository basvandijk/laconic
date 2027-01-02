import IC.Http.Message
import IC.View
import IC.Principal

/-!
Which function answers which requests, and with which arguments.
-/

namespace IC.Http

/-! ## Arguments -/

/-- A type whose values can stand in the address of a page, or in a form: `@[get "/colors/{c}"] def show (c : Color) : …`. In a link,
`<a href='/colors/{c}'>`, its `ToString` has to write what this reads. -/
class FromText (α : Type) where
  ofText? : String → Option α

instance : FromText String := ⟨some⟩
instance : FromText Nat := ⟨fun t => if t.all Char.isDigit then t.toNat? else none⟩
instance : FromText Int := ⟨fun t => if t.all fun c => c.isDigit || c == '-' then t.toInt? else none⟩
/-- `on` is what a browser sends for a checkbox. -/
instance : FromText Bool := ⟨fun | "true" | "on" => some true | "false" => some false | _ => none⟩
instance : FromText Principal := ⟨fun t => (Principal.ofText? t)⟩

/-- A type of a function's parameter that is in a request. An `Option` can be missing there. -/
class Parameter (α : Type) where
  ofText? : Option String → Option α

instance (priority := low) [FromText α] : Parameter α := ⟨(· >>= FromText.ofText?)⟩
/-- If a field is left empty, a browser sends an empty text. For an `Option` that is as if nothing were sent. -/
instance [FromText α] : Parameter (Option α) := ⟨fun
  | none | some "" => some none
  | some t => (FromText.ofText? t).map some⟩
/-- For a checkbox that is not checked, a browser sends nothing. -/
instance : Parameter Bool := ⟨fun | none => some false | some t => FromText.ofText? t⟩

end IC.Http

namespace IC.Http.Internal

/-! ## Functions -/

/-- What a function does for a request. If the response is `none`, there is nothing at this path. -/
inductive Code where
  /-- It makes a page, which reads variables at most. With `constant` it does not read any. -/
  | page (constant : Bool) (make : View (Option Response))
  /-- An update call runs it. -/
  | update (run : AsyncM .update (Option Response))

/-- A function that can answer requests. -/
class Handler (φ : Type) where
  /-- The code, for the names of its parameters. An error has the name of an argument, and says what is wrong with it. -/
  code (f : φ) (names : List String) (argument? : String → Option String) (request : Request) : Except (String × String) Code

/-- What a visitor reads if the field has a value that the function's type does not allow. -/
def notPossible (name : String) : String := s!"\"{name}\" has a value that is not possible.\n"

namespace Handler

instance : Handler Response := ⟨fun r _ _ _ => .ok (.page true (return some r))⟩
instance : Handler (Option Response) := ⟨fun r _ _ _ => .ok (.page true (return r))⟩
instance : Handler (View Response) := ⟨fun x _ _ _ => .ok (.page false (some <$> x))⟩
instance : Handler (View (Option Response)) := ⟨fun x _ _ _ => .ok (.page false x)⟩
instance : Handler (AsyncM .update Response) := ⟨fun x _ _ _ => .ok (.update (some <$> x))⟩
instance : Handler (AsyncM .update (Option Response)) := ⟨fun x _ _ _ => .ok (.update x)⟩
instance : Handler (Write Response) := ⟨fun x _ _ _ => .ok (.update do let r ← x; return some r)⟩
instance : Handler (Write (Option Response)) := ⟨fun x _ _ _ => .ok (.update do let r ← x; return r)⟩

instance (priority := high) [Handler φ] : Handler (Request → φ) := ⟨fun f names argument? request => code (f request) (names.drop 1) argument? request⟩

instance [Parameter α] [Handler φ] : Handler (α → φ) where
  code f
    | [], _, _ => .error ("", "") -- never
    | name :: names, argument?, request => match Parameter.ofText? (argument? name) with
      | some a => code (f a) names argument? request
      | none => .error (name, if (argument? name).isSome then notPossible name else s!"\"{name}\" is missing.\n")

end Handler

/-- The arguments in the path, and the fields behind the `?` or in a form, of which the value is `none` if it is not text. -/
def withFields (inPath : List (String × String)) (fields : List (String × Option String)) : List (String × Option String) :=
  inPath.map (fun (name, value) => (name, some value)) ++ fields

/-! ## Routes -/

/-- A segment in the pattern of a path. -/
inductive Piece where
  | text (segment : String)
  /-- An argument of the function: `{name}`. -/
  | parameter (name : String)
  /-- `*`, at the end: this path and all below it that have no page of their own. They all have the same page. -/
  | rest
  deriving DecidableEq, Repr, Inhabited

namespace Piece

/-- The pattern in `"/users/{name}"`, which is written as people read it, and not as in a URL. -/
def ofText (text : String) : Except String (List Piece) := do
  unless text.startsWith "/" do throw "a path begins with `/`"
  let segments := (text.drop 1).toString.splitToList (· == '/')
  if segments.length > Path.maxDepth then throw s!"a path has at most {Path.maxDepth} parts"
  let last := segments.length - 1
  let pieces ← (segments.zip (List.range segments.length)).mapM fun (segment, i) => do
    if segment == "*" then if i == last then return rest else throw "`*` stands at the end"
    if segment.startsWith "{" && segment.endsWith "}" then
      let name := ((segment.drop 1).dropEnd 1).toString
      if name.isEmpty then throw "`{}` needs the name of a parameter"
      unless name.contains '{' || name.contains '}' do return parameter name
    if segment.contains '{' then throw s!"a parameter is a whole part of the path, so `{segment}` cannot be one"
    if segment.toList.any ("{}*?#%".toList.contains ·) then throw s!"`{segment}` cannot be a part of a path"
    if segment.isEmpty && i != last then throw "`//` cannot be in a path"
    if ["<$>", "<*>", ".", ".."].contains segment then throw s!"`{segment}` cannot be a part of a path"
    if segment.startsWith ":" || segment.startsWith "<" && segment.endsWith ">" then throw s!"a parameter is written `\{name}`, and not `{segment}`"
    return .text segment
  if let "api" :: version :: _ := segments then
    if ["v2", "v3", "v4"].contains version then
      throw s!"gateways keep `/api/{version}` for the interface of the Internet Computer, so no request for this path reaches the canister"
  return pieces

end Piece

/-- A function that answers some requests, which `@[get "/users/{name}"]` and the like make of it. -/
structure Route where
  function : String
  method : String
  path : List Piece
  /-- The function's parameters behind the `?`, or in a form. -/
  fields : List String := []
  /-- Does it take the whole request, and so perhaps also its body? -/
  takesRequest : Bool := false
  /-- Is its code a `Code.page`? To see that in `code` would run what the author has written for the types of the arguments. -/
  isPage : Bool := false
  code : (String → Option String) → Request → Except (String × String) Code

/-- What a canister answers. The routes for all paths below another one come last, and the longest of them first, as it is the nearest. -/
structure Routes where
  routes : List Route := []
  deriving Inhabited

namespace Route

/-- The arguments in the path, if it fits. -/
def fits (r : Route) (path : Path) : Option (List (String × String)) := go r.path path
where
  go : List Piece → Path → Option (List (String × String))
    | [], [] => some []
    | [.rest], _ => some []
    | .text s :: pieces, s' :: path => if s == s' then go pieces path else none
    -- `/users/` is not the page of somebody without a name.
    | .parameter name :: pieces, s :: path => if s.isEmpty then none else return (name, Path.value s) :: (← go pieces path)
    | _, _ => none

/-- The code for these arguments. An error has the name of one of them, and says what is wrong with it. -/
def run (r : Route) (arguments : List (String × Option String)) (request : Request) : Except (String × String) Code :=
  match r.fields.find? fun name => arguments.lookup name matches some none with
  | some name => .error (name, notPossible name)
  | none => r.code (fun name => (arguments.lookup name).join) request

def isRest (r : Route) : Bool := r.path.contains .rest

/-- The names of the parameters in its path. -/
def inPath (r : Route) : List String := r.path.filterMap fun | .parameter name => some name | _ => none

end Route

namespace Routes

/-- What a canister without a page for `/*` answers for a path that has no page. -/
def nothing : Response := .text "There is no such page.\n" (status := 404)

def of (routes : List Route) : Routes :=
  let hasRest := routes.any fun r => r.method == "GET" && r.path == [.rest]
  let forNothing : Route := { function := "IC.Http", method := "GET", path := [.rest], isPage := true, code := fun _ _ => .ok (.page true (return some nothing)) }
  let (below, exactly) := (if hasRest then routes else routes ++ [forNothing]).partition (·.isRest)
  -- `/users/me` comes before `/users/{name}`.
  { routes := (exactly.mergeSort fun a b => rank a ≤ rank b) ++ below.mergeSort fun a b =>
      a.path.length > b.path.length || a.path.length == b.path.length && rank a ≤ rank b }
where
  rank (r : Route) : List Nat := r.path.map fun | .text _ => 0 | _ => 1

/-- The route for a request, and its arguments in the path. -/
def find (t : Routes) (method : String) (path : Path) : Option (Route × List (String × String)) :=
  t.routes.findSome? fun r => do
    guard (r.method == method)
    return (r, ← r.fits path)

/-- What the functions for `/*` and the like do for a path that has no page of its own, the nearest one first, with what is behind the `?`. -/
def below (t : Routes) (path : Path) (request : Request) : List (Route × Except (String × String) Code) := t.routes.filterMap fun r => do
  guard (r.isRest && r.method == "GET")
  return (r, r.run (withFields (← r.fits path) (queryOf request)) request)

/-- The methods that this path has, without those of `/*`. -/
def methodsOf (t : Routes) (path : Path) : List String :=
  ((t.routes.filter fun r => r.path != [.rest] && (r.fits path).isSome).map (·.method)).eraseDups

end Routes
end IC.Http.Internal

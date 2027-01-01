import Lean
import IC.Http.Serve
import IC.Candid.Derive
import IC.Meta.Html

/-!
Web pages: functions that answer the requests of browsers.

    @[get "/"] def home : View Response := do …
    @[get "/users/{name}"] def profile (name : String) : View (Option Response) := do …
    @[post "/"] def write (text : String) : Update Response := do …
-/

namespace IC.Http

/-- Answers `GET` for a path with a page: `@[get "/"]`, `@[get "/users/{name}"]`, or `@[get "/*"]` for all paths that have no page. The other parameters of
the function are behind the `?`. The type of the function says what the page depends on:

* `Response`: on nothing but its parameters. A query answers, with a proof.
* `View Response`: also on variables of the canister. A query answers, with a proof.
* `Update Response`: on whatever an update call can do, also the time. Each visit is an update call.

With `Option Response`, `none` means that there is nothing here. Then the page for `/*` is shown, or a plain text if the function has the type `Update`.

When a variable changes that a page has read, the page loses its proof in the same message. So the canister never has a proof of an old page. But a query
asks one node, which can show a page that is up to five minutes old. A page whose address has no parameters gets a new proof right after the change, in a
message of its own. If its code fails, the change stays nevertheless. Other pages wait for their next visitor, who waits for an update call. -/
syntax (name := Attribute.httpGet) "get " str : attr
/-- Answers `POST` for a path, with an update call. The parameters of the function that are not in the path are fields of the form. In the text of a
`<textarea>`, browsers end each line with `\r\n`. If the answer is a `.redirect` to a page of this canister, the page mostly has its proof by the time the
browser asks for it. -/
syntax (name := Attribute.httpPost) "post " str : attr
/-- Answers `PUT` for a path, with an update call. -/
syntax (name := Attribute.httpPut) "put " str : attr
/-- Answers `PATCH` for a path, with an update call. -/
syntax (name := Attribute.httpPatch) "patch " str : attr
/-- Answers `DELETE` for a path, with an update call. -/
syntax (name := Attribute.httpDelete) "delete " str : attr

end IC.Http

namespace IC.Http.Internal

open Lean Elab Meta

/-- A function that answers requests. -/
structure PageEntry where
  function : Name
  method : String
  pattern : String
  path : List Piece
  /-- The names of its parameters, and of those among them that are not in the path. -/
  parameters : List String
  fields : List String
  /-- Those of the fields that a request must have. -/
  needed : List String
  /-- Does it depend on variables and its address alone? -/
  isPage : Bool
  deriving Inhabited

initialize pageEntries : SimplePersistentEnvExtension PageEntry (Array PageEntry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun entries => entries.foldl (· ++ ·) #[] }

/-- What a parameter is called in an address. If the function does not use it, Lean's linter asks for `_name`, which is `{name}` in the path nevertheless. -/
private def parameterName (path : List Piece) (name : Name) : String :=
  let name := IC.Candid.Derive.lastPart name.eraseMacroScopes
  let short := (name.drop 1).toString
  if name.startsWith "_" && path.contains (.parameter short) then short else name

/-- Whether a function that gives `τ` makes a page, which shows variables at most, or is an update call. `none` if it can be neither. -/
private def isPage? (τ : Expr) : MetaM (Option Bool) := do
  let response := mkConst ``Response
  let option ← mkAppM ``Option #[response]
  for page in [response, option, ← mkAppM ``View #[response], ← mkAppM ``View #[option]] do if ← isDefEq τ page then return some true
  if ← isDefEq (← inferType τ) (.sort 1) <&&> return (← synthInstance? (mkApp (mkConst ``Handler) τ)).isSome then return some false
  return none

private def check (function : Name) (method attr : String) (path : List Piece) : MetaM (List String × List String × List String × Bool) := do
  let info ← getConstInfo function
  withReducible <| forallTelescopeReducing info.type fun xs τ => do
    let mut names := []
    let mut fields := []
    let mut needed := []
    let inPath := path.filterMap fun | .parameter name => some name | _ => none
    if let some name := inPath.find? (inPath.count · > 1) then throwError "`{attr}`: the path has two parameters `{name}`"
    let some isPage ← isPage? τ | do
      if let some inside ← withDefault (unfoldDefinition? τ) then if (← isPage? inside).isSome then
        throwError "`{attr}`: the type{indentExpr τ}\nstands for{indentExpr inside}\nWrite this one, or make an `abbrev` of the `def`, so that Lean sees through it"
      if method != "GET" then
        throwError "`{attr}`: the function must give code of the type `Update Response` or `Update (Option Response)`, and not{indentExpr τ}"
      if let .app m _ := τ then if ← withDefault (isDefEq m (mkConst ``Read)) <||> withDefault (isDefEq m (mkConst ``Query)) then
        throwError "`{attr}`: code of the type{indentExpr τ}\ncan depend on more than the canister's variables, such as the time or the caller. A page that shows only variables has the type `View Response`, and any other the type `Update Response`"
      throwError "`{attr}`: the function must give a `Response`, or code of the type `View Response` or `Update Response`, or one of these with `Option Response`, and not{indentExpr τ}"
    unless info.levelParams.isEmpty do throwError "`{attr}`: the function has universe parameters, so it is not one function"
    if isPage && method != "GET" then
      throwError "`{attr}`: a `{method}` changes something, so its function has the type `Update Response`"
    for x in xs do
      let decl ← x.fvarId!.getDecl
      let name := parameterName path decl.userName
      if !decl.binderInfo.isExplicit then throwError "`{attr}`: the parameter `{name}` is implicit, so a request cannot have it"
      names := names ++ [name]
      if ← isDefEq decl.type (mkConst ``Request) then
        if isPage then
          throwError "`{attr}`: a page that shows variables depends on nothing else in the request than its address. Take single parameters, which are in the path or behind the `?`, or make the page an `Update Response`"
        continue
      -- Lean calls it `a` in `Nat → Response`, and `x` in `(_ : Nat)`. A parameter that a macro has named like this cannot be told from that.
      if decl.userName.hasMacroScopes && (name == "a" || name == "x") && !inPath.contains name then
        throwError "`{attr}`: the parameter of the type{indentExpr decl.type}\nhas no name, so a request cannot have it. Write `(name : …) → …`, with the name that it has in the path, behind the `?` or in a form"
      if decl.type.isOptParam then
        throwError "`{attr}`: the parameter `{name}` has a default value, which a request would not use. Give it the type `Option`, and write `{name}.getD …` in the function"
      let some parameter ← synthInstance? (← mkAppM ``Parameter #[decl.type]) |
        throwError "`{attr}`: the parameter `{name}` has the type{indentExpr decl.type}\nwhich has no `FromText` instance, so it cannot be in the address of a page or in a form"
      if inPath.contains name then
        if decl.type.isAppOf ``Option then throwError "`{attr}`: the parameter `{name}` is in the path, so it is never missing. It cannot be an `Option`"
      else
        -- Gateways refuse the text that says what a proof covers if it has other letters.
        if isPage && !name.all fun c => c.isAlphanum && c.val < 128 || c == '-' then
          throwError "`{attr}`: the parameter `{name}` stands behind the `?`, where a page that shows variables can have only names of letters, digits and `-`. Give it another name, such as `pageSize` or `«page-size»`, or make the page an `Update Response`"
        fields := fields ++ [name]
        if parameter.isAppOf ``instParameterOfFromText then needed := needed ++ [name]
    for name in inPath do unless names.contains name do throwError "`{attr}`: the function has no parameter `{name}`"
    if path.contains .rest && !fields.isEmpty && isPage then
      throwError "`{attr}`: the page is the same for all paths, so it cannot have the parameter `{fields.head!}`"
    return (names, fields, needed, isPage)

/-- `attr` is the word that authors write. Lean knows the attribute as `name`, since another package could have one that is called `get`. -/
private def register (name : Name) (attr method : String) : IO Unit :=
  registerBuiltinAttribute {
    name
    descr := s!"answers `{method}` for a path"
    add := fun function stx scope => do
      unless scope == .global do throwError "a page is for everybody, so `@[{attr}]` cannot be local"
      let some pattern := stx[1].isStrLit? | throwUnsupportedSyntax
      let path ← match Piece.ofText pattern with
        | .ok path => pure path
        | .error e => throwErrorAt stx[1] "{e}"
      -- Lean has said what is wrong with the type of the function.
      if (← getConstInfo function).type.hasSorry then return
      let (parameters, fields, needed, isPage) ← MetaM.run' (check function method s!"@[{attr} \"{pattern}\"]" path)
      modifyEnv fun env => pageEntries.addEntry env { function, method, pattern, path, parameters, fields, needed, isPage } }

initialize
  register `httpGet "get" "GET"
  register `httpPost "post" "POST"
  register `httpPut "put" "PUT"
  register `httpPatch "patch" "PATCH"
  register `httpDelete "delete" "DELETE"

/-- Does the function take the whole request? Then nobody knows what it reads. -/
def PageEntry.takesRequest (e : PageEntry) : Bool := e.parameters.any fun name => !e.fields.contains name && !e.path.contains (.parameter name)

/-- The route of a page. -/
def PageEntry.route (e : PageEntry) : Command.CommandElabM Term := do
  let path ← e.path.toArray.mapM fun
    | .text s => `(IC.Http.Internal.Piece.text $(quote s))
    | .parameter s => `(IC.Http.Internal.Piece.parameter $(quote s))
    | .rest => `(IC.Http.Internal.Piece.rest)
  `({ function := $(quote (toString (privateToUserName e.function))), method := $(quote e.method), path := [$path,*], fields := $(quote e.fields),
      takesRequest := $(quote e.takesRequest), isPage := $(quote e.isPage),
      code := IC.Http.Internal.Handler.code $(mkCIdent e.function) $(quote e.parameters) })

/-- Two pages for the same requests are a mistake. -/
def checkPages (all : Array PageEntry) : Command.CommandElabM Unit := do
  let mut seen : Std.HashMap String PageEntry := {}
  for e in all do
    let shape := e.method ++ " " ++ "/".intercalate (e.path.map fun | .text s => s | .parameter _ => "{}" | .rest => "*")
    if let some other := seen[shape]? then
      throwError "`{privateToUserName other.function}` and `{privateToUserName e.function}` both answer `{e.method}` for the path `{e.pattern}`"
    seen := seen.insert shape e

/-- Can a link to this path lead to this function? In the path, `{}` stands for a value. -/
private def PageEntry.fits (e : PageEntry) (path : Path) : Bool := go e.path path
where
  go : List Piece → Path → Bool
    | [], [] => true
    | [.rest], _ => true
    | .text s :: pieces, part :: path => (part == s || (part.splitOn "{}").length > 1) && go pieces path
    | .parameter _ :: pieces, part :: path => part != "" && go pieces path
    | _, _ => false

/-- Is there the number 404 in this definition, or in one of the program that it uses? -/
private partial def says404 (definitions : Std.HashMap Name ConstantInfo) (name : Name) : StateM NameSet Bool := do
  if (← get).contains name then return false
  modify (·.insert name)
  -- The code of a `partial` function is in the second one.
  [name, Compiler.mkUnsafeRecName name].anyM fun name => do
    let some value := definitions[name]?.bind (·.value? (allowOpaque := true)) | return false
    if (value.find? (· matches .lit (.natVal 404))).isSome then return true
    value.getUsedConstants.anyM (says404 definitions)

register_option linter.pages : Bool := {
  defValue := true
  descr := "warns of links that lead nowhere, and of forms that no function takes" }

/-- `f` for `f._unary` and the like, which Lean makes of a recursive function. -/
private partial def written (name : Name) : Name := if name.isInternalDetail then written name.getPrefix else name

/-- The notes of `html!` and `url!` in a definition of the program, as `noteOf` in IC/Meta/Html.lean writes them, and one for each `.redirect "/…"`. -/
private def notesOf (value : Expr) : BaseIO (List String) := do
  let notes ← IO.mkRef #[]
  value.forEach' fun e => do
    if e.isAppOfArity ``Html.withLinks 2 || e.isAppOfArity ``Path.withLink 2 then
      if let .lit (.strVal text) := e.appFn!.appArg! then notes.modify (· ++ text.splitOn "\n")
    else if e.isAppOfArity ``Response.redirect 2 then
      if let .lit (.strVal address) := e.appFn!.appArg! then
        -- With another status, such as 307, a browser can send there what it has sent here.
        let isSeeOther := (e.appArg!.find? (· matches .lit (.natVal 303))).isSome
        notes.modify (·.push s!"{if isSeeOther then "link\tGET" else "part\t*"}\t{address}")
    return true
  return (← notes.get).toList.eraseDups

/-- Warns of links that lead nowhere, and of forms and their fields that no function takes, but only of what is certainly wrong. The definitions have the
names that authors know, which are others for private ones. -/
def checkLinks (all : Array PageEntry) (definitions : Array (Name × ConstantInfo)) : Command.CommandElabM Unit := do
  unless linter.pages.get (← getOptions) do return
  -- A page for `/*` that never says 404 is one for all addresses, such as that of a program in the browser. With the request it can look at the address.
  let byName := Std.HashMap.ofList (definitions.toList.map fun (_, info) => (info.name, info))
  let all := all.filter fun e => e.path != [.rest] || e.takesRequest || !((says404 byName e.function).run {}).1
  let mut seen : Std.HashSet (Name × String) := {}
  for (name, info) in definitions do
    let some value := if info.isTheorem then none else info.value? (allowOpaque := true) | continue
    for note in ← notesOf value do
      let name := written (privateToUserName name)
      if seen.contains (name, note) then continue
      seen := seen.insert (name, note)
      let kind :: method :: address :: fields := note.splitOn "\t" | continue
      unless ["*", "GET", "POST"].contains method do
        unless kind != "start" || method == "DIALOG" || (method.splitOn "{}").length > 1 do
          warn m!"`{name}` has a form with `method='{method.toLower}'`. Browsers know only `get` and `post` there, and send `GET` instead. Take a `@[post …]`, or send the request from a script"
        continue
      -- A form without an address is sent to that of its page, with `POST` also to what is behind the `?` there.
      let page? := if address.isEmpty then all.find? fun e => e.method == "GET" && privateToUserName e.function == name else none
      if address.isEmpty && page?.isNone then continue
      let address := page?.elim address fun page => "/".intercalate ("" :: page.path.map fun | .text s => s | _ => "{}")
      unless address.startsWith "/" && !address.startsWith "//" do continue
      let request : Request := { method, url := address }
      let some path := request.path? | continue
      let query := request.query.map (·.1) ++ page?.elim [] (·.fields)
      let functions := all.filter fun e => (method == "*" || e.method == method) && e.fits path
      let address := address.replace "{}" "{…}"
      let some function := functions[0]? |
        if kind == "start" && method == "POST" then warn m!"`{name}` has a form for `POST {address}`, which no function answers"
        else if kind != "field" && kind != "form" then warn m!"`{name}` leads to `{address}`, and there is no page at this address"
        continue
      let its := privateToUserName function.function
      match kind with
      | "field" =>
        unless functions.any fun e => e.takesRequest || fields.all e.fields.contains do
          let field := fields.headD ""
          warn <| m!"`{name}` has a form for `{method} {address}` with the field `{field}`, and " ++
            if function.path.contains (.parameter field) then m!"`{its}` takes its parameter `{field}` from the path" else m!"`{its}` has no parameter of this name"
      | "start" =>
        if method == "GET" && page?.isNone then
          if let some field := query.head? then
            warn m!"`{name}` has a form for `GET {address}`. Browsers drop what follows the `?` there, and send only the fields of the form. Write `<input type='hidden' name='{field}' value='…'>` instead"
      | "link" | "form" =>
        let given := if kind == "form" && method == "GET" then fields else fields ++ query
        unless given.any (fun name => (name.splitOn "{}").length > 1) || functions.any (·.needed.all given.contains) do
          let missing := (function.needed.filter (!given.contains ·)).headD ""
          warn <| if kind == "form" then m!"`{name}` has a form for `{method} {address}` without the field `{missing}`, which `{its}` needs"
            else m!"`{name}` leads to `{address}` without `{missing}`, which `{its}` needs: `{(address.splitOn "#").headD ""}{if query.isEmpty then "?" else "&"}{missing}=…`"
      | _ => pure ()
where
  warn (message : MessageData) : Command.CommandElabM Unit := do Linter.logLint linter.pages (← getRef) message

end IC.Http.Internal

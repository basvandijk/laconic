/-
Mistakes in the functions of web pages, and what Lean says to them.
-/
import IC
open IC IC.Http

namespace Tests.PagesRejected

state n : Nat := 0
structure Odd where x : Nat

/-! ## Paths -/

/-- error: a path begins with `/` -/
#guard_msgs in
@[get "home"] def relative : Response := .text ""
/-- error: `//` cannot be in a path -/
#guard_msgs in
@[get "/a//b"] def double : Response := .text ""
/-- error: `*` stands at the end -/
#guard_msgs in
@[get "/*/b"] def inside : Response := .text ""
/-- error: `..` cannot be a part of a path -/
#guard_msgs in
@[get "/a/../b"] def up : Response := .text ""
/-- error: `a?b` cannot be a part of a path -/
#guard_msgs in
@[get "/a?b"] def question : Response := .text ""
/-- error: `{}` needs the name of a parameter -/
#guard_msgs in
@[get "/users/{}"] def nameless : Response := .text ""
/-- error: a parameter is written `{name}`, and not `:name` -/
#guard_msgs in
@[get "/users/:name"] def colon (name : String) : Response := .text name
/-- error: a parameter is written `{name}`, and not `<name>` -/
#guard_msgs in
@[get "/users/<name>"] def angle (name : String) : Response := .text name
/-- error: a parameter is a whole part of the path, so `{name}.png` cannot be one -/
#guard_msgs in
@[get "/files/{name}.png"] def part (name : String) : Response := .text name
/-- error: a parameter is a whole part of the path, so `{x}-{y}` cannot be one -/
#guard_msgs in
@[get "/p/{x}-{y}"] def two (x y : String) : Response := .text (x ++ y)
/-- error: gateways keep `/api/v2` for the interface of the Internet Computer, so no request for this path reaches the canister -/
#guard_msgs in
@[get "/api/v2/status"] def api : Response := .text ""
/-- error: a path has at most 32 parts -/
#guard_msgs in
@[get "/1/2/3/4/5/6/7/8/9/10/11/12/13/14/15/16/17/18/19/20/21/22/23/24/25/26/27/28/29/30/31/32/33"] def deep : Response := .text ""

/-! ## Parameters -/

/-- error: `@[get "/users/{name}"]`: the function has no parameter `name` -/
#guard_msgs in
@[get "/users/{name}"] def unknown (nam : String) : Response := .text nam
/-- error: `@[get "/u/{x}/{x}"]`: the path has two parameters `x` -/
#guard_msgs in
@[get "/u/{x}/{x}"] def twice (x : Nat) : Response := .text s!"{x}"
/-- error: `@[get "/u/{x}"]`: the parameter `x` is in the path, so it is never missing. It cannot be an `Option` -/
#guard_msgs in
@[get "/u/{x}"] def neverMissing (x : Option Nat) : Response := .text s!"{x}"
/-- error: `@[get "/a"]`: the parameter `x` has the type
  Odd
which has no `FromText` instance, so it cannot be in the address of a page or in a form -/
#guard_msgs in
@[get "/a"] def noText (x : Odd) : Response := .text s!"{x.x}"
/-- error: `@[get "/a"]`: the parameter `x` is implicit, so a request cannot have it -/
#guard_msgs in
@[get "/a"] def implicit {x : Nat} : Response := .text s!"{x}"
/-- error: `@[get "/a"]`: the parameter `page` has a default value, which a request would not use. Give it the type `Option`, and write `page.getD …` in the function -/
#guard_msgs in
@[get "/a"] def withDefault (page : Nat := 1) : Response := .text s!"{page}"
/-- error: `@[get "/a"]`: the parameter `page_size` stands behind the `?`, where a page that shows variables can have only names of letters, digits and `-`. Give it another name, such as `pageSize` or `«page-size»`, or make the page an `Update Response` -/
#guard_msgs in
@[get "/a"] def underscore (page_size : Nat) : View Response := return .text s!"{page_size}"
/-- error: `@[get "/*"]`: the page is the same for all paths, so it cannot have the parameter `x` -/
#guard_msgs in
@[get "/*"] def all (x : Nat) : Response := .text s!"{x}"
/-- error: `@[get "/a"]`: a page that shows variables depends on nothing else in the request than its address. Take single parameters, which are in the path or behind the `?`, or make the page an `Update Response` -/
#guard_msgs in
@[get "/a"] def whole (r : Request) : View Response := return .text r.url
/-- error: `@[get "/a"]`: the parameter of the type
  Option Bool
has no name, so a request cannot have it. Write `(name : …) → …`, with the name that it has in the path, behind the `?` or in a form -/
#guard_msgs in
@[get "/a"] def byPatterns : Option Bool → Response
  | some true => .text "yes"
  | _ => .text "no"
/-- error: `@[post "/a"]`: the parameter of the type
  Bool
has no name, so a request cannot have it. Write `(name : …) → …`, with the name that it has in the path, behind the `?` or in a form -/
#guard_msgs in
@[post "/a"] def formByPatterns : Bool → Update Response := fun _ => return .text ""
/-- error: `@[get "/a/{b}"]`: the parameter of the type
  Nat
has no name, so a request cannot have it. Write `(name : …) → …`, with the name that it has in the path, behind the `?` or in a form -/
#guard_msgs in
@[get "/a/{b}"] def unused (b : String) (_ : Nat) : Response := .text b

/-! ## What the function gives -/

/-- error: `@[get "/a"]`: the function must give a `Response`, or code of the type `View Response` or `Update Response`, or one of these with `Option Response`, and not
  String -/
#guard_msgs in
@[get "/a"] def text : String := ""
/-- error: `@[get "/a"]`: code of the type
  Query Response
can depend on more than the canister's variables, such as the time or the caller. A page that shows only variables has the type `View Response`, and any other the type `Update Response` -/
#guard_msgs in
@[get "/a"] def asQuery : Query Response := return .text ""
/-- error: `@[get "/a"]`: code of the type
  Read Response
can depend on more than the canister's variables, such as the time or the caller. A page that shows only variables has the type `View Response`, and any other the type `Update Response` -/
#guard_msgs in
@[get "/a"] def asRead : Read Response := return .text ""
/-- error: `@[post "/a"]`: a `POST` changes something, so its function has the type `Update Response` -/
#guard_msgs in
@[post "/a"] def promise : View Response := return .text ""
/-- error: `@[post "/a"]`: the function must give code of the type `Update Response` or `Update (Option Response)`, and not
  Update Unit -/
#guard_msgs in
@[post "/a"] def noAnswer (x : Nat) : Update Unit := n.set x
def Page := View Response
/-- error: `@[get "/a"]`: the type
  Page
stands for
  View Response
Write this one, or make an `abbrev` of the `def`, so that Lean sees through it -/
#guard_msgs in
@[get "/a"] def hidden : Page := (return .text "" : View Response)
def Form := Update (Option Response)
/-- error: `@[post "/a"]`: the type
  Form
stands for
  Update (Option Response)
Write this one, or make an `abbrev` of the `def`, so that Lean sees through it -/
#guard_msgs in
@[post "/a"] def hiddenForm : Form := (return none : Update (Option Response))
/-- error: `@[get "/a"]`: the type
  OptionT View Response
stands for
  View (Option Response)
Write this one, or make an `abbrev` of the `def`, so that Lean sees through it -/
#guard_msgs in
@[get "/a"] def perhaps : OptionT View Response := failure
/-- error: Type mismatch
  time
has type
  Read Time
but is expected to have type
  View ?m.1 -/
#guard_msgs in
@[get "/clock"] def clock : View Response := return .text s!"{← time}"
/-- error: Application type mismatch: The argument
  toString "<b>" ++ toString name ++ toString "</b>"
has type
  String
but is expected to have type
  Html
in the application
  @Response.html (toString "<b>" ++ toString name ++ toString "</b>") -/
#guard_msgs in
@[get "/text"] def noHtml (name : String) : Response := .html s!"<b>{name}</b>"
/-- error: `@[get "/a"]`: the function has universe parameters, so it is not one function -/
#guard_msgs in
@[get "/a"] def many.{u} (_ : PUnit.{u + 1}) : Response := .text ""
/-- error: a page is for everybody, so `@[get]` cannot be local -/
#guard_msgs in
@[local get "/a"] def localPage : Response := .text ""
-- Lean makes a variable of the name that it does not know.
/-- error: Invalid dotted identifier notation: The expected type of `.text`
  Responze
is not of the form `C ...` or `... → C ...` where C is a constant
---
error: `@[get "/a"]`: the function must give a `Response`, or code of the type `View Response` or `Update Response`, or one of these with `Option Response`, and not
  Responze -/
#guard_msgs in
@[get "/a"] def misspelled (x : Nat) : Responze := .text s!"{x}"
-- Lean has said what is wrong with the type, and there is no second message.
/-- error: Function expected at
  Respons
but this term has type
  ?m.1

Note: Expected a function because this term is being applied to the argument
  e

Hint: The identifier `Respons` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement. -/
#guard_msgs in
@[get "/a"] def unfinished (x : Nat) : View (Respons e) := return .text s!"{x}"

/-! ## Several of them -/

@[get "/"] def home : View Response := return .text s!"{← n.get}"
@[query] def http_request (x : Nat) : Query Nat := return x
/-- error: `Tests.PagesRejected.http_request` cannot be the method `http_request`, which answers for the web pages, such as `Tests.PagesRejected.clock`. `@[get "/path"]` makes a page of a function -/
#guard_msgs in
export_canister

/-! The library certifies the pages, so the program cannot use the system's timer and the certified data in ways of its own. Each of these mistakes is found
before the last one. -/

@[global_timer] def tick : Async Unit := n.modify (· + 1)
/-- error: `Tests.PagesRejected.tick` cannot be the canister's `@[global_timer]`: the system has one timer for a canister, and here `setTimer`, `setInterval`, `@[every]`, certified data or a web page needs it (see `Tests.PagesRejected.clock`). Use `setTimer` instead, which takes a delay, not a time -/
#guard_msgs in
export_canister

@[update] def setData : Update Unit := do n.modify (· + 1); setCertifiedData .empty
/-- error: `Tests.PagesRejected.setData` sets the certified data, which has the proofs of the web pages, such as `Tests.PagesRejected.clock`: one would undo what the other does. Use `certified state` instead -/
#guard_msgs in
export_canister

certified "http_assets" state files : Nat := 0
/-- error: the certified variable `Tests.PagesRejected.files` has the label "http_assets", under which gateways look for the proofs of web pages, such as `Tests.PagesRejected.clock`. `certified "other" state` gives it another -/
#guard_msgs in
export_canister

certified "http_expr" state expressions : Nat := 0
/-- error: the certified variable `Tests.PagesRejected.expressions` has the label "http_expr", under which gateways look for the proofs of web pages, such as `Tests.PagesRejected.clock`. `certified "other" state` gives it another -/
#guard_msgs in
export_canister

@[get "/ok/{x}"] def one (x : Nat) : Response := .text s!"{x}"
@[get "/ok/{y}"] def other (y : String) : Response := .text y
/-- error: `Tests.PagesRejected.one` and `Tests.PagesRejected.other` both answer `GET` for the path `/ok/{y}` -/
#guard_msgs in
export_canister

end Tests.PagesRejected

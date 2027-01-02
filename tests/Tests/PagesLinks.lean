/-
Links that lead nowhere, and forms that no function takes: what `export_canister` says about them.
-/
import IC
open IC IC.Http

/-! A page for all addresses can say that there is nothing. Then a link to nowhere is still a mistake, unless this page looks at the address. -/

namespace Tests.PagesLinks.Alone

def nothing : Response := .text "There is nothing" (status := 404)

open Lean Elab.Command in
/-- Exports a canister with this page and one that has a link, and forgets both. -/
elab "export_with " page:command : command => withoutModifyingEnv do
  elabCommand (← `(@[get "/"] def $(mkIdent `home) : Response := html!"<a href='/nowhere'>x</a>"))
  elabCommand page
  elabCommand (← `(export_canister))

/-- warning: `Tests.PagesLinks.Alone.home` leads to `/nowhere`, and there is no page at this address

Note: This linter can be disabled with `set_option linter.pages false` -/
#guard_msgs in
export_with @[get "/*"] def missing : View Response := return nothing

/-- warning: `Tests.PagesLinks.Alone.home` leads to `/nowhere`, and there is no page at this address

Note: This linter can be disabled with `set_option linter.pages false` -/
#guard_msgs in
export_with @[get "/*"] def missing : Update Response := return nothing

-- The same, if Lean has another name for it, or its code is in another definition.
/-- warning: `Tests.PagesLinks.Alone.home` leads to `/nowhere`, and there is no page at this address

Note: This linter can be disabled with `set_option linter.pages false` -/
#guard_msgs in
export_with @[get "/*"] private def missing : Response := .text "There is nothing" (status := 404)

private def hidden (text : String) : Response := .text text (status := 404)
partial def until_ (n : Nat) : Response := if n > 9 then .text "There is nothing" (status := 404) else until_ (n + 1)
def down (n : Nat) : Response := if n = 0 then .text "There is nothing" (status := 404) else down (n / 2)
termination_by n

/-- warning: `Tests.PagesLinks.Alone.home` leads to `/nowhere`, and there is no page at this address

Note: This linter can be disabled with `set_option linter.pages false` -/
#guard_msgs in
export_with @[get "/*"] def missing : Response := hidden "There is nothing"

/-- warning: `Tests.PagesLinks.Alone.home` leads to `/nowhere`, and there is no page at this address

Note: This linter can be disabled with `set_option linter.pages false` -/
#guard_msgs in
export_with @[get "/*"] def missing : Response := until_ 0

/-- warning: `Tests.PagesLinks.Alone.home` leads to `/nowhere`, and there is no page at this address

Note: This linter can be disabled with `set_option linter.pages false` -/
#guard_msgs in
export_with @[get "/*"] def missing : Response := down 7

#guard_msgs in
export_with @[get "/*"] def missing : View Response := return .text "a program for all addresses"

#guard_msgs in
export_with @[get "/*"] def missing (request : Request) : Update Response := return if request.url == "/nowhere" then .text "here" else nothing

end Tests.PagesLinks.Alone

namespace Tests.PagesLinks

state texts : Array String := #[]

/-- What several pages share stands above them, so only `export_canister` knows all pages. -/
def layout (title : String) (content : Html) : Response :=
  html!"<!doctype html><title>{title}</title><link rel='stylesheet' href='/style.css'>
<nav><a href='/'>Home</a> <a href='/abuot'>About</a> <a href='https://example.org/x'>x</a> <a href='//example.org/x'>x</a> <a href='#top'>top</a></nav>{content}"

@[get "/"] def home : View Response := return layout "Home" html!"
<form method='post'><input name='txt'></form>
<form action='/search'><input name='q'></form>
<form method='post' action='/wrong'></form>
<img src='/logo.png'>
<a href='/users/ada'>Ada</a> <a href='/users/{"ada"}/edit'>edit</a>
<a href='/files/a/b/c'>files</a>"
@[post "/"] def write (text : String) : Update Response := do
  texts.modify (·.push text)
  return .redirect "/thanks"
@[get "/about"] def about : Response := layout "About" ∅
@[get "/search"] def search (query : String) (page : Option Nat) (exact : Bool) : View Response := return .text s!"{query} {page} {exact}"
@[get "/more"] def more : View Response := return html!"
<form method='post' action='/'><button>Write</button></form>
<form method='delete' action='/users/ada'></form>
<form action='/search?query=x'><input name='query'></form>
<a href='/search'>Search</a> <a href='/search?query={"x"}'>fine</a> <a href='/search#top'>Search</a>
<form method='post' action='/users/{"ada"}'><input name='name'><input name='text'></form>"
@[get "/users/{name}"] def user (name : String) : View Response := return .text name
@[post "/users/{name}"] def change (name text : String) : Update Response := return .text (name ++ text)
@[get "/files/*"] def files (request : Request) : Update Response := return .redirect url!"/usres/{request.url}"
@[get "/style.css"] def style : Response := .text "" (type := "text/css")
-- The name of a private function is another one inside of Lean.
@[get "/hidden"] private def hidden : View Response := return html!"<form method='post'><input name='text'></form>"
@[post "/hidden/search"] def backToSearch : Update Response := return .redirect "/search?page=2"
/-- Two buttons, of which one sends the form somewhere else -/
@[get "/two"] def two : View Response := return html!"<form method='post' action='/' name='f'><input name='text'><input name='more'>
<button>Write</button><button formaction='/edit' name='idd' value='5'>Save</button></form>"

/-! Forms and links in which all is right -/

/-- Fields of a loop, a button with an address of its own, a field of another form, and quotes of all kinds. -/
@[get "/fine"] def fine : View Response := return html!"
<form method='post' action='/'>{["text"].map fun name => html!"<input name='{name}'>"}</form>
<form action='/search'><input name=query><button formaction='/' formmethod='post' name='text' value='x'>Write</button><button>Search</button></form>
<form id='f' method='post' action='/'></form><input form='f' name='text'>
<FORM METHOD=\"POST\" ACTION=\"/\"><TEXTAREA NAME='text'></TEXTAREA></FORM>
<dialog><form method='dialog'><button>Close</button></form></dialog>
<a href='/search?query=a&amp;page=2'>a</a> <a href=''>this page</a> <a href='about'>relative</a> <a href='mailto:ada@example.org'>Ada</a>
<a href='/search\n?query=\ta'>with a line break, which browsers leave out</a>
<!-- <a href='/nowhere'> --><script>'/nowhere'</script>
<a href='/it&#39;s'>an apostrophe</a> <a href='/it&apos;s'>x</a> <a href='/it&#x27;s/{"x"}'>x</a> <a href='
  /about
'>with line breaks around it</a>"
@[get "/it's"] def apostrophe : Response := .text "x"
@[get "/it's/{name}"] def behindIt (name : String) : Response := .text name
/-- A script can make a field of a tag with a `-`, a picture also sends the place of the click, and `dirname` says whether a text goes from right to left. -/
@[get "/clicks"] def clicks : Response := html!"<form method='post' action='/'><my-input name='text'></my-input></form>
<form method='post' action='/clicks'><input type='image' src='/style.css'><input name='text'><input name='direction'></form>
<form method='post' action='/clicks'><input name='text' dirname='direction'><input name='x'><input name='y'></form>"
@[post "/clicks"] def click (x y : Nat) (text direction : String) : Update Response := return .text s!"{x} {y} {text} {direction}"
/-- Browsers send `POST` to the whole address of the page, so `id` comes again. -/
@[get "/edit"] def edit (id : Nat) : View Response := return html!"<base href='/app/'><form method='post'><input name='text' value='{id}'></form>"
@[post "/edit"] def save (id : Nat) (text : String) : Update Response := return .redirect s!"/edit?id={id}&text={text}"
@[get "/buttons"] def buttons (isDone : Bool) : View Response := return html!"
<form method='post' action='/'><input name='text' disabled='{isDone}'><button type='button' name='more'>…</button><input type='reset' name='clear'>
  <input name='shown' disabled><input name='other' form='f'><input type='submit' value='Write'></form>
<form action='/'><input name='text'><button formmethod='post'>Write</button></form>
<form method='post'><input name='text'><button formaction='/'>Write</button><button formaction='/edit?id=5'>Save</button></form>
<a href='/edit?text=x&#38;id=5'>edit</a>"
/-- Lean's linter asks for the `_` if the code does not use a parameter. -/
@[get "/unused/{name}"] def unused (_name : String) : Response := html!"<a href='/unused/{"x"}'>x</a>"
/-- The browser sends the form again, there. -/
@[post "/old"] def old : Update Response := return .redirect "/edit" (status := 307)

/-- warning: `Tests.PagesLinks.layout` leads to `/abuot`, and there is no page at this address

Note: This linter can be disabled with `set_option linter.pages false`
---
warning: `Tests.PagesLinks.two` has a form for `POST /edit` without the field `id`, which `Tests.PagesLinks.save` needs

Note: This linter can be disabled with `set_option linter.pages false`
---
warning: `Tests.PagesLinks.two` has a form for `POST /edit` with the field `idd`, and `Tests.PagesLinks.save` has no parameter of this name

Note: This linter can be disabled with `set_option linter.pages false`
---
warning: `Tests.PagesLinks.home` leads to `/users/{…}/edit`, and there is no page at this address

Note: This linter can be disabled with `set_option linter.pages false`
---
warning: `Tests.PagesLinks.home` leads to `/logo.png`, and there is no page at this address

Note: This linter can be disabled with `set_option linter.pages false`
---
warning: `Tests.PagesLinks.home` has a form for `POST /wrong`, which no function answers

Note: This linter can be disabled with `set_option linter.pages false`
---
warning: `Tests.PagesLinks.home` has a form for `GET /search` without the field `query`, which `Tests.PagesLinks.search` needs

Note: This linter can be disabled with `set_option linter.pages false`
---
warning: `Tests.PagesLinks.home` has a form for `GET /search` with the field `q`, and `Tests.PagesLinks.search` has no parameter of this name

Note: This linter can be disabled with `set_option linter.pages false`
---
warning: `Tests.PagesLinks.home` has a form for `POST /` without the field `text`, which `Tests.PagesLinks.write` needs

Note: This linter can be disabled with `set_option linter.pages false`
---
warning: `Tests.PagesLinks.home` has a form for `POST /` with the field `txt`, and `Tests.PagesLinks.write` has no parameter of this name

Note: This linter can be disabled with `set_option linter.pages false`
---
warning: `Tests.PagesLinks.hidden` has a form for `POST /hidden`, which no function answers

Note: This linter can be disabled with `set_option linter.pages false`
---
warning: `Tests.PagesLinks.more` has a form for `POST /users/{…}` with the field `name`, and `Tests.PagesLinks.change` takes its parameter `name` from the path

Note: This linter can be disabled with `set_option linter.pages false`
---
warning: `Tests.PagesLinks.more` leads to `/search#top` without `query`, which `Tests.PagesLinks.search` needs: `/search?query=…`

Note: This linter can be disabled with `set_option linter.pages false`
---
warning: `Tests.PagesLinks.more` leads to `/search` without `query`, which `Tests.PagesLinks.search` needs: `/search?query=…`

Note: This linter can be disabled with `set_option linter.pages false`
---
warning: `Tests.PagesLinks.more` has a form for `GET /search?query=x`. Browsers drop what follows the `?` there, and send only the fields of the form. Write `<input type='hidden' name='query' value='…'>` instead

Note: This linter can be disabled with `set_option linter.pages false`
---
warning: `Tests.PagesLinks.more` has a form with `method='delete'`. Browsers know only `get` and `post` there, and send `GET` instead. Take a `@[post …]`, or send the request from a script

Note: This linter can be disabled with `set_option linter.pages false`
---
warning: `Tests.PagesLinks.more` has a form for `POST /` without the field `text`, which `Tests.PagesLinks.write` needs

Note: This linter can be disabled with `set_option linter.pages false`
---
warning: `Tests.PagesLinks.write` leads to `/thanks`, and there is no page at this address

Note: This linter can be disabled with `set_option linter.pages false`
---
warning: `Tests.PagesLinks.backToSearch` leads to `/search?page=2` without `query`, which `Tests.PagesLinks.search` needs: `/search?page=2&query=…`

Note: This linter can be disabled with `set_option linter.pages false`
---
warning: `Tests.PagesLinks.files` leads to `/usres/{…}`, and there is no page at this address

Note: This linter can be disabled with `set_option linter.pages false` -/
#guard_msgs in
run_cmd Lean.withoutModifyingEnv do Lean.Elab.Command.elabCommand (← `(export_canister))

set_option linter.pages false in
#guard_msgs in
export_canister

-- A gateway reads the second one, and then takes no proofs of an older kind.
/-- info: [icp:public candid:service, icp:public supported_certificate_versions], ends with 2 -/
#guard_msgs in
#eval show IO Unit from do
  let all ← IC.Exported.metadata
  IO.println s!"{all.toList.map (·.1)}, ends with {(String.fromUTF8? all.back!.2).getD ""}"

end Tests.PagesLinks

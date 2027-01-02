/-
Web pages, as browsers get them through a gateway.
-/
import IC.Test
import Tests.Html
open IC IC.Test

import_canister Site from Pages

/-- What browsers send for a form. -/
def form := "application/x-www-form-urlencoded"
/-- As browsers write a field: all but letters and digits as `%41`. -/
def field (text : String) : String :=
  text.toUTF8.foldl (init := "") fun out c => out ++ "%" ++ String.ofList ((Nat.toDigits 16 c.toNat).leftpad 2 '0')

def expectPage (what : String) (page : PocketIC.Http.Response) (status : Nat) (text : String) : TestM Unit := do
  unless page.status == status && page.text.contains text do
    fail s!"{what}: {page.status} {page.text.quote} and not {status} with {text.quote}"
  -- This one counts.
  check page.status == status

test "pages of all types" do
  let site ← deploy Site
  let browser ← browse site
  let see (path : String) (status : Nat) (text : String) := do expectPage path (← browser.get path) status text
  let home ← browser.get "/"
  expectPage "/" home 200 s!"<title>no motto yet</title>\n<p>0 entries, 0 changes, by {site.canister}</p>"
  check home.header? "content-type" == some "text/html; charset=utf-8"
  -- Gateways keep a page for a while that does not say how long.
  check home.header? "cache-control" == some "no-cache"
  see "/?utm_source=x" 200 "0 entries"
  see "/#top" 200 "0 entries"
  -- A page that is always the same
  let style ← browser.get "/style.css"
  check (style.status, style.text, style.header? "content-type", style.header? "cache-control") ==
    (200, "h1 { color: teal }", some "text/css; charset=utf-8", some "max-age=3600")
  check (← browser.get "/users/me").header? "cache-control" == none
  let icon ← browser.get "/favicon.ico"
  check icon.body == (← IO.FS.readBinFile "../logo/favicon.ico")
  check icon.header? "content-type" == some "image/x-icon"
  let old ← browser.get "/old"
  check (old.status, old.header? "location") == (301, some "/search?limit=2")
  -- What an update call works out
  see "/caller" 200 "2vxsx-fae, true"
  see "/never" 404 "There is no such page."
  -- Nothing there
  see "/entries/0" 404 "<h1>Nothing here</h1><p>0 entries</p>"
  see "/entries/x" 404 "<h1>Nothing here</h1><p>0 entries</p>"
  see "/nothing/at/all" 404 "<h1>Nothing here</h1><p>0 entries</p>"
  for path in ["/nothing", "/entries/0", "/caller"] do check (path, (← browser.get path).header? "cache-control") == (path, some "no-cache")
  see "/%FF" 400 "The path is not text."

test "parameters in the address" do
  let browser ← browse (← deploy Site)
  let see (path : String) (status : Nat) (text : String) := do expectPage path (← browser.get path) status text
  see "/rate?source=ICP&target=EUR" 200 "4.20"
  see "/rate?target=USD&x=1&source=ICP" 200 "4.60"
  see "/rate?source=ICP&target=XXX" 404 "Nothing here"
  see "/rate?source=ICP" 400 "\"target\" is missing."
  see "/search" 200 "none, none: none"
  see "/search?user=&limit=" 200 "none, none: none"
  see "/search?user=ada&exact=on&limit=7" 200 "(some (ada, true)), (some 7): none"
  see "/search?user=ada&exact=true" 200 "(some (ada, true)), none: none"
  see "/search?exact=maybe" 400 "\"exact\" has a value that is not possible."
  see "/search?limit=-1" 400 "\"limit\" has a value that is not possible."
  see "/colors/red" 200 "red and none"
  see "/colors/green?other=red" 200 "green and (some red)"
  see "/colors/blue" 404 "Nothing here"
  see "/who/2vxsx-fae?n=-5" 200 "2vxsx-fae -5"
  see "/who/2vxsx-fa?n=5" 404 "Nothing here"
  -- The nearest page: one with the same words comes before one with a parameter, and both before those for all paths.
  see "/users/me" 200 "you"
  see "/docs" 200 "a page of the docs"
  see "/docs/a/b/c" 200 "a page of the docs"
  see "/docs/a/edit" 200 "edit a"
  see "/docs/a/edit/b" 200 "a page of the docs"
  see "/docs/old/edit" 200 "a page of the docs"
  see "/docs/7/parts/x" 200 "parts of 7"
  see "/docs/x/parts/x" 200 "a page of the docs"
  -- What is in the path counts.
  see "/docs/a/edit?name=b" 200 "edit a"
  -- Somebody without a name has a page, but not at `/hello/`.
  see "/hello/%25" 200 "hello "
  see "/hello/" 404 "Nothing here"
  see "/files/1" 200 "the first file"
  for path in ["/files/2", "/files/x", "/files/x/y", "/files"] do
    see s!"{path}?token=a&page=3" 404 "a (some 3)"
    see s!"{path}?token=a" 404 "a none"
    see path 400 "\"token\" is missing."
    see s!"{path}?token=a&page=x" 400 "\"page\" has a value that is not possible."
  see "/echo/a%2Fb//c/?q=a+b&r=%C3%BC&%71=x" 200 "GET /echo/a%2Fb//c/?q=a+b&r=%C3%BC&%71=x (some [echo, a, b, c, ]) [(q, a b), (r, ü), (q, x)] none"
  let echo ← browser.request "GET" "/echo" #[("x-test", "yes")]
  expectPage "a request with a header" echo 200 "(some [echo]) [] (some yes)"

test "methods" do
  let site ← deploy Site
  let browser ← browse site
  let json := "application/json"
  check (← browser.post "/" "text=first" form).status == 303
  let head ← browser.request "HEAD" "/entries/0"
  check (head.status, head.text) == (200, "")
  let changed ← browser.request "PUT" "/entries/0" #[("content-type", json)] "{\"text\": \"second\", \"isLoud\": true}".toUTF8
  check (changed.status, changed.text, changed.header? "content-type") == (200, "{\"isLoud\":true,\"text\":\"second\"}", some json)
  expectPage "the entry" (← browser.get "/entries/0") 200 "<p>SECOND</p>"
  expectPage "no change" (← browser.request "PUT" "/entries/0" #[("content-type", json)] "{".toUTF8) 400 "this is no change"
  check (← browser.request "PATCH" "/motto" #[("content-type", form)] "text=Say+little".toUTF8).text == "changed"
  expectPage "the motto" (← browser.get "/") 200 "<title>Say little</title>"
  check (← browser.request "DELETE" "/entries/0").status == 204
  check (← browser.get "/entries/0").status == 404
  -- A path that has other methods
  let other ← browser.request "DELETE" "/"
  check (other.status, other.header? "allow") == (405, some "GET, POST")
  check (← browser.request "POST" "/docs/a").status == 405
  check (← browser.request "POST" "/nothing").status == 404

test "forms" do
  let site ← deploy Site
  let browser ← browse site
  let write (body : String) := browser.post "/" body form
  let last := do return ((← browser.get "/last").header? "x-last").getD ""
  let written ← write s!"text={field "a <b> & ü + %41"}&pieces=3&wrapped=on"
  check (written.status, written.header? "location") == (303, some "/")
  expectPage "/" (← browser.get "/") 200 "<li>a &lt;b&gt; &amp; ü + %41, 3 pieces, wrapped: true</li>"
  -- What a browser sends for a field that is left empty, and for a checkbox that is not checked
  check (← write "text=x&pieces=").status == 303
  check (← last) == "x, 1 pieces, wrapped: false"
  expectPage "no text" (← write "pieces=3") 400 "\"text\" is missing."
  expectPage "no number" (← write "text=x&pieces=many") 400 "\"pieces\" has a value that is not possible."
  check (← site.number) == 2
  -- A text with a line feed cannot add a header.
  check (← write s!"text={field "x\r\nx-other: y"}").status == 303
  check (← last) == "x  x-other: y, 1 pieces, wrapped: false"
  check (← browser.get "/last").header? "x-other" == none
  -- A field of the form can also be in the address, and a parameter in the path
  check (← browser.post "/entries/0?text=changed" "" form).header? "location" == some "/entries/0"
  expectPage "the entry" (← browser.get "/entries/0?big=true") 200 "<h1>changed</h1>"
  -- If it is in both, the form counts.
  check (← browser.post "/entries/0?text=a" "text=b" form).status == 303
  expectPage "the entry" (← browser.get "/entries/0") 200 "<p>b</p>"
  -- The function has run, so its answer is not the page for what is not there, whose code could fail and undo that.
  expectPage "no such entry" (← browser.post "/entries/7" "text=x" form) 404 "There is no such page."
  expectPage "the changes" (← browser.get "/log") 200 "[\"an entry\",\"an entry\",\"an entry\",\"entry 0\",\"entry 0\",\"entry 7\"]"

test "what is no form" do
  let browser ← browse (← deploy Site)
  let files := "--x\r\ncontent-disposition: form-data; name=\"look\"\r\n\r\na\r\n--x--\r\n"
  let type := "multipart/form-data; boundary=x"
  let about := "This page reads the fields of a form, and no files or JSON."
  let see (what : String) := do expectPage what (← browser.get "/settings") 200 "(plain, true)"
  -- Without an answer of its own, the function would run as if nobody had filled in anything.
  expectPage "a form with files" (← browser.post "/settings" files type) 415 about
  see "after a form with files"
  expectPage "JSON" (← browser.post "/settings" "{\"look\": \"a\"}" "application/json") 415 about
  see "after JSON"
  expectPage "a field that is needed" (← browser.post "/" files type) 415 about
  expectPage "a field that is needed beside the request" (← browser.post "/notes" "{\"text\": \"a\"}" "application/json") 415 about
  expectPage "a field beside the request" (← browser.post "/notes" "text=a&x=1" form) 200 "a, 2 fields"
  -- Nor is a field missing whose bytes are no text, or whose number is none.
  expectPage "no text" (← browser.post "/settings" "look=caf%E9" form) 400 "\"look\" has a value that is not possible."
  expectPage "no number" (← browser.post "/settings" "look=x&n=1_0" form) 400 "\"n\" has a value that is not possible."
  see "after fields that are not possible"
  expectPage "no text in the address" (← browser.get "/search?user=%FF") 400 "\"user\" has a value that is not possible."
  -- A function that takes the whole request reads what it wants.
  expectPage "JSON for a function that reads it" (← browser.request "PUT" "/entries/0" #[("content-type", "application/json")] "{\"text\": \"x\"}".toUTF8) 200 "\"x\""
  -- Without a body, all fields are in the address, whatever a script says that it sends.
  check (← browser.post "/settings?look=new&isLoud=on" "" "application/json").status == 200
  expectPage "the settings" (← browser.get "/settings") 200 "(new, true)"
  check (← browser.post "/settings" "look=a+form" "Application/X-WWW-Form-Urlencoded; charset=UTF-8").status == 200
  expectPage "the settings of a form" (← browser.get "/settings") 200 "(a form, false)"

test "code that fails, and a guard of the type `View`" do
  let site ← deploy Site
  let browser ← browse site
  expectPage "a page that fails" (← browser.get "/broken") 503 "this page is broken"
  expectPage "a page that is too large" (← browser.get "/large?size=2100000") 503 "the page /large has 2100037 bytes with its headers, and an update call can answer with 2 MiB at most"
  check (← browser.get "/large?size=2000000").text.length == 2_000_000
  check (← site.guarded) == 0
  as (user "owner") (site.setOpen false)
  expectReject "closed" site.guarded
  expectPage "a form" (← browser.post "/" "text=late" form) 503 "closed"
  expectPage "a page that is repaired" (← browser.get "/broken") 200 "repaired"
  check (← site.number) == 0
  -- The hook for messages is not asked about browsers, but about all others.
  expectReject "rejected" (site.setOpen true)

/-- The addresses in the links of a page, as a browser reads them. -/
def linksOf (page : PocketIC.Http.Response) : List String :=
  (Tests.Html.read (.raw page.text)).toList.filterMap fun
    | .tag "a" attributes => attributes.lookup "href"
    | _ => none

test "users with odd names have pages, and links lead to them" do
  let site ← deploy Site
  let owner := user "owner"
  let generator ← IO.mkRef (mkStdGen 1)
  let names := ["", ".", "..", "/", "a/b", "//x", "%", "%2F", "me", "<*>", "<$>", "a?b#c&d=e+f", "<script>", "\"'`", "ü ∀", "\n\t"] ++
    (← Tests.Gen.from generator (Tests.times 24 Tests.Html.anyText))
  for name in names do as owner (site.setUser name s!"about {name}")
  let browser ← browse site
  let names := (names.eraseDups.mergeSort fun a b => a ≤ b).toArray
  let links := (linksOf (← browser.get "/")).toArray
  check links.size == 2 * names.size
  for name in names, i in [0:names.size] do
    let page ← browser.get links[2 * i]!
    -- There is another page for somebody with this name.
    if name == "me" then check page.text == "you"
    else check page.text == (Lean.Json.mkObj [("name", name), ("text", s!"about {name}")]).compress
    let found ← browser.get links[2 * i + 1]!
    check found.text == if name.isEmpty then "none, none: none" else s!"(some ({name}, false)), none: (some (about {name}))"
  -- The page of a user who is removed is gone.
  let some i := names.findIdx? (· == "a/b") | fail "there is no such name"
  as owner (site.removeUser "a/b")
  check (← browser.get links[2 * i]!).status == 404

test "pages after an upgrade" do
  let site ← deploy Site
  let browser ← browse site
  check (← browser.post "/" "text=kept" form).status == 303
  upgrade site
  expectPage "/" (← browser.get "/") 200 "<li>kept, 1 pieces, wrapped: false</li>"
  expectPage "/nothing" (← browser.get "/nothing") 404 "<p>1 entries</p>"

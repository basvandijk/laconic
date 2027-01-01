/-
A web site: a guestbook, at https://<canister id>.icp.net.

An HTTP gateway turns requests of browsers into calls of `http_request`, a query. One replica answers
a query, and it could lie, so the gateway wants a certificate with the answer. Or the canister asks
for an update call instead, as here (`upgrade`). That takes a second or two, but all replicas of the
subnet work it out, and no certificate is needed.
-/
import IC
open IC (CandidType Update minutes time)
open IC.Http (Html Path)

structure HttpRequest where
  method : String
  url : String
  headers : Array (String × String)
  body : ByteArray
  deriving CandidType

structure HttpResponse where
  status_code : UInt16
  headers : Array (String × String) := #[]
  body : ByteArray := .empty
  /-- Call `http_request_update` with the same request, and take its answer. -/
  upgrade : Option Bool := none
  deriving CandidType

structure Entry where
  /-- Nanoseconds since 1970. -/
  time : Nat
  text : String
  deriving CandidType

state entries : Array Entry := #[]

def page (entries : Array Entry) (now : Nat) : Html :=
  let item (e : Entry) := html!"<li>{e.text} <small>{(now - e.time) / minutes 1} minutes ago</small></li>"
  html!"<!DOCTYPE html>
<html lang='en'>
<meta charset='utf-8'>
<title>Guestbook</title>
<h1>Guestbook</h1>
<form method='post'><input name='text' maxlength='200' required> <button>Write</button></form>
<ul>{entries.reverse.map item}</ul>
</html>
"

/-- The text in the body of a form with one field, `text`. -/
def textOf (body : ByteArray) : Option String := do
  let form ← String.fromUTF8? body
  let value ← form.dropPrefix? "text="
  Path.decode? value.toString (plus := true)

@[query] def http_request (_ : HttpRequest) : HttpResponse := { status_code := 426, upgrade := some true }

@[update] def http_request_update (request : HttpRequest) : Update HttpResponse := do
  match request.method with
  | "GET" =>
    -- With `no-cache` a gateway that keeps pages for a while asks for this one each time. So a new entry is there at once.
    let headers := #[("content-type", "text/html; charset=utf-8"), ("cache-control", "no-cache")]
    return { status_code := 200, headers, body := (page (← entries.get) (← time)).text.toUTF8 }
  | "POST" =>
    let some text := textOf request.body | return { status_code := 400 }
    if text.trimAscii.isEmpty || text.length > 200 then return { status_code := 400 }
    entries.modify (·.push { time := ← time, text })
    -- The browser asks for the page again, so that reloading it does not write twice.
    return { status_code := 303, headers := #[("location", "/")] }
  | _ => return { status_code := 405, headers := #[("allow", "GET, POST")] }

export_canister

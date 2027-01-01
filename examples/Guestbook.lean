/-
A web site: a guestbook, at https://<canister id>.icp.net.

An HTTP gateway turns requests of browsers into calls of `http_request`, a query. One replica answers
a query, and it could lie, so the gateway wants a certificate with the answer. Or the canister asks
for an update call instead, as here (`upgrade`). That takes a second or two, but all replicas of the
subnet work it out, and no certificate is needed.
-/
import IC
open IC (CandidType Update minutes time)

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

def escape (text : String) : String :=
  text.replace "&" "&amp;" |>.replace "<" "&lt;" |>.replace ">" "&gt;" |>.replace "\"" "&quot;"

def page (entries : Array Entry) (now : Nat) : String :=
  let item (e : Entry) := s!"<li>{escape e.text} <small>{(now - e.time) / minutes 1} minutes ago</small></li>"
  s!"<!DOCTYPE html>
<html lang=\"en\">
<meta charset=\"utf-8\">
<title>Guestbook</title>
<h1>Guestbook</h1>
<form method=\"post\"><input name=\"text\" maxlength=\"200\" required> <button>Write</button></form>
<ul>{String.join (entries.reverse.map item).toList}</ul>
</html>
"

/-- The bytes that `%41` and `+` in a form stand for. -/
def decodeForm : List UInt8 → List UInt8
  | 37 :: a :: b :: rest => match digit a, digit b with
    | some a, some b => (16 * a + b) :: decodeForm rest
    | _, _ => 37 :: decodeForm (a :: b :: rest)
  | 43 :: rest => 32 :: decodeForm rest
  | byte :: rest => byte :: decodeForm rest
  | [] => []
where
  digit (c : UInt8) : Option UInt8 :=
    if 48 ≤ c && c ≤ 57 then some (c - 48) else if 65 ≤ c && c ≤ 70 then some (c - 55)
    else if 97 ≤ c && c ≤ 102 then some (c - 87) else none

/-- The text in the body of a form with one field, `text`. -/
def textOf (body : ByteArray) : Option String := do
  let form ← String.fromUTF8? body
  let value ← form.dropPrefix? "text="
  String.fromUTF8? (decodeForm value.toString.toUTF8.toList).toByteArray

@[query] def http_request (_ : HttpRequest) : HttpResponse := { status_code := 426, upgrade := some true }

@[update] def http_request_update (request : HttpRequest) : Update HttpResponse := do
  match request.method with
  | "GET" =>
    -- With `no-cache` a gateway that keeps pages for a while asks for this one each time. So a new entry is there at once.
    let headers := #[("content-type", "text/html; charset=utf-8"), ("cache-control", "no-cache")]
    return { status_code := 200, headers, body := (page (← entries.get) (← time)).toUTF8 }
  | "POST" =>
    let some text := textOf request.body | return { status_code := 400 }
    if text.trimAscii.isEmpty || text.length > 200 then return { status_code := 400 }
    entries.modify (·.push { time := ← time, text })
    -- The browser asks for the page again, so that reloading it does not write twice.
    return { status_code := 303, headers := #[("location", "/")] }
  | _ => return { status_code := 405, headers := #[("allow", "GET, POST")] }

export_canister

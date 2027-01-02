/-
A web site: a guestbook, at https://<canister id>.icp.net.
-/
import IC
open IC (CandidType Update View time)
open IC.Http (Html Response)

structure Entry where
  /-- Nanoseconds since 1970. -/
  time : Nat
  text : String
  deriving CandidType

state entries : Array Entry := #[]

@[get "/"] def home : View Response := do
  return html!"<!DOCTYPE html>
<html lang='en'>
<title>Guestbook</title>
<h1>Guestbook</h1>
<form method='post'><input name='text' maxlength='200' required> <button>Write</button></form>
<ul>{(← entries.get).reverse.map fun e => html!"<li>{e.text} <small>{Html.time e.time}</small></li>"}</ul>
<script>
for (const t of document.querySelectorAll('time'))
  t.textContent = Math.max(0, Math.floor((Date.now() - new Date(t.dateTime)) / 60000)) + ' minutes ago'
</script>
</html>
"

@[post "/"] def write (text : String) : Update Response := do
  if text.trimAscii.isEmpty || text.length > 200 then return .text "A text has 1 to 200 characters." (status := 400)
  entries.modify (·.push { time := ← time, text })
  -- The browser asks for the page again, so that reloading it does not write twice.
  return .redirect "/"

export_canister

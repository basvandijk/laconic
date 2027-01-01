/-
Which function answers a request, and with which arguments: random addresses of random pages.
-/
import IC
import Tests.Html

namespace Tests.Pages
open IC.Http IC.Http.Internal

/-- As a browser writes a field of a form, or a value behind the `?`. -/
private def asField (text : String) : String :=
  text.toUTF8.foldl (init := "") fun out c =>
    if c == 32 then out.push '+' else if (Char.ofNat c.toNat).isAlphanum && c < 128 then out.push (Char.ofNat c.toNat)
    else out ++ "%" ++ String.ofList ((Nat.toDigits 16 c.toNat).leftpad 2 '0')

/-- What a browser sends in a form comes out of it again. -/
def fields : Gen (Option String) := do
  let fields ← times (← below 5) (return (← Html.anyText, ← Html.anyText))
  let text := "&".intercalate (fields.map fun (name, value) => s!"{asField name}={asField value}")
  let request : Request := { method := "POST", url := s!"/a?{text}#?b=c", body := text.toUTF8 }
  return if request.query == fields && request.form == fields then none else some s!"{text}: {request.query} and {request.form}, and not {fields}"

/-- A pattern of a few short words, so that they often overlap. -/
def anyPattern : Gen (List Piece) := do
  let pieces ← times (1 + (← below 3)) do match ← below 5 with
    | 0 | 1 => return Piece.text "a"
    | 2 => return Piece.text "b"
    | _ => return Piece.parameter ""
  -- Each parameter has its place for a name.
  let pieces := pieces.mapIdx fun i piece => match piece with | .parameter _ => .parameter (toString i) | piece => piece
  return match ← below 12 with
    | 0 | 1 | 2 => pieces ++ [.rest]
    | 3 => [.rest]
    | 4 => [.text ""]
    | _ => pieces

def written (path : List Piece) : String :=
  "/" ++ "/".intercalate (path.map fun | .text s => s | .parameter name => "{" ++ name ++ "}" | .rest => "*")

/-- Is `a` nearer to a path than `b`, if both fit? A whole path is nearer than the pages for all paths, and of these the longest. Otherwise the first place
counts where only one of them has a word. -/
private def isNearer (a b : List Piece) : Bool :=
  if a.contains .rest != b.contains .rest then b.contains .rest
  else if a.contains .rest && a.length != b.length then a.length > b.length
  else
    let isWord (piece : Piece) : Bool := piece matches .text _
    ((a.zip b).find? fun (a, b) => isWord a != isWord b).any fun (a, _) => isWord a

/-- Somebody follows a link to a page. The function has to be the nearest one, and its arguments what the link was made of. -/
def routes : Gen (Option String) := do
  let patterns := (← times (1 + (← below 8)) anyPattern).eraseDups
  let all := patterns.map fun path => { function := written path, method := if path.length == 2 then "POST" else "GET", path, code := fun _ _ => .error ("", "") : Route }
  let table := Routes.of all
  let some goal := all[← below all.length]? | return none
  -- The values, and the address
  let parts ← goal.path.flatMapM fun
    | .text s => return [(s, s)]
    | .parameter _ => do
      let value ← if ← once 2 then pick #["a", "b"] else Html.anyText
      return [(value, Path.encode value)]
    | .rest => do times (← below 3) (return (fun s => (s, s)) (← pick #["a", "b", "c"]))
  let request : Request := { method := goal.method, url := "/" ++ "/".intercalate (parts.map (·.2)) ++ "?a=b" }
  let wrong (what : String) := some s!"{patterns.map written}, {goal.method} {request.url}: {what}"
  let some path := request.path? | return wrong "no path"
  let some (found, arguments) := table.find goal.method path | return wrong "nothing found"
  if found.method != goal.method then return wrong s!"{found.function} has another method"
  let values := found.path.zip (parts.map (·.1))
  let wanted := values.filterMap fun | (.parameter name, value) => some (name, value) | _ => none
  if arguments != wanted then return wrong s!"{found.function} gets {arguments}, and not {wanted}"
  if values.any fun | (.text s, value) => s != value | _ => false then return wrong s!"{found.function} does not fit"
  -- No other one that fits is nearer.
  for other in all do
    if other.method == goal.method && (other.fits path).isSome && isNearer other.path found.path then return wrong s!"{found.function}, but {other.function} is nearer"
  return if isNearer goal.path found.path then wrong s!"{found.function}, but {goal.function} is nearer" else none

/-! ## Values in addresses -/

private def read (α : Type) [Parameter α] (text : Option String) : Option α := Parameter.ofText? text

#guard ["0", "7", "007", "12345678901234567890"].map (read Nat <| some ·) == [some 0, some 7, some 7, some 12345678901234567890]
#guard ["", "-1", "+1", "1.0", "1_000", " 1", "٣", "0x10"].all fun text => (read Nat (some text)).isNone
#guard ["5", "-5", "-0"].map (read Int <| some ·) == [some 5, some (-5), some 0]
#guard ["", "-", "--5", "5-", "1_0", "+5"].all fun text => (read Int (some text)).isNone
#guard [some "true", some "on", some "false", none].map (read Bool) == [some true, some true, some false, some false]
#guard ["", "True", "yes", "1"].all fun text => (read Bool (some text)).isNone
#guard (read String (some "")) == some "" && (read String none).isNone
-- An `Option` may be missing or empty, but not wrong.
#guard [none, some "", some "5", some "x"].map (read (Option Nat)) == [some none, some none, some (some 5), none]
#guard (read IC.Principal (some "2vxsx-fae")) == some .anonymous && (read IC.Principal (some "2vxsx-fa")).isNone

/-! ## Responses -/

/-- info: 404
content-type: text/html; charset=utf-8

<b>&lt;</b> -/
#guard_msgs in
#eval Response.html html!"<b>{"<"}</b>" (status := 404)
/-- info: 200
content-type: image/png

(2 bytes) -/
#guard_msgs in
#eval Response.file "image/png" (.mk #[255, 254])

-- A page that can change is asked for each time, unless its author says something else.
#guard (Response.text "x").fresh.headers.back! == ("cache-control", "no-cache")
#guard ((Response.text "x").header "Cache-Control" "max-age=5").fresh.headers.back! == ("Cache-Control", "max-age=5")
-- What an author writes into the headers of the proof is left out.
#guard (Reply.of (((Response.text "x").header "IC-Certificate" "a").header "ic-certificateexpression" "b")).headers.map (·.1) == #["content-type"]
-- A text in a header cannot add another one, and one in an address cannot either.
#guard ((Response.text "x").header "a" "b\r\nc: d\x00\x7f").headers.back! == ("a", "b  c: d  ")
#guard (Response.redirect "/a b\r\nc: d").headers == #[("location", "/a%20b%0D%0Ac:%20d")]
#guard (Response.json [1, 2]).body == "[1,2]".toUTF8

#guard ({ method := "GET", url := "", headers := #[("Host", "x"), ("host", "y")] } : Request).header? "HOST" == some "x"

private structure Point where (x y : Nat)
  deriving Lean.FromJson, BEq, Repr
#guard (({ method := "POST", url := "", body := "{\"x\": 1, \"y\": 2}".toUTF8 } : Request).json? Point).toOption == some ⟨1, 2⟩
#guard (({ method := "POST", url := "", body := .mk #[255] } : Request).json? Point) matches .error "the body is not text"
-- What is no text is left out, and the library knows that it was there.
#guard ({ method := "GET", url := "/a?x=%FF&%FE=1&y=2" } : Request).query == [("y", "2")]
#guard queryOf { method := "GET", url := "/a?x=%FF&%FE=1&y=2" } == [("x", none), ("y", some "2")]
-- Browsers write a second `?` as it is, and scripts do the same with a second `=`.
#guard ({ method := "GET", url := "/a?x=1=2&&y=3?4&z#?u=5" } : Request).query == [("x", "1=2"), ("y", "3?4"), ("z", "")]

/-- Principals are in almost all types of a canister. -/
private structure Owned where
  owner : IC.Principal
  others : Array IC.Principal
  deriving Lean.FromJson, Lean.ToJson, BEq, Repr
#guard (Response.json ({ owner := .anonymous, others := #[principal! "aaaaa-aa"] } : Owned)).body == "{\"others\":[\"aaaaa-aa\"],\"owner\":\"2vxsx-fae\"}".toUTF8
#guard (({ method := "POST", url := "", body := "{\"others\":[\"aaaaa-aa\"],\"owner\":\"2vxsx-fae\"}".toUTF8 } : Request).json? Owned).toOption ==
  some { owner := .anonymous, others := #[principal! "aaaaa-aa"] }
#guard (Lean.fromJson? "2vxsx-fa" : Except String IC.Principal) matches .error "\"2vxsx-fa\" is no principal"

end Tests.Pages

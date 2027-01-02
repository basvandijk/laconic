import Std.Time.Date

/-!
HTML in which text stays text: `html!"<li title='{hint}'>{name}</li>"` shows a name such as `<script>` as it is written.

`IC.Meta.Html` has the syntax.
-/

namespace IC.Http

/-- A page, or a piece of one. `html!` makes it. -/
structure Html where
  /-- Takes the text as HTML, as it is. Never do that with text that comes from somebody else. -/
  raw ::
  text : String
  deriving Inhabited

/-- What can stand in an address, and in the quotes of an attribute: everything that can be written as text. -/
class ToText (α : Type) where
  toText : α → String

instance (priority := low) [ToString α] : ToText α := ⟨toString⟩
/-- Nothing for `none`. -/
instance [ToText α] : ToText (Option α) := ⟨fun | some a => ToText.toText a | none => ""⟩
/-- With a space between them, as in `class='{classes}'`. -/
instance [ToText α] : ToText (List α) := ⟨fun l => " ".intercalate (l.map ToText.toText)⟩
instance [ToText α] : ToText (Array α) := ⟨fun l => ToText.toText l.toList⟩

/-- What can stand between tags in the `{…}` of `html!`. -/
class ToHtml (α : Type) where
  /-- Appends the HTML that shows the value. -/
  append : String → α → String

namespace Html

instance : Append Html := ⟨fun a b => ⟨a.text ++ b.text⟩⟩
instance : EmptyCollection Html := ⟨⟨""⟩⟩

private def isSpecial (c : Char) : Bool := c == '<' || c == '&' || c == '>' || c == '"' || c == '\''

/-- Appends a text, so that a browser shows it as it is, between tags and in the quotes of an attribute. -/
def appendText (html text : String) : String :=
  if text.any isSpecial then text.foldl (init := html) fun html c => match c with
    | '<' => html ++ "&lt;"
    | '>' => html ++ "&gt;"
    | '&' => html ++ "&amp;"
    | '"' => html ++ "&quot;"
    | '\'' => html ++ "&#39;"
    | c => html.push c
  else html ++ text

/-- Appends an address, for `href` and the like. One such as `javascript:…` would be a script, so it becomes `about:invalid`. A picture can be an address
itself: `data:image/png;base64,…`. -/
def appendAddress (html address : String) : String :=
  let start := (address.takeWhile fun c => c != ':' && c != '/' && c != '?' && c != '#').toString
  let isPicture := ["png", "jpeg", "gif", "webp", "avif"].any fun type => address.startsWith s!"data:image/{type};"
  let isSafe := !address.startsWith (start ++ ":") || ["http", "https", "mailto", "tel"].contains start.toLower || isPicture
  appendText html (if isSafe then address else "about:invalid")

/-- Appends the name of an attribute that is there or not, such as `selected`. -/
def appendFlag (html name : String) (isThere : Bool) : String := if isThere then html ++ name else html

/-- The addresses and forms in a piece of HTML, which `export_canister` compares with the pages. The program does not have them. -/
@[inline] def withLinks (_notes : String) (html : Html) : Html := html

/-- A moment, in nanoseconds since 1970: `<time datetime='2026-12-31T14:05:09Z'>2026-12-31 14:05 UTC</time>`. A script in the page can read it there, and
write something like "3 minutes ago" in its place. -/
def time (moment : Nat) : Html :=
  let seconds := moment / 1_000_000_000
  let date := Std.Time.PlainDate.ofEpochDay (.ofNat (seconds / 86400))
  let two (n : Nat) : String := if n < 10 then s!"0{n}" else toString n
  let day := s!"{date.year.toInt}-{two date.month.toNat}-{two date.day.toNat}"
  let clock := s!"{two (seconds / 3600 % 24)}:{two (seconds / 60 % 60)}"
  ⟨s!"<time datetime='{day}T{clock}:{two (seconds % 60)}Z'>{day} {clock} UTC</time>"⟩

end Html

instance : ToHtml Html := ⟨fun html x => html ++ x.text⟩
instance : ToHtml String := ⟨Html.appendText⟩
/-- Everything that can be written as text, such as numbers and principals. -/
instance (priority := low) [ToString α] : ToHtml α := ⟨fun html a => Html.appendText html (toString a)⟩
/-- One after another. -/
instance [ToHtml α] : ToHtml (List α) := ⟨fun html l => l.foldl ToHtml.append html⟩
instance [ToHtml α] : ToHtml (Array α) := ⟨fun html l => l.foldl ToHtml.append html⟩
/-- Nothing for `none`. -/
instance [ToHtml α] : ToHtml (Option α) := ⟨fun html x => match x with | some a => ToHtml.append html a | none => html⟩

end IC.Http

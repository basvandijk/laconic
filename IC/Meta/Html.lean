import Lean
import IC.Http.Html
import IC.Http.Path

/-!
`html!"<li title='{hint}'>{name}</li>"`: HTML with values in it, and `url!"/users/{name}"`: an address with values in it.

Between tags, and in the quotes of an attribute, a value is written so that a browser shows it and never reads it as a tag. In other places a text
could do more, whatever is done to it: in the name of a tag, or in a value without quotes. There `{…}` is an error of the compiler.
-/

namespace IC.Http.HtmlSyntax
open Lean Macro

/-- How far an address is. -/
private inductive Part where
  | start
  /-- Behind one slash at its start. -/
  | slash
  /-- In its first word, which could be `https:`. -/
  | word
  /-- In the path of a page of this canister. -/
  | path
  /-- In an address of another site, or of a person. -/
  | elsewhere
  /-- Behind a `?` or a `#`. -/
  | query
  deriving Inhabited

private def Part.next : Part → Char → Part
  | _, '?' | _, '#' => .query
  | .slash, '/' | .word, ':' => .elsewhere
  | .start, '/' => .slash
  | .start, _ => .word
  | .slash, _ | .word, '/' => .path
  | part, _ => part

/-- The part that comes after this start of an address, in which `{}` stands for a value. -/
private def Part.after (start : String) : Part := start.foldl next .start

/-- Here only a whole part of the path, from one `/` to the next, can be empty, or be one that browsers take out. So values side by side are written as one. -/
private def Part.isPath : Part → Bool
  | .slash | .word | .path | .elsewhere => true
  | .start | .query => false

/-- The text with the value in it, as it has to be written behind this start of an address, in which `{}` stands for a value, and before `next`. Only a path of
this canister is decoded twice (see `Path.encode`). -/
private def fillAddress (start next : String) (text x : Term) : MacroM Term :=
  let isWhole := start.endsWith "/" && (next.toList.head?.all fun c => "/?#".contains c)
  match Part.after start, isWhole with
  | .start, _ => `(Html.appendAddress $text (ToText.toText $x))
  | .query, _ | .elsewhere, false => `(String.append $text (Path.encodeQuery (ToText.toText $x)))
  | .elsewhere, true => `(String.append $text (Path.encodeElsewhere (ToText.toText $x)))
  | _, true => `(String.append $text (Path.encode (ToText.toText $x)))
  | _, false => `(String.append $text (Path.encodeBeside (ToText.toText $x)))

/-- The text behind a value, and whether another value follows that. `parts` are those of an interpolated text, with the value right before number `i`. -/
private def textBehind (parts : Array Syntax) (i : Nat) (literal? : Syntax → Option String) : String × Bool :=
  ((parts[i]?.bind literal?).getD "", i + 1 < parts.size)

/-- Where a browser is when it has read a part of the text. -/
private inductive Place where
  | text
  /-- Right behind `<pre>`, where a browser drops a line feed. -/
  | first
  /-- In the name of a tag. -/
  | tag (name : String)
  /-- In a tag, after its name. `last` is the last attribute, if an `=` can still follow. -/
  | inside (tag last : String)
  | attribute (tag name : String)
  | equals (tag name : String)
  /-- `start` is what there is of the value so far. In it `{}` stands for a value in braces. -/
  | value (tag name : String) (quote : Char) (start : String)
  /-- Behind the value of an attribute such as `selected`, before the quote. -/
  | flag (tag name : String) (quote : Char)
  | unquoted (tag name start : String)
  /-- `read` can be the start of its end. -/
  | comment (read : String)
  /-- In something else that a browser does not show, up to the next `>`, such as `<!DOCTYPE html>`. -/
  | hidden
  /-- In a script, a style sheet, a title or a text field, where a browser knows no tag but this end. Of a text field `read` is a line feed at its start,
  where a browser drops one. -/
  | code (tag : String) (read : String)
  | wrong (message : String)
  deriving Inhabited

private def isSpace (c : Char) : Bool := " \n\t\r\x0c".contains c
private def close (tag : String) : Place :=
  if ["script", "style", "title", "iframe", "xmp", "noembed", "noframes"].contains tag then .code tag "" else if tag == "textarea" then .code tag "\n"
  else if tag == "pre" || tag == "listing" then .first else .text

/-- What a tag counts as behind the value of an attribute. With `<meta http-equiv='refresh' content='5; url=/users/ada'>` a browser goes to the address in
`content` by itself, and with `<link rel='canonical' href='…'>` it loads nothing. -/
private def afterValue (tag name value : String) : String := match tag, name with
  | "meta", "content" => if (value.splitOn "{}").length > 1 then "meta with a value" else tag
  | "meta", "http-equiv" | "meta with a value", "http-equiv" => if value.trimAscii.toString.toLower == "refresh" then "refresh after " ++ tag else tag
  | "link", "rel" =>
    if (value.toLower.splitOn " ").all ["alternate", "author", "canonical", "help", "icon", "license", "me", "next", "prev", "shortcut", ""].contains then "link to" else tag
  | _, _ => tag

private def insideAfter (tag name value : String) : Place := match afterValue tag name value with
  | "refresh after meta with a value" => .wrong "Write `http-equiv='refresh'` before `content`, so that a value in the address there can be encoded"
  | tag => .inside tag ""

/-- Of these elements without tags, the two in which a browser reads a value as text. -/
private def isField (tag : String) : Bool := tag == "title" || tag == "textarea"

/-- One more character, as in the section "Tokenization" of the HTML standard. A difference would let a text of somebody else be more than text. -/
private def step : Place → Char → Place
  | .text, '<' | .first, '<' => .tag ""
  | .text, _ | .first, _ => .text
  | .tag "", c =>
    if c.isAlpha || c == '/' || c == '!' then .tag (String.singleton c.toLower) else if c == '?' then .hidden else if c == '<' then .tag "" else .text
  | .tag "/", c => if c.isAlpha then .tag ("/".push c.toLower) else if c == '>' then .text else .hidden
  | .tag "!", c => if c == '-' then .tag "!-" else if c == '>' then .text else .hidden
  | .tag "!-", c => if c == '-' then .comment "<" else if c == '>' then .text else .hidden
  | .tag name, c => if c == '>' then close name else if isSpace c || c == '/' then .inside name "" else .tag (name.push c.toLower)
  | .inside tag last, c =>
    if c == '>' then close tag else if c == '=' && last != "" then .equals tag last else if isSpace c then .inside tag last else if c == '/' then .inside tag ""
    else .attribute tag (String.singleton c.toLower)
  | .attribute tag name, c =>
    if c == '>' then close tag else if c == '=' then .equals tag name else if isSpace c then .inside tag name else if c == '/' then .inside tag ""
    else .attribute tag (name.push c.toLower)
  | .equals tag name, c =>
    if c == '>' then close tag else if isSpace c then .equals tag name else if c == '"' || c == '\'' then .value tag name c "" else .unquoted tag name (String.singleton c)
  | .value tag name quote start, c => if c == quote then insideAfter tag name start else .value tag name quote (start.push c)
  | .flag tag _ _, _ => .inside tag ""
  | .unquoted tag name start, c =>
    if isSpace c then insideAfter tag name start
    else if c == '>' then match insideAfter tag name start with | .inside tag _ => close tag | place => place
    else .unquoted tag name (start.push c)
  | .comment read, c =>
    if c == '>' && ["<", "<-", "--", "--!"].contains read then .text
    else if c == '-' then .comment (if read == "<" then "<-" else if read == "" || read == "--!" then "-" else "--")
    else .comment (if c == '!' && read == "--" then "--!" else "")
  | .hidden, c => if c == '>' then .text else .hidden
  | .code tag read, c =>
    let ending := "</" ++ tag
    if read == ending && c == '>' then .text else if read == ending && (isSpace c || c == '/') then .inside ("/" ++ tag) "" else
    let more := if c == '<' then "<" else if read.startsWith "<" then read.push c.toLower else ""
    if more == "<!--" && !isField tag then
      .wrong s!"Here `<!--` can keep a browser from seeing the `</{tag}>`. In a script write `'<!' + '--'`; a style sheet needs none"
    else if ending.startsWith more || "<!--".startsWith more && !isField tag then .code tag more
    else if isField tag && read.startsWith "<" && (read != "<" || c.isAlpha || c == '!' || c == '?') then
      .wrong s!"In a `<{tag}>` a browser knows no tags. A `<` that it shows is written `&lt;`"
    else .code tag ""
  | .wrong message, _ => .wrong message

/-- In a script or a style sheet a brace is just a brace. -/
private def Place.hasBraces : Place → Bool
  | .code name _ => name == "script" || name == "style"
  | .wrong _ => true
  | _ => false

/-! ## The text

Lean's own parser for `s!"…"` takes each `{` for the start of a value. In a style sheet and in a script a brace is a brace, and values cannot be there. -/

section
open Lean.Parser

/-- The part of the text that follows, in which `{` begins a value unless it is in a style sheet or in a script. -/
private partial def parsePart (value : ParserFn) (size : Nat) (start : String.Pos.Raw) (place : Place) : ParserFn := fun c s =>
  let i := s.pos
  if c.atEnd i then (s.mkUnexpectedError "unterminated string literal").mkNode interpolatedStrKind size else
  let char := c.get i
  let next := c.next i
  let s := s.setPos next
  if char == '"' then (mkNodeToken interpolatedStrLitKind start true c s).mkNode interpolatedStrKind size
  else if char == '\\' then
    -- Of these characters only quotes and spaces mean something to a browser. A `\` at the end of a line stands for nothing.
    let place := if c.atEnd next || c.get next == '\n' then place else
      step place (match c.get next with | 'n' | 't' | 'r' => ' ' | '"' => '"' | '\'' => '\'' | _ => 'x')
    andthenFn (quotedCharCoreFn isQuotableCharForStrInterpolant true) (parsePart value size start place) c s
  else if char == '{' && !place.hasBraces then
    let s := value c (mkNodeToken interpolatedStrLitKind start true c s)
    let s := if s.hasError || c.get s.pos == '}' then s else s.mkError "'}'"
    if s.hasError then { s with errorMsg := s.errorMsg.map fun e => { e with expected := "a value (a brace of the text is written `\\{`)" :: e.expected } }
    else parsePart value size s.pos place c (s.setPos (c.next s.pos))
  else parsePart value size start (step place char) c s

def htmlTextNoAntiquot (value : Parser) : Parser where
  fn c s :=
    if !c.atEnd s.pos && c.get s.pos == '"' then parsePart (withoutPosition value).fn s.stackSize s.pos .text c (s.next c s.pos)
    else s.mkError "HTML in quotes"
  info := mkAtomicInfo "interpolatedStr"

open PrettyPrinter in
@[combinator_parenthesizer htmlTextNoAntiquot] def htmlTextNoAntiquot.parenthesizer (p : Parenthesizer) : Parenthesizer :=
  Parenthesizer.interpolatedStr.parenthesizer p
open PrettyPrinter in
@[combinator_formatter htmlTextNoAntiquot] def htmlTextNoAntiquot.formatter (p : Formatter) : Formatter := Formatter.interpolatedStr.formatter p

@[run_parser_attribute_hooks] def htmlText : Parser := withAntiquot (mkAntiquot "interpolatedStr" interpolatedStrKind) (htmlTextNoAntiquot termParser)

end

/-- A part of the text, as `isInterpolatedStrLit?` gives it, which would end at a brace that is not written as `\{`. -/
private def literal? (part : Syntax) : Option String := match part with
  | .node info kind #[.atom i text] =>
    let inner := ((text.drop 1).dropEnd 1).toString.foldl (init := ("", false)) fun (all, escaped) c =>
      (if c == '{' && !escaped then all ++ "\\{" else all.push c, c == '\\' && !escaped)
    (Syntax.node info kind #[.atom i ((text.take 1).toString ++ inner.1 ++ (text.takeEnd 1).toString)]).isInterpolatedStrLit?
  | _ => none

/-- HTML with values in `{…}`: `html!"<li title='{hint}'>{name}</li>"`. A text is written so that a browser shows it, whatever is in it. A piece of
`Html` stays as it is, and so do those in a list or an array. In an address, as in `<a href='/users/{name}'>`, a value is written so that the page
gets just this text. An attribute such as `selected` or `checked` takes a `Bool`: `<option selected='{name == present}'>`.

In a `<style>` and in a `<script>` braces are just braces, so no value can be there. A script can read one from an attribute, such as
`<p id='x' data-name='{name}'>`. Elsewhere `\{` is a brace.

`export_canister` warns of a link to a page that is not there, and of a form or a field that no function takes. -/
syntax:max (name := html) "html!" htmlText : term

/-- What `&name;` stands for in quotes, as far as authors need that there. -/
private def character? (name : String) : Option Char := match name.toList with
  | '#' :: 'x' :: digits | '#' :: 'X' :: digits => (digits.foldlM (fun n c => ("0123456789abcdef".toList.idxOf? c.toLower).map (16 * n + ·)) 0).map Char.ofNat
  | '#' :: digits => (String.ofList digits).toNat?.map Char.ofNat
  | _ => [("amp", '&'), ("apos", '\''), ("quot", '"'), ("lt", '<'), ("gt", '>')].lookup name

/-- What the author has written in quotes, as a browser reads it. An apostrophe has to be `&#39;` there, in which the `#` is none of an address. -/
private def decoded (text : String) : String := String.join <| match text.splitOn "&" with
  | [] => []
  | first :: rest => first :: rest.map fun part =>
    let name := (part.takeWhile (· != ';')).toString
    match character? name with
    | some c => c.toString ++ (part.drop (name.length + 1)).toString
    | none => "&" ++ part

/-- An address in quotes, as a browser reads it. It drops tabs and line breaks. It also drops spaces at both ends, which is left to the caller. -/
private def asAddress (text : String) : String := String.ofList ((decoded text).toList.filter fun c => !"\t\n\r".contains c)

private def addresses := ["href", "src", "action", "formaction", "poster", "cite", "data", "xlink:href"]

/-- The address in the value of an attribute, if `start` is what there is of the value so far, and if it has one. -/
private def addressIn? (tag name start : String) : Option String :=
  let start := (asAddress start).trimAsciiStart.toString
  if tag == "refresh after meta" && name == "content" then
    match start.toList.dropWhile fun c => !";,".contains c with
    | [] => none
    | _ :: rest =>
      let trim (chars : List Char) := chars.dropWhile isSpace
      let rest := trim rest
      let rest := if (rest.take 3).map Char.toLower != "url".toList then rest else match trim (rest.drop 3) with | '=' :: rest => trim rest | _ => rest
      some (String.ofList (match rest with | '\'' :: rest | '"' :: rest => rest | _ => rest))
  else if addresses.contains name && (name != "data" || tag == "object") then some start else none

private def Place.addressIn? : Place → Option String
  | .value element name _ start => HtmlSyntax.addressIn? element name start
  | _ => none

/-- Behind this start of an address a value would be a part of a script, or of a page or a style sheet: a browser decodes `%22` there before it reads it. A scheme
with a value in it could become `javascript`. -/
private def isScript (start : String) (tag := "") : Bool :=
  let scheme := (start.takeWhile fun c : Char => !"/?#".contains c).toString.toLower
  scheme.startsWith "javascript:" || scheme.startsWith "data:" && ["script", "link", "iframe", "object", "embed"].contains tag ||
    (match scheme.splitOn ":" with | first :: _ :: _ => (first.splitOn "{}").length > 1 | _ => false)

/-- What there is of the site's name behind `https://` or `//`, if the address so far has no more. -/
private def siteIn? (start : String) : Option String :=
  match (if start.startsWith "//" then "https:" ++ start else start).splitOn "://" with
  | [_, site] => if site.toList.any fun c => "/?#".contains c then none else some site
  | _ => none

/-- Behind a site and nothing else, as in `{site}{…}` and in `https://example.org{…}`, a value would be a part of the site's name. -/
private def endsInSite (start : String) : Bool := match siteIn? start with
  | some site => !site.isEmpty && !".-:".contains site.back
  | none => !start.isEmpty && (start.replace "{}" "").isEmpty

private def joinHint :=
  "Here a value would be a part of the site's name, so a `/` in it is written as `%2F`. Write the one behind the site as text: `https://example.org/{name}`. " ++
  "Two texts that are addresses already can be put together before: `{site ++ path}`"

/-- Who chooses the site of such an address chooses what runs in the page, or how all of it looks. -/
private def loads (tag name : String) : Bool :=
  tag == "script" && name != "cite" || [("link", "href"), ("base", "href"), ("embed", "src"), ("object", "data")].contains (tag, name)

/-- Attributes that count as soon as they are there, whatever is in their quotes. -/
private def flags := ["allowfullscreen", "async", "autofocus", "autoplay", "checked", "controls", "default", "defer", "disabled", "disablepictureinpicture",
  "disableremoteplayback", "formnovalidate", "hidden", "inert", "ismap", "itemscope", "loop", "multiple", "muted", "nomodule", "novalidate", "open",
  "playsinline", "readonly", "required", "reversed", "selected", "shadowrootclonable", "shadowrootdelegatesfocus", "shadowrootserializable", "webkitdirectory"]

/-- The text with the value in it, and where the browser is after that. `next` is the text behind the value. -/
private def fill (place : Place) (next : String) (text x : Term) : MacroM (Term × Place) := do
  match place with
  | .text => return (← `(ToHtml.append $text $x), place)
  | .first => return (← `(ToHtml.append (String.append $text "\n") $x), .text)
  | .value tag name quote start =>
    if tag.startsWith "/" then Macro.throwErrorAt x "A browser drops the attributes of a closing tag"
    if name == "style" then
      Macro.throwErrorAt x "A text in `style` could change how the whole page looks, and load a picture from another site. Choose a class instead, `class='{if n > 50 then \"many\" else \"few\"}'`, or an element such as `<progress value='{n}' max='100'>`"
    if name.startsWith "on" || name == "srcdoc" then
      Macro.throwErrorAt x s!"The browser runs what is in `{name}`, so a text could do there whatever the page can. Put it into another attribute, such as `data-x='\{…}'`, from where a script can read it"
    if ["animate", "set"].contains tag && ["from", "to", "values"].contains name then
      Macro.throwErrorAt x "An animation can change the address of a link, so a text could run there as a script"
    if flags.contains name then Macro.throwErrorAt x (needsBool name)
    if ["srcset", "imagesrcset", "ping"].contains name then
      Macro.throwErrorAt x s!"In `{name}`, a space or a comma in a text would begin another address. Write one address into `src` or `href` instead"
    if name == "http-equiv" then Macro.throwErrorAt x "Here a value could say that a browser goes to another page, so it has to be text, as in `http-equiv='refresh'`"
    let after := Place.value tag name quote (start ++ "{}")
    let some address := addressIn? tag name start |
      if tag == "refresh after meta" && name == "content" then
        Macro.throwErrorAt x "A browser goes to the address in this text, so a value could choose one. Write the seconds as text: `content='5; url=/users/{name}'`"
      return (← `(Html.appendText $text (ToText.toText $x)), after)
    if isScript address tag then
      Macro.throwErrorAt x "A browser can read this address as code, so a text could do there whatever the page can. Put it into another attribute, such as `data-x='{…}'`, from where a script can read it"
    if address.trimAscii.toString.toLower.startsWith "data:" && (address.splitOn ";base64,").length == 1 then
      Macro.throwErrorAt x "A browser decodes this address before it reads what is in it, so there a text could be more than a text. A value can stand only behind `;base64,`"
    if loads tag name && (address.isEmpty || (siteIn? address).isSome) then
      Macro.throwErrorAt x <| s!"Who chooses this address chooses what runs in the page, or how it looks. So its beginning has to be text, as in `{name}='/files/\{x}'`" ++
        if tag == "link" then ", or there has to be a `rel` before it that loads nothing, such as `rel='canonical'`" else ""
    if endsInSite address then Macro.throwErrorAt x joinHint
    let next := match next.splitOn (String.singleton quote) with
      | [] | [_] => asAddress next
      | next :: _ => (asAddress next).trimAsciiEnd.toString
    return (← fillAddress address next text x, after)
  | .flag _ name _ => Macro.throwErrorAt x (needsBool name)
  | .equals _ name | .unquoted _ name _ => Macro.throwErrorAt x s!"This value needs quotes: `{name}='\{…}'`"
  | .code tag read =>
    unless isField tag do Macro.throwErrorAt x s!"A value cannot be in the element `{tag}`, in which a browser decodes nothing"
    if read.startsWith "<" then Macro.throwErrorAt x inTag
    return (← if read == "\n" then `(ToHtml.append (String.append $text "\n") $x) else `(ToHtml.append $text $x), .code tag "")
  | .comment _ | .hidden => Macro.throwErrorAt x "In a comment nobody sees this"
  | .tag _ | .inside .. | .attribute .. | .wrong _ => Macro.throwErrorAt x inTag
where
  inTag := "A value cannot be a part of a tag. It can stand between tags, and in the quotes of an attribute: `<a title='{x}'>{y}</a>`. For an attribute that is there or not, there is `<option selected='{b}'>`"
  needsBool (name : String) := s!"`{name}` is there or not, so its value is one `Bool` and nothing else: `{name}='\{b}'`"

/-- The tag, the attribute and the quote, if what comes next says whether an attribute such as `selected` is there. -/
private def Place.flag? : Place → Option (String × String × Char)
  | .value element name quote "" => if flags.contains name then some (element, name, quote) else none
  | _ => none

/-- A text without the start of an attribute at its end, such as `selected='`. -/
private def withoutAttribute (text name : String) : String :=
  let text := (text.dropEnd 1).trimAsciiEnd
  ((text.dropEnd 1).trimAsciiEnd.dropEnd name.length).toString

/-! ## Links

Next to the text there are notes of the addresses in it, and of the fields of its forms, which `export_canister` compares with the pages
(`checkLinks` in IC/Meta/Pages.lean). In an address, `{}` stands for a value. -/

/-- A note is a line whose parts have tabs between them, since browsers drop both in an address. They are a method, or `*` for any, an address, and the names
of fields. `kind` says what it means:

* `part`: something leads there. Code can add to this address.
* `link`: something leads there, and this is the whole address.
* `start`: a form is sent there.
* `field`: a form is sent there that has these fields.
* `form`: a form is sent there that has these fields, and no others. -/
private def noteOf (kind method address : String) (fields : List String := []) : String :=
  "\t".intercalate ((kind :: method :: address :: fields).map fun part => String.ofList (part.toList.filter (!"\t\r\n".toList.contains ·)))

private structure Form where
  method : String
  address : String
  /-- Can a value or a script add others? -/
  isOpen : Bool
  fields : List String := []
  /-- What sends it: the method, the address, and the name of the button, which is a field too. -/
  buttons : List (String × String × Option String) := []

private structure Links where
  /-- The attributes of the present tag. -/
  attributes : List (String × String) := []
  form? : Option Form := none
  notes : List String := []

/-- Notes what the present form sends, and where. `isWhole` says whether its end is in the text. -/
private def Links.endForm (l : Links) (isWhole : Bool) : Links := match l.form? with
  | none => l
  | some form =>
    -- If each button has an address of its own, nothing is sent to that of the form.
    let targets := if form.buttons.isEmpty then [(form.method, form.address)] else (form.buttons.map fun (method, address, _) => (method, address)).eraseDups
    let names := form.buttons.filterMap (·.2.2)
    let notes := targets.flatMap fun (method, address) =>
      let ofButtons := form.buttons.filterMap fun (method', address', name?) => if method == method' && address == address' then name? else none
      -- Of two functions that take the same form, each can leave out what is meant for the other.
      let fields := if targets.length == 1 then form.fields ++ ofButtons else ofButtons
      noteOf "start" method address :: fields.map (fun name => noteOf "field" method address [name]) ++
        if isWhole && !form.isOpen then [noteOf "form" method address (form.fields ++ names)] else []
    { l with form? := none, notes := notes.reverse ++ l.notes }

private def Links.endTag (l : Links) (tag : String) : Links :=
  let get (name : String) := (l.attributes.lookup name).map decoded
  let address (name : String) := (l.attributes.lookup name).map fun value => (asAddress value).trimAscii.toString
  let l := { l with attributes := [] }
  match tag with
  | "form" =>
    -- With an `id`, it can have fields outside.
    { l.endForm false with form? := some { method := ((get "method").getD "get").toUpper, address := (address "action").getD "", isOpen := (get "id").isSome } }
  | "/form" => l.endForm true
  | _ =>
    let links := if tag == "base" then [] else (addresses.erase "formaction").filterMap fun name => (address name).bind (addressIn? tag name)
    let l := { l with notes := links.reverse.map (noteOf "link" "GET") ++ l.notes }
    let type := ((get "type").getD "").toLower
    let withField (form : Form) : Form :=
      if type == "button" || type == "reset" then form
      else if tag == "button" || type == "submit" || type == "image" then
        { form with buttons := (((get "formmethod").getD form.method).toUpper, (address "formaction").getD form.address, get "name") :: form.buttons }
      else match get "name" with
        | some name => if (name.splitOn "{}").length > 1 then { form with isOpen := true } else { form with fields := form.fields ++ [name] }
        | none => form
    -- A script makes a tag with a `-`, which can be a field too. A picture also sends the place of the click, and `dirname` another field.
    let l := if tag.contains '-' || (get "dirname").isSome || tag == "input" && type == "image" then { l with form? := l.form?.map ({ · with isOpen := true }) } else l
    -- With one of these two attributes it is a part of another form, or sends nothing.
    if ["input", "select", "textarea", "button"].contains tag && (get "form").isNone && (get "disabled").isNone then { l with form? := l.form?.map withField } else l

private def Place.tag? : Place → Option String
  | .tag name | .inside name _ | .attribute name _ | .equals name _ | .value name .. | .flag name .. | .unquoted name .. => some name
  | .text | .first | .comment _ | .hidden | .code .. | .wrong _ => none

/-- What one character adds, which the browser has read `before` it and `after` it. A browser takes the first of two attributes with the same name. -/
private def Links.step (l : Links) (before after : Place) : Links :=
  let l := match before, after with
    | .attribute .., .attribute .. | .value .., .value .. | .unquoted .., .unquoted .. => l
    | .attribute _ name, _ => { l with attributes := l.attributes ++ [(name, "")] }
    | .value _ name _ value, _ | .unquoted _ name value, _ => { l with attributes := l.attributes.dropLast ++ [(name, value)] }
    | _, _ => l
  match before.tag?, after.tag? with
  | some tag, none => l.endTag tag
  | _, _ => l

private def quoteHint := "If it is there, a `\"` has ended the text: write `'` or `\\\"`"

macro_rules (kind := html)
  | `(html! $html:interpolatedStr) => do
    let mut place := Place.text
    let mut links : Links := {}
    let mut text : Term := quote ""
    let mut literal := ""
    -- Lean cannot nest as many terms in each other as a long page has values. So after each hundredth part, what there is so far gets a name.
    let mut beginnings : Array Term := #[]
    -- Values side by side in the path of an address, which are written as one.
    let mut beside : Option Term := none
    let append (text : Term) (literal : String) : MacroM Term :=
      if literal.isEmpty then return text else `(String.append $text $(Syntax.mkStrLit literal))
    for part in html.raw.getArgs, i in [1:html.raw.getNumArgs + 1] do
      if let some more := literal? part then
        -- Between values that are written as one, there is no text, and the one before them comes with the last.
        if beside.isNone then literal := more
        if let .flag _ name quote := place then
          unless more.startsWith quote do Macro.throwErrorAt html (fill.needsBool name)
          literal := (more.drop 1).toString
          -- Behind a quote another attribute can begin without a space.
          if literal.toList.head?.any fun c => !isSpace c && c != '>' then literal := " " ++ literal
        (place, links) := more.foldl (init := (place, links)) fun (place, links) c => let after := step place c; (after, links.step place after)
        if let .wrong message := place then Macro.throwErrorAt html message
      else if let some (tag, name, quote) := place.flag? then
        text ← `(Html.appendFlag $(← append text (withoutAttribute literal name)) $(Syntax.mkStrLit name) $(⟨part⟩))
        place := .flag tag name quote
        -- Nobody knows here whether the attribute is there.
        links := { links with attributes := links.attributes.dropLast }
      else
        let (next, hasMore) := textBehind html.raw.getArgs i literal?
        let value ← match beside with
          | some values => `(String.append $values (ToText.toText $(⟨part⟩)))
          | none => pure ⟨part⟩
        if next.isEmpty && hasMore && place.addressIn?.any fun address => (Part.after address).isPath then beside := some (← `(ToText.toText $value))
        else
          (text, place) ← fill place next (← append text literal) value
          beside := none
          -- The value can be HTML with fields in it.
          if place matches .text then links := { links with form? := links.form?.map ({ · with isOpen := true }) }
      if i % 100 == 0 then
        beginnings := beginnings.push text
        text ← `(beginning)
    text ← append text literal
    match place with
    | .text | .first =>
      let mut page : Term ← `((Html.raw $text : Html))
      let notes := (links.endForm false).notes
      unless notes.isEmpty do page ← `(Html.withLinks $(Syntax.mkStrLit ("\n".intercalate notes)) $page)
      for beginning in beginnings.reverse do page ← `(let beginning : String := $beginning; $page)
      return page
    | .comment _ => Macro.throwErrorAt html "The text ends in a comment, which needs `-->`"
    | .hidden | .wrong _ => Macro.throwErrorAt html "The text ends in a tag, which needs `>`"
    | .code tag _ => Macro.throwErrorAt html s!"The text ends in a `<{tag}>`, which needs `</{tag}>`. {quoteHint}"
    | .tag name | .inside name _ | .attribute name _ | .equals name _ | .value name .. | .flag name .. | .unquoted name .. =>
      let name := if name.startsWith "refresh after " then "meta" else (name.splitOn " ").headD ""
      Macro.throwErrorAt html s!"The text ends in the tag `<{name}`, or in a value in it. Perhaps a quote or a `>` is missing. {quoteHint}"

/-- An address with values in it: `url!"/users/{name}?page={n}"`. Each value is written so that the page gets just this text.

A script that makes such an address encodes a value in the path twice: `encodeURIComponent(encodeURIComponent(name).replaceAll('.', '%2E')) || '%25'`. The
reason is that gateways decode a path before they divide it at each `/`, and drop empty parts, and that browsers take out parts such as `..`. -/
syntax:max (name := url) "url!" interpolatedStr(term) : term

macro_rules (kind := url)
  | `(url! $url:interpolatedStr) => do
    let mut text : Term := quote ""
    let mut address := ""
    let mut beside : Option Term := none
    for piece in url.raw.getArgs, i in [1:url.raw.getNumArgs + 1] do
      match piece.isInterpolatedStrLit? with
      | some literal =>
        address := address ++ literal
        unless literal.isEmpty do text ← `(String.append $text $(Syntax.mkStrLit (Path.encodeText literal)))
      | none =>
        if address.isEmpty then Macro.throwErrorAt piece "An address begins with text, such as `url!\"/users/{name}\"`"
        if endsInSite address then Macro.throwErrorAt piece joinHint
        if isScript address then Macro.throwErrorAt piece "A browser can read this address as code, so a text could do there whatever the page can"
        let (next, hasMore) := textBehind url.raw.getArgs i (·.isInterpolatedStrLit?)
        let value ← match beside with
          | some values => `(String.append $values (ToText.toText $(⟨piece⟩)))
          | none => pure ⟨piece⟩
        if next.isEmpty && hasMore && (Part.after address).isPath then beside := some (← `(ToText.toText $value))
        else
          text ← fillAddress address next text value
          address := address ++ "{}"
          beside := none
    `(Path.withLink $(Syntax.mkStrLit (noteOf "part" "*" address)) $text)

end IC.Http.HtmlSyntax

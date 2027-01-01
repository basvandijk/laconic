/-
`html!` and `url!`: each text has to come out of a browser as it went in, and change nothing else. What a browser makes of a page says a reader that is written
after the section "Tokenization" of the HTML standard, and shares nothing with the library.
-/
import IC
import Tests.Random

namespace Tests.Html

open IC.Http

/-! ## What a browser reads -/

inductive Token where
  | text (text : String)
  | tag (name : String) (attributes : List (String × String))
  /-- `</p>` -/
  | closing (name : String)
  | comment (text : String)
  deriving BEq, Repr, Inhabited

private def isSpace (c : Char) : Bool := " \n\t\x0c".contains c
/-- Does the name of a tag or of an attribute end here? -/
private def endsName (c : Char) : Bool := isSpace c || c == '/' || c == '>'

/-- What a `&` and the characters behind it stand for, and what follows. Of the names in the standard this knows a few. All but one count without a `;`. -/
private def reference (isInTag : Bool) (rest : List Char) : String × List Char :=
  let none := ("&", rest)
  let withoutSemicolon (rest : List Char) := if rest.head? == some ';' then rest.tail else rest
  match rest with
  | '#' :: rest =>
    let (base, digits) := if rest.head?.any (·.toLower == 'x') then (16, rest.tail) else (10, rest)
    let number := digits.takeWhile fun c => c.isDigit || base == 16 && "abcdef".contains c.toLower
    if number.isEmpty then none else
    let code := number.foldl (fun n c => n * base + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0
    (String.singleton (Char.ofNat code), withoutSemicolon (digits.drop number.length))
  | 'a' :: 'p' :: 'o' :: 's' :: ';' :: rest => ("'", rest)
  | _ => match [("lt", "<"), ("gt", ">"), ("amp", "&"), ("quot", "\""), ("copy", "©"), ("not", "¬")].find? (·.1.toList.isPrefixOf rest) with
    | .none => none
    | some (name, text) =>
      let rest := rest.drop name.length
      if isInTag && rest.head?.any fun c => c == '=' || c.isAlphanum then none else (text, withoutSemicolon rest)

private partial def decoded (isInTag : Bool) (chars : List Char) (out := "") : String := match chars with
  | '&' :: rest => let (text, rest) := reference isInTag rest; decoded isInTag rest (out ++ text)
  | c :: rest => decoded isInTag rest (out.push c)
  | [] => out

/-- The attributes of a tag, and what comes behind its `>`. A tag without one is nothing at all. -/
private partial def attributes (chars : List Char) (found : List (String × String) := []) : Option (List (String × String) × List Char) :=
  match chars.dropWhile fun c => isSpace c || c == '/' with
  | [] => none
  | '>' :: rest => some (found.reverse, rest)
  | c :: rest =>
    -- An `=` can be the first character of a name.
    let (name, rest) := rest.span fun c => !(endsName c || c == '=')
    let name := (String.ofList (c :: name)).toLower
    -- If a name comes twice, the first one counts.
    let add (value : List Char) := if (found.lookup name).isSome then found else (name, decoded true value) :: found
    match rest.dropWhile isSpace with
    | '=' :: rest => match rest.dropWhile isSpace with
      | [] => none
      | '>' :: rest => attributes ('>' :: rest) (add [])
      | c :: rest =>
        if c == '"' || c == '\'' then
          let (value, rest) := rest.span (· != c)
          if rest.isEmpty then none else attributes rest.tail (add value)
        else
          let (value, rest) := (c :: rest).span fun c => !(isSpace c || c == '>')
          attributes rest (add value)
    | rest => attributes rest (add [])

private def startsWith (chars : List Char) (text : String) : Bool := (chars.take text.length).map Char.toLower == text.toList
private def startsWithTag (chars : List Char) (tag : String) : Bool := startsWith chars tag && (chars.drop tag.length).head?.any endsName

/-- The contents of an element in which a browser knows no tag but its end. -/
private partial def contents (tag : String) (chars : List Char) (out : List Char := []) : List Char × List Char := match chars with
  | [] => (out.reverse, [])
  | c :: rest => if startsWithTag chars s!"</{tag}" then (out.reverse, chars) else contents tag rest (c :: out)

/-- The contents of a script. Behind `<!--` there can be another `<script>` in it, with its end. `depth` counts these two. -/
private partial def script (chars : List Char) (depth := 0) (out : List Char := []) : List Char × List Char :=
  let go (n depth : Nat) := script (chars.drop n) depth ((chars.take n).reverse ++ out)
  if chars.isEmpty || depth < 2 && startsWithTag chars "</script" then (out.reverse, chars)
  -- The two dashes can also be those of `-->`.
  else if depth == 0 && startsWith chars "<!--" then go 2 1
  else if depth > 0 && startsWith chars "-->" then go 3 0
  else if depth == 1 && startsWithTag chars "<script" then go 7 2
  else if depth == 2 && startsWithTag chars "</script" then go 8 1
  else go 1 depth

private partial def comment (chars : List Char) (out : List Char := []) : List Char × List Char :=
  if out.isEmpty && startsWith chars ">" then ([], chars.drop 1) else if out.isEmpty && startsWith chars "->" then ([], chars.drop 2)
  else if startsWith chars "-->" then (out.reverse, chars.drop 3) else if startsWith chars "--!>" then (out.reverse, chars.drop 4)
  else match chars with
    | c :: rest => comment rest (c :: out)
    | [] => (out.reverse, [])

private def addText (found : Array Token) (text : String) : Array Token :=
  if text.isEmpty then found else match found.back? with
    | some (.text before) => found.pop.push (.text (before ++ text))
    | _ => found.push (.text text)

private partial def tokens (chars : List Char) (found : Array Token := #[]) : Array Token := Id.run do
  let '<' :: rest := chars |
    if chars.isEmpty then return found
    let (text, rest) := chars.span (· != '<')
    return tokens rest (addText found (decoded false text))
  if startsWith rest "!--" then
    let (text, rest) := comment (rest.drop 3)
    return tokens rest (found.push (.comment (String.ofList text)))
  if startsWith rest "/>" then return tokens (rest.drop 2) found
  let isClosing := startsWith rest "/"
  let inTag := if isClosing then rest.drop 1 else rest
  unless inTag.head?.any (·.isAlpha) do
    unless startsWith rest "!" || startsWith rest "?" || isClosing && !inTag.isEmpty do return tokens rest (addText found "<")
    let (text, rest) := rest.span (· != '>')
    return tokens (rest.drop 1) (found.push (.comment (String.ofList text)))
  let (name, inTag) := inTag.span (!endsName ·)
  let name := (String.ofList name).toLower
  let some (list, rest) := attributes inTag | return found
  if isClosing then return tokens rest (found.push (.closing name))
  let found := found.push (.tag name list)
  let rest := if ["pre", "listing", "textarea"].contains name && rest.head? == some '\n' then rest.tail else rest
  if ["title", "textarea"].contains name then
    let (text, rest) := contents name rest
    return tokens rest (addText found (decoded false text))
  if ["script", "style", "xmp", "iframe", "noembed", "noframes"].contains name then
    let (text, rest) := if name == "script" then script rest else contents name rest
    return tokens rest (addText found (String.ofList text))
  return tokens rest found

/-- What a browser makes of a page. It knows no line breaks but `\n`. -/
def read (html : Html) : Array Token := tokens ((html.text.replace "\r\n" "\n").replace "\r" "\n").toList

/-! ## Texts -/

/-- Parts of texts that mean something in HTML, in an address, or in a proof. -/
private def parts : Array String := #["<", ">", "&", "\"", "'", "/", "\\", "`", "=", " ", "\n", "\t", "{", "}", "(", ")", "%", "#", "?", ":", ";", "+",
  ".", "..", "*", "$", "|", "^", "[", "]", "~", "@", "!", ",", "-", "--", "a", "B", "7", "ü", "漢", "😀", "\u00a0", "\u200b", "\u2028", "&lt;", "lt;",
  "&amp;", "amp;", "&#39;", "#60;", "#x3c;", "&copy", "copy", "not", "%2F", "%252F", "%25", "%41", "%zz", "<b>", "<script>", "</script>", "</style>",
  "</title>", "</textarea>", "</p>", "<!--", "-->", "--!>", "]]>", "<b", "javascript:", "JavaScript:", "data:text/html,", "data:image/png;base64,",
  "vbscript:", "http://", "https://", "mailto:", "//", "<*>", "<$>", "onclick=", "' onclick='", "\" onclick=\"", " x ", "ic_env"]

def anyText : Gen String := return String.join (← times (← below 6) (pick parts))

/-! ## HTML of all kinds

This HTML is made while the tests are compiled, each piece with a value at a random place. -/

private def spaces := #[" ", " ", " ", "\n", "  ", "\t"]
private def tags := #["p", "a", "div", "b", "script", "style", "textarea", "title", "pre", "svg", "select", "option", "iframe", "xmp", "table", "br",
  "input", "form", "SCRIPT", "Style", "TEXTAREA", "Title", "listing", "noembed", "noscript", "my-element", "meta", "object"]
private def words := #["x", "a b", "a < b", "a &lt; b", "1<2", "a > b", "\"x\"", "it's", "a & b", "\n", " ", "=", "/", "<", "<<", "< p>", "<3", "&",
  "]]>", "-->", "{", "}"]
private def others := #["<!-- x -->", "<!-- a > b -->", "<!---->", "<!-- <p> -->", "<!DOCTYPE html>", "<?xml version=\"1.0\"?>", "<!-->", "<!--->",
  "<!-- x --!>", "<!-- x -- y -->", "<!x>", "</>", "</ x>", "<!-- x --->", "<!->", "<!-x>", "<!>", "<!-- x --!-->", "<!-- x --!y -->", "<!-- <!-->",
  "<!-- x -!>", "</3>", "<!x '>'>", "<!----!>", "<!--->x-->", "<!---!>x-->", "<!---x>y-->", "<!-- x --!->y-->",
  "<!DOCTYPE html PUBLIC \"-//W3C//DTD HTML 4.01//EN\"\n  \"x\">"]
private def inScript := #["if (a < b) { c() }", "let x = '</p>'", "", "<!-- x -->", "a</b", "<!-- <script> x </script> -->", "</scrip", "</script x",
  "<!-", "<!", "'<!' + '--'"]
private def inStyle := #["p > a { b: c }", "", "/* </p> */", "<!-- p {} -->", "a</style"]
private def inField := #["x", "", "\nx", "a < b", "a <b", "<p>x</p>", "&lt;", "<!-- x -->", "x</", "x<", "</titl", "<3", "x </b>"]

private def anyAttribute : Gen String := do
  let name ← pick #["class", "href", "title", "value", "data-x", "id", "selected", "CLASS", "name", "@click", "alt", "", "data", "content"]
  let equals ← pick #["=", "=", "=", " = ", "= ", "\n=\n"]
  let value ← pick #["x", "", "a b", "/x/y", "a>b", "a<b", "<p>", "</script>", "</title>", "-->", "a=b", "&amp;", "it"]
  match ← below 10 with
    | 0 => return name
    | 1 => return name ++ equals ++ (← pick #["x", "/x/y", "a=b", "a/"])
    | 2 | 3 | 4 => return s!"{name}{equals}\"{value}\""
    | _ => return s!"{name}{equals}'{value}'"

private def anyTag (name : String) : Gen String := do
  let attributes ← times (← pick #[0, 0, 1, 1, 2]) (return (← pick spaces) ++ (← anyAttribute))
  return s!"<{name}{String.join attributes}{← pick #["", "", " ", "\n"]}{← pick #["", "", "", "/"]}>"

private def anyPiece : Nat → Gen String
  | 0 => pick words
  | depth + 1 => do
    let tag ← pick tags
    match ← below 10 with
    | 0 | 1 => pick words
    | 2 => pick others
    | 3 => anyTag tag
    | 4 => return s!"</{tag}{← pick #[">", " >", "\n>", " x='y'>", "/>"]}"
    | _ =>
      let inside ← match tag.toLower with
        | "script" => pick inScript
        | "style" => pick inStyle
        | "textarea" | "title" => pick inField
        | _ => return String.join (← times (← below 3) (anyPiece depth))
      return s!"{← anyTag tag}{inside}</{tag}>"

/-- Random HTML, and the place for a value in it. Now and then a character is missing, or there is one too many. -/
private def anyHtml : Gen (List Char × List Char) := do
  let mut html := (String.join (← times ((← below 3) + 1) (anyPiece 3))).toList
  if ← once 4 then html := html.eraseIdx (← below html.length)
  if ← once 6 then html := html.insertIdx (← below html.length) (← pick #['<', '>', '"', '\'', '=', '/', ' ', '-', '!', '\n'])
  return html.splitAt (← below (html.length + 1))

/-- It stands for the value, and for nothing that a browser knows. -/
private def mark := "qqmarkqq"

open Lean Elab Term in
/-- Functions that make random HTML with a text in it, each with its source. And what `html!` refuses: the HTML with the mark in it, and the message. -/
elab "any_html% " seed:num count:num : term => do
  let type := Lean.mkConst ``Html
  let textToHtml ← mkArrow (Lean.mkConst ``String) type
  let mut found := #[]
  let mut refused : Array (String × String) := #[]
  let mut g := mkStdGen seed.getNat
  for _ in [0:count.getNat] do
    let ((before, after), g') := anyHtml.run g
    g := g'
    -- What an author writes as `&{x}` can become one character together with the text, and that is meant.
    if (before.reverse.takeWhile fun c => c.isAlphanum || c == '#' || c == '&').contains '&' then continue
    let written (html : List Char) := String.join (html.map fun | '"' => "\\\"" | '\\' => "\\\\" | '{' => "\\{" | c => c.toString)
    let source := s!"{written before}\{text}{written after}"
    let .ok code := Parser.runParserCategory (← getEnv) `term s!"fun text : String => (html!\"{source}\" : IC.Http.Html)"
      | throwError "this cannot be read: {source}"
    let state ← saveState
    try
      let function ← elabTermAndSynthesize code textToHtml
      if let some message := (← Core.getMessageLog).toList.find? (·.severity matches .error) then throwError message.data
      found := found.push (← Meta.mkAppM ``Prod.mk #[mkStrLit source, function])
    catch e =>
      let message ← e.toMessageData.toString
      state.restore
      refused := refused.push (String.ofList before ++ mark ++ String.ofList after, message)
  Meta.mkAppM ``Prod.mk #[← Meta.mkArrayLit (← Meta.mkAppM ``Prod #[Lean.mkConst ``String, textToHtml]) found.toList, toExpr refused]

private def pieces : Array (String × (String → Html)) × Array (String × String) := any_html% 1 2000
#guard pieces.1.size > 600

/-! ## The comparison -/

/-- Attributes with an address, in which a value is encoded. What becomes of it is checked below. -/
private def isAddress (tag name : String) : Bool :=
  ["href", "src", "action", "formaction", "poster", "cite", "xlink:href"].contains name || tag == "object" && name == "data"

/-- The same page with another text in the place of the mark. -/
private def withText (text : String) (page : Array Token) : Array Token :=
  let put (place : String) := text.intercalate (place.splitOn mark)
  (page.map fun
    | .text place => .text (put place)
    | .tag tag list => .tag tag (list.map fun (name, value) => (name, if isAddress tag name then value else put value))
    | token => token).filter (· != .text "")

private def withoutAddresses (page : Array Token) : Array Token := page.map fun
  | .tag tag list => .tag tag (list.map fun (name, value) => (name, if isAddress tag name then "" else value))
  | token => token

/-- How often the mark is in a text or in the value of an attribute, and whether braces were braces because it is in a script or in a style sheet. -/
private def marks (page : Array Token) : Nat × Bool := Id.run do
  let count (text : String) := (text.splitOn mark).length - 1
  let mut (found, isCode, before) := (0, false, Token.text "")
  for token in page do
    match token with
    | .text text =>
      found := found + count text
      if text.contains "{text}" then isCode := (before matches .tag "script" _ | .tag "style" _)
    | .tag _ list => for (_, value) in list do found := found + count value
    | _ => continue
    before := token
  return (found, isCode)

/-- A text stands where the mark has stood, and nothing else has changed. -/
def anywhere : Gen (Option String) := do
  let (source, make) ← pick pieces.1
  let text ← anyText
  let page := read (make mark)
  let wrong (what : String) := some s!"html!{source.quote} with {text.quote}: {what}\n  {(make text).text.quote}"
  match marks page with
  | (0, true) => return if (make text).text == (make mark).text then none else wrong "braces are braces there"
  | (1, false) =>
    if withoutAddresses (read (make text)) == withoutAddresses (withText text page) then return none
    return wrong s!"{repr (read (make text))} and not {repr (withText text page)}"
  | (n, _) => return wrong s!"a browser finds it {n} times"

/-- Where `html!` says that nobody sees a value, a browser does not read it as text. (What it says otherwise is in `Tests.HtmlRejected`.) -/
def nowhere : Option String := pieces.2.findSome? fun (html, message) =>
  let isNowhere := ["In a comment", "A value cannot be", "A browser drops"].any fun (start : String) => message.startsWith start
  let page := read (.raw html)
  let isInCode := (page.toList.zip (page.toList.drop 1)).any fun
    | (.tag name _, .text text) => text.contains mark && ["script", "style", "iframe", "xmp", "noembed", "noframes"].contains name
    | _ => false
  -- Behind a `<` and letters, a text such as `/title>` or `e>` would be a part of a tag.
  let before := ((html.splitOn mark).headD "").toList.reverse
  let isInTag := (before.dropWhile fun c => c.isAlphanum || "/!-".contains c).head? == some '<'
  if isNowhere && (marks page).1 > 0 && !isInCode && !isInTag then some s!"html!{html.quote}: {message}\n  {repr page}" else none

/-! ## Places

What a browser has to find, with an address decoded as the one decodes it who answers it. -/

/-- Decodes `%41`. -/
private def unescaped (text : String) : String :=
  let digit? (c : Char) := "0123456789abcdef".toList.idxOf? c.toLower
  let rec go (bytes : ByteArray) : List Char → ByteArray
    | '%' :: a :: b :: rest => match digit? a, digit? b with
      | some a, some b => go (bytes.push (16 * a + b).toUInt8) rest
      | _, _ => go (bytes ++ "%".toUTF8) (a :: b :: rest)
    | c :: rest => go (bytes ++ c.toString.toUTF8) rest
    | [] => bytes
  (String.fromUTF8? (go .empty text.toList)).getD "no text"

/-- The parts of a path as a page gets them: gateways decode it, divide it at each `/` and drop what is empty, and the page decodes each part once more. -/
private def pathOf (address : String) : List String :=
  let parts := ((unescaped ((address.splitOn "?").headD "")).splitOn "/").filter (!·.isEmpty)
  -- A browser takes out these two before it asks for a page.
  if parts.any (["." , ".."].contains ·) then ["a part is missing"] else parts.map fun part => if part == "%" then "" else unescaped part

/-- The fields behind the `?`. -/
private def fieldsOf (address : String) : List (String × String) :=
  ((((address.splitOn "#").headD "").splitOn "?").getD 1 "").splitOn "&" |>.map fun field => match field.splitOn "=" with
    | [name, value] => (unescaped name, unescaped (value.replace "+" " "))
    | _ => ("no field", field)

/-- Can this stand in an address as it is? -/
private def isEncoded (address : String) : Bool := address.toList.all fun c => c.isAlphanum || "-._~%/?&=#:@*$".contains c

/-- What a link to a text may be: the same text, or no address at all if a browser could take its beginning for a scheme that leads to no page. -/
private def isSafe (address text : String) : Bool := Id.run do
  -- A browser drops these characters before it looks for a scheme.
  let seen := String.ofList ((text.toList.dropWhile (· ≤ ' ')).filter fun c => !"\n\t".contains c)
  let scheme := (seen.takeWhile fun (c : Char) => c.isAlphanum || "+-.".contains c).toString
  let hasScheme := seen.startsWith (scheme ++ ":") && scheme.toList.head?.any (·.isAlpha)
  let isPicture := seen.toLower.startsWith "data:image/"
  if hasScheme && !["http", "https", "mailto", "tel"].contains scheme.toLower && !isPicture then return address == "about:invalid"
  return address == text || text.contains ':' && address == "about:invalid"

private def valueOf (name : String) : Token → String
  | .tag _ list => (list.lookup name).getD "no such attribute"
  | _ => "no tag"

private def compare [BEq α] [Repr α] (what : String) (is wanted : α) : Option String :=
  if is == wanted then none else some s!"{what} is {repr is}, and not {repr wanted}"

private def reads (page : Html) (wanted : Array Token) : Option String :=
  compare s!"what a browser reads in {page.text.quote}" (read page) (wanted.filter (· != .text ""))

/-- A text in each of the places that there are, and other values. -/
def places : Gen (Option String) := do
  let (a, b, n, yes) := (← anyText, ← anyText, ← below 1000, ← once 2)
  let small : Html := html!"<b>{a}</b>"
  let bold : Array Token := #[.tag "b" [], .text a, .closing "b"]
  -- Between tags
  return reads html!"<p>{a}</p>{b}" #[.tag "p" [], .text a, .closing "p", .text b]
    <|> reads html!"<ul>{[a, b].map fun text => html!"<li>{text}</li>"}</ul>"
      #[.tag "ul" [], .tag "li" [], .text a, .closing "li", .tag "li" [], .text b, .closing "li", .closing "ul"]
    <|> reads html!"{#[a, b]}, {n}{some b}{(none : Option Nat)}{small}{#[small, small]}" (#[.text s!"{a}{b}, {n}{b}"] ++ bold ++ bold ++ bold)
    -- A browser drops a line feed right behind these tags.
    <|> reads html!"<textarea>{a}</textarea><textarea name='x'>{b}</textarea><title>{a} - {b}</title >"
      #[.tag "textarea" [], .text a, .closing "textarea", .tag "textarea" [("name", "x")], .text b, .closing "textarea",
        .tag "title" [], .text s!"{a} - {b}", .closing "title"]
    <|> reads html!"<pre>{a}</pre><pre>{small}</pre><listing>{a}"
      (#[.tag "pre" [], .text a, .closing "pre", .tag "pre" []] ++ bold ++ #[.closing "pre", .tag "listing" [], .text a])
    -- In the quotes of an attribute
    <|> reads html!"<p title='{a}' class = \"x {b} {n}\" id='{some a}{(none : Option String)}'>" #[.tag "p" [("title", a), ("class", s!"x {b} {n}"), ("id", a)]]
    <|> reads html!"<my-chart class='{[a, b]}' data='{#[some n, none, some 7]}'>" #[.tag "my-chart" [("class", s!"{a} {b}"), ("data", s!"{n}  7")]]
    <|> reads html!"<option value='{a}' selected='{yes}'>{b}<input checked = \"{!yes}\" name='{b}'>"
      #[.tag "option" (("value", a) :: if yes then [("selected", "")] else []), .text b,
        .tag "input" ((if yes then [] else [("checked", "")]) ++ [("name", b)])]
    -- Without a space between two attributes
    <|> reads html!"<input checked='{yes}'name='{b}'disabled='{!yes}'><input checked='{yes}'/><input name='{a}'checked='{yes}'>"
      #[.tag "input" ((if yes then [("checked", "")] else []) ++ ("name", b) :: if yes then [] else [("disabled", "")]),
        .tag "input" (if yes then [("checked", "")] else []), .tag "input" (("name", a) :: if yes then [("checked", "")] else [])]
    -- What is no tag
    <|> reads html!"1 <3 {a} < {b} <= 4<p title=\"> <style>\">{a}</p>"
      #[.text s!"1 <3 {a} < {b} <= 4", .tag "p" [("title", "> <style>")], .text a, .closing "p"]
    -- Braces that are none
    <|> reads html!"<style>p { color: teal }</style><script>if (1 < 2) { f({ x: '</p>' }) }</script>\{x}"
      #[.tag "style" [], .text "p { color: teal }", .closing "style", .tag "script" [], .text "if (1 < 2) { f({ x: '</p>' }) }", .closing "script", .text "{x}"]

/-- A text in each part of an address. -/
def addresses : Gen (Option String) := do
  let (a, b, n) := (← anyText, ← anyText, ← below 1000)
  let links (page : Html) : List String := (read page).toList.filterMap fun
    | .tag _ list => list.lookup "href" <|> list.lookup "src" <|> list.lookup "action"
    | _ => none
  let link := "".intercalate (links html!"<a href='/users/{a}/{b}/x?q={a}&page={n}&to={b}#{a}'>")
  let encoded := links html!"<form action='/f/{a}'><a href='https://example.org/{a}?q={b}'><a href='mailto:{a}'><a href='?q={a}'><a href='files/{a}'>"
  -- A value that is not alone in its part of the path
  let beside := links html!"<a href='/x/{a}{b}'><a href='/{a}x/y-{b}?q={a}{b}'><a href='x/{a}{b}{a}/{n}{b}#{a}{b}'><a href='https://example.org/{a}{b}/x-{a}'><a href='/{b}#y'>"
  let besideInUrl := [url!"/x/{a}{b}", url!"/{a}x/y-{b}?q={a}{b}", url!"x/{a}{b}{a}/{n}{b}#{a}{b}", url!"https://example.org/{a}{b}/x-{a}", url!"/{b}#y"]
  -- An apostrophe or another character that has to be written with a `&`, and a dot, with which a value could become a part that browsers take out
  let written := links html!"<a href='/it&#39;s/{a}'><a href='/&#x27;/{a}/&#34;'><a href='/&apos;/{a}?x=1&amp;y={b}'><a href='/files/{a}.{b}'><a href='/files/.{a}'>"
  let writtenInUrl := [url!"/it's/{a}", url!"/'/{a}/\"", url!"/'/{a}?x=1&y={b}", url!"/files/{a}.{b}", url!"/files/.{a}"]
  let orLost (name : String) := if name == "." then ["a part is missing"] else ["files", name]
  -- Spaces and line breaks around an address, which a browser drops
  let spaced := links html!"<a href='
    /users/{a}
  '><img src=' {a} '><a href='\t/users/{a} '>"
  -- There is no way to write these two for another site. So the address leads nowhere there, and not to another page.
  let elsewhere (text : String) := if text == "." || text == ".." then text.replace "." "%2E" else text
  let refresh := (read html!"<meta http-equiv='Refresh' content='5; url=/users/{a}?q={b}'>").toList.map (valueOf "content")
  let whole := "".intercalate (links html!"<img src='{a}'>")
  let inUrl := url!"/users/{a}/{b}/x?q={a}&page={n}&to={b}#{a}"
  return compare "the path" (pathOf link) ["users", a, b, "x"]
    <|> compare "the query" (fieldsOf link) [("q", a), ("page", toString n), ("to", b)]
    <|> compare "the part behind `#`" (unescaped ((link.splitOn "#").getD 1 "")) a
    <|> compare "the address of `url!`" inUrl link
    <|> compare "the path, read by the library" ((Path.ofText? ((inUrl.splitOn "?").headD "")).map (·.map Path.value)) (some ["users", a, b, "x"])
    <|> compare "the address of a form" (pathOf (encoded.getD 0 "")) ["f", a]
    <|> compare "an address of another site" (((encoded.getD 1 "").splitOn "?").map unescaped) [s!"https://example.org/{elsewhere a}", s!"q={b}"]
    <|> compare "the address of a person" (unescaped (encoded.getD 2 "")) s!"mailto:{a}"
    <|> compare "an address that is only a query" (fieldsOf (encoded.getD 3 "")) [("q", a)]
    <|> compare "an address below this one" (pathOf (encoded.getD 4 "")) ["files", a]
    <|> compare "two values side by side" (pathOf (beside.getD 0 "")) ["x", a ++ b]
    <|> compare "a value beside text" (pathOf (beside.getD 1 "")) [a ++ "x", "y-" ++ b]
    <|> compare "two values side by side in the query" (fieldsOf (beside.getD 1 "")) [("q", a ++ b)]
    <|> compare "three values side by side" (pathOf (((beside.getD 2 "").splitOn "#").headD "")) ["x", a ++ b ++ a, toString n ++ b]
    <|> compare "two values side by side for another site" (unescaped (beside.getD 3 "")) s!"https://example.org/{elsewhere (a ++ b)}/x-{a}"
    <|> compare "a value before `#`" (pathOf (((beside.getD 4 "").splitOn "#").headD "")) [b]
    <|> compare "the same with `url!`" besideInUrl beside
    <|> compare "a value behind `&#39;`" (pathOf (written.getD 0 "")) ["it's", a]
    <|> compare "a value between `&#x27;` and `&#34;`" (pathOf (written.getD 1 "")) ["'", a, "\""]
    <|> compare "a value behind `&apos;`" (pathOf (written.getD 2 "")) ["'", a]
    <|> compare "a value behind `&amp;`" (fieldsOf (written.getD 2 "")) [("x", "1"), ("y", b)]
    <|> compare "two values with a dot between them" (pathOf (written.getD 3 "")) (orLost (a ++ "." ++ b))
    <|> compare "a value behind a dot" (pathOf (written.getD 4 "")) (orLost ("." ++ a))
    <|> compare "the same addresses with `url!`" writtenInUrl (written.map (·.replace "\"" "%22"))
    <|> compare "an address with line breaks around it" (pathOf ((spaced.getD 0 "").replace "\n" "").trimAscii.toString) ["users", a]
    <|> compare "an address with spaces around it" (pathOf ((spaced.getD 2 "").replace "\t" "").trimAscii.toString) ["users", a]
    <|> compare "where a browser goes by itself" (refresh.map fun text => (pathOf (text.drop 7).toString, fieldsOf text)) [(["users", a], [("q", b)])]
    <|> compare "whether all of it is encoded" ((link :: encoded ++ beside).filter (!isEncoded ·)) []
    <|> (if isSafe whole a then none else some s!"`src` is {whole.quote} for {a.quote}")
    <|> compare "a whole address with a space before it" (spaced.getD 1 "") s!" {whole} "

open Lean Elab Term in
/-- A page with so many values. -/
elab "long_page% " count:num : term => do
  let source := String.join (List.replicate count.getNat "<p>{text}</p>")
  let .ok code := Parser.runParserCategory (← getEnv) `term s!"fun text : String => (html!\"{source}\" : IC.Http.Html)"
    | throwError "this cannot be read"
  elabTerm code none

-- Lean would not nest the terms for so many values in each other.
#guard (read ((long_page% 1000) "&")).size == 3000

-- A value can be a part of a site's name or its port, and what follows the site.
#guard (html!"<a href='https://{"shop"}.example.org:{8080}/{"a/b"}'></a>" : Html).text == "<a href='https://shop.example.org:8080/a%2Fb'></a>"
#guard (html!"<a href='//example.org/{"a/b"}'></a><a href='https://example.org#{"a/b"}'></a>" : Html).text ==
  "<a href='//example.org/a%2Fb'></a><a href='https://example.org#a%2Fb'></a>"
#guard (html!"<script src='https://example.org/{"a/b"}.js'></script><link rel='stylesheet' href='/{"//evil.com"}'>" : Html).text ==
  "<script src='https://example.org/a%2Fb.js'></script><link rel='stylesheet' href='/%252F%252Fevil.com'>"
-- A whole address stays as it is, if it leads to a page.
#guard (html!"<a href='{"HTTPS://example.org/?a='b'"}'></a><a href='{"/a:b"}'></a><img src='{"data:image/png;base64,AA=="}'>" : Html).text ==
  "<a href='HTTPS://example.org/?a=&#39;b&#39;'></a><a href='/a:b'></a><img src='data:image/png;base64,AA=='>"
#guard (html!"<a href='{" JavaScript:alert(1)"}'></a><a href='{"data:text/html,x"}'></a>" : Html).text == "<a href='about:invalid'></a><a href='about:invalid'></a>"
#guard (html!"<meta http-equiv=refresh content='0; URL = \"{"javascript:f()"}\"'><meta http-equiv='refresh' content='0;{"/a?b"}'>" : Html).text ==
  "<meta http-equiv=refresh content='0; URL = \"about:invalid\"'><meta http-equiv='refresh' content='0;/a?b'>"
#guard (html!"<link rel='canonical' href='{"https://example.org"}/users/{"a/b"}'><link rel=icon href='{"/x.png"}'>" : Html).text ==
  "<link rel='canonical' href='https://example.org/users/a%252Fb'><link rel=icon href='/x.png'>"
-- In others a text is a text.
#guard (html!"<meta name='description' content='{"a;b"}; url={"/c d"}'>" : Html).text == "<meta name='description' content='a;b; url=/c d'>"
#guard (html!"<object data='/x/{"a/b"}'></object><x-y data='/x/{"a/b"}'></x-y><input type='file' webkitdirectory='{false}'>" : Html).text ==
  "<object data='/x/a%252Fb'></object><x-y data='/x/a/b'></x-y><input type='file' >"
-- An apostrophe has to be written like this here, and its `#` begins nothing. Any other character can be written in this way too.
#guard (html!"<a href='/what&#39;s-new/{"a/b"}'></a><a href='/what&#39;s-new/{".."}'></a>" : Html).text ==
  "<a href='/what&#39;s-new/a%252Fb'></a><a href='/what&#39;s-new/%252E%252E'></a>"
#guard (html!"<a href='/search&#x3F;q={"a/b"}'></a><a href='/users&#47;{""}'></a><a href='/users&#x2f;{""}'></a>" : Html).text ==
  "<a href='/search&#x3F;q=a%2Fb'></a><a href='/users&#47;%25'></a><a href='/users&#x2f;%25'></a>"
-- Two values side by side are one, also right behind the first `/`.
#guard (html!"<a href='/{""}{"a"}'></a><a href='/{"."}{"."}/x'></a>" : Html).text == "<a href='/a'></a><a href='/%252E%252E/x'></a>" && url!"/{""}{""}" == "/%25"
-- With a dot beside it, this would become a part that browsers take out.
#guard url!"/files/{"."}.{""}" == "/files/%252E." && url!"/files/.{"."}" == "/files/.%252E" && url!"/files/{"a.b"}.{"c"}" == "/files/a.b.c"
-- Browsers drop spaces at both ends, and line breaks everywhere.
#guard (html!"<a href=' {"/about"} '></a><a href='/users/{""}
  '></a><a href='/users/
{""}'></a>" : Html).text == "<a href=' /about '></a><a href='/users/%25\n  '></a><a href='/users/\n%25'></a>"
-- Behind `;base64,` there is nothing that a browser reads as more than text.
#guard (html!"<img src='data:image/png;base64,{"AA=="}'>" : Html).text == "<img src='data:image/png;base64,AA%3D%3D'>"

/-! ## Times -/

#guard (Html.time 0).text == "<time datetime='1970-01-01T00:00:00Z'>1970-01-01 00:00 UTC</time>"
#guard (Html.time 1_709_251_199_999_999_999).text == "<time datetime='2024-02-29T23:59:59Z'>2024-02-29 23:59 UTC</time>"
#guard (Html.time 1_798_725_909_000_000_000).text == "<time datetime='2026-12-31T14:05:09Z'>2026-12-31 14:05 UTC</time>"
#guard (Html.time 4_107_542_400_000_000_000).text == "<time datetime='2100-03-01T00:00:00Z'>2100-03-01 00:00 UTC</time>"

end Tests.Html

/-
Places in HTML where a value cannot be, mistakes in the HTML itself, and what Lean says to them.
-/
import IC
open IC.Http

namespace Tests.HtmlRejected

variable (name site : String) (n : Nat) (yes : Bool)

/-! ## Where a text could do more than be shown -/

/-- error: The browser runs what is in `onclick`, so a text could do there whatever the page can. Put it into another attribute, such as `data-x='{…}'`, from where a script can read it -/
#guard_msgs in
example : Html := html!"<b onclick='greet({name})'>Hello</b>"
/-- error: The browser runs what is in `srcdoc`, so a text could do there whatever the page can. Put it into another attribute, such as `data-x='{…}'`, from where a script can read it -/
#guard_msgs in
example : Html := html!"<iframe srcdoc='{name}'></iframe>"
/-- error: A browser can read this address as code, so a text could do there whatever the page can. Put it into another attribute, such as `data-x='{…}'`, from where a script can read it -/
#guard_msgs in
example : Html := html!"<a href='javascript:greet(\"{name}\")'>Hello</a>"
-- A browser drops the line break, and capital letters do not matter.
/-- error: A browser can read this address as code, so a text could do there whatever the page can. Put it into another attribute, such as `data-x='{…}'`, from where a script can read it -/
#guard_msgs in
example : Html := html!"<a href='Java
script:greet(\"{name}\")'>Hello</a>"
/-- error: A browser can read this address as code, so a text could do there whatever the page can. Put it into another attribute, such as `data-x='{…}'`, from where a script can read it -/
#guard_msgs in
example : Html := html!"<script src='data:text/javascript,greet(%22{name}%22)'></script>"
/-- error: A browser can read this address as code, so a text could do there whatever the page can. Put it into another attribute, such as `data-x='{…}'`, from where a script can read it -/
#guard_msgs in
example : Html := html!"<iframe src='data:text/html,<p>{name}</p>'></iframe>"
/-- error: A browser can read this address as code, so a text could do there whatever the page can. Put it into another attribute, such as `data-x='{…}'`, from where a script can read it -/
#guard_msgs in
example : Html := html!"<a href='{name}:{n}'>Hello</a>"
/-- error: An animation can change the address of a link, so a text could run there as a script -/
#guard_msgs in
example : Html := html!"<svg><a><set attributeName='href' to='{name}'/><text>x</text></a></svg>"
/-- error: A text in `style` could change how the whole page looks, and load a picture from another site. Choose a class instead, `class='{if n > 50 then "many" else "few"}'`, or an element such as `<progress value='{n}' max='100'>` -/
#guard_msgs in
example : Html := html!"<div style='width: {n}%'></div>"
/-- error: In `srcset`, a space or a comma in a text would begin another address. Write one address into `src` or `href` instead -/
#guard_msgs in
example : Html := html!"<img src='/{name}.png' srcset='/{name}.png 2x'>"
/-- error: Here a value would be a part of the site's name, so a `/` in it is written as `%2F`. Write the one behind the site as text: `https://example.org/{name}`. Two texts that are addresses already can be put together before: `{site ++ path}` -/
#guard_msgs in
example : Html := html!"<a href='https://example.org{name}'>Hello</a>"
/-- error: Here a value would be a part of the site's name, so a `/` in it is written as `%2F`. Write the one behind the site as text: `https://example.org/{name}`. Two texts that are addresses already can be put together before: `{site ++ path}` -/
#guard_msgs in
example : Html := html!"<a href='//example.org{name}'>Hello</a>"
/-- error: Here a value would be a part of the site's name, so a `/` in it is written as `%2F`. Write the one behind the site as text: `https://example.org/{name}`. Two texts that are addresses already can be put together before: `{site ++ path}` -/
#guard_msgs in
example : Html := html!"<a href='{site}{name}'>Hello</a>"
/-- error: A browser decodes this address before it reads what is in it, so there a text could be more than a text. A value can stand only behind `;base64,` -/
#guard_msgs in
example : Html := html!"<img src='data:image/svg+xml,<svg xmlns=%22http://www.w3.org/2000/svg%22><text>{name}</text></svg>'>"
/-- error: Who chooses this address chooses what runs in the page, or how it looks. So its beginning has to be text, as in `src='/files/{x}'` -/
#guard_msgs in
example : Html := html!"<script src='{site}'></script>"
/-- error: Who chooses this address chooses what runs in the page, or how it looks. So its beginning has to be text, as in `src='/files/{x}'` -/
#guard_msgs in
example : Html := html!"<script src='
  {site}'></script>"
/-- error: Who chooses this address chooses what runs in the page, or how it looks. So its beginning has to be text, as in `href='/files/{x}'`, or there has to be a `rel` before it that loads nothing, such as `rel='canonical'` -/
#guard_msgs in
example : Html := html!"<link rel='stylesheet' href='//{site}/x.css'>"
/-- error: Who chooses this address chooses what runs in the page, or how it looks. So its beginning has to be text, as in `href='/files/{x}'`, or there has to be a `rel` before it that loads nothing, such as `rel='canonical'` -/
#guard_msgs in
example : Html := html!"<link rel='alternate stylesheet' href='{site}'>"
/-- error: A browser goes to the address in this text, so a value could choose one. Write the seconds as text: `content='5; url=/users/{name}'` -/
#guard_msgs in
example : Html := html!"<meta http-equiv='refresh' content='{n}; url=/'>"
/-- error: Write `http-equiv='refresh'` before `content`, so that a value in the address there can be encoded -/
#guard_msgs in
example : Html := html!"<meta content='5; url=/users/{name}' http-equiv='refresh'>"
/-- error: Write `http-equiv='refresh'` before `content`, so that a value in the address there can be encoded -/
#guard_msgs in
example : Html := html!"<meta content='5; url=/users/{name}' http-equiv=Refresh>"
/-- error: Here a value could say that a browser goes to another page, so it has to be text, as in `http-equiv='refresh'` -/
#guard_msgs in
example : Html := html!"<meta http-equiv='{name}' content='5; url=/'>"

/-! ## Where it is no text -/

/-- error: This value needs quotes: `title='{…}'` -/
#guard_msgs in
example : Html := html!"<a title={name}>x</a>"
/-- error: This value needs quotes: `title='{…}'` -/
#guard_msgs in
example : Html := html!"<a title=x{name}>x</a>"
/-- error: A value cannot be a part of a tag. It can stand between tags, and in the quotes of an attribute: `<a title='{x}'>{y}</a>`. For an attribute that is there or not, there is `<option selected='{b}'>` -/
#guard_msgs in
example : Html := html!"<h{n}>x</h1>"
/-- error: A value cannot be a part of a tag. It can stand between tags, and in the quotes of an attribute: `<a title='{x}'>{y}</a>`. For an attribute that is there or not, there is `<option selected='{b}'>` -/
#guard_msgs in
example : Html := html!"<a {name}='x'>x</a>"
/-- error: A value cannot be a part of a tag. It can stand between tags, and in the quotes of an attribute: `<a title='{x}'>{y}</a>`. For an attribute that is there or not, there is `<option selected='{b}'>` -/
#guard_msgs in
example : Html := html!"<option {if yes then "selected" else ""}>x</option>"
/-- error: `selected` is there or not, so its value is one `Bool` and nothing else: `selected='{b}'` -/
#guard_msgs in
example : Html := html!"<option selected='x{yes}'>x</option>"
/-- error: `selected` is there or not, so its value is one `Bool` and nothing else: `selected='{b}'` -/
#guard_msgs in
example : Html := html!"<option selected='{yes}x'>x</option>"
/-- error: Application type mismatch: The argument
  name
has type
  String
but is expected to have type
  Bool
in the application
  Html.appendFlag ("".append "<option ") "selected" name -/
#guard_msgs in
example : Html := html!"<option selected='{name}'>x</option>"
/-- error: A browser drops the attributes of a closing tag -/
#guard_msgs in
example : Html := html!"</p title='{name}'>"
/-- error: In a comment nobody sees this -/
#guard_msgs in
example : Html := html!"<!-- {name} --><p>Hello</p>"
/-- error: In a comment nobody sees this -/
#guard_msgs in
example : Html := html!"<!DOCTYPE html
  {name}>"
/-- error: A value cannot be in the element `iframe`, in which a browser decodes nothing -/
#guard_msgs in
example : Html := html!"<iframe>{name}</iframe>"
/-- error: A value cannot be a part of a tag. It can stand between tags, and in the quotes of an attribute: `<a title='{x}'>{y}</a>`. For an attribute that is there or not, there is `<option selected='{b}'>` -/
#guard_msgs in
example : Html := html!"<title>x<{name}</title>"

/-! ## What is wrong without a value -/

/-- error: In a `<title>` a browser knows no tags. A `<` that it shows is written `&lt;` -/
#guard_msgs in
example : Html := html!"<title><b>x</b></title>"
/-- error: Here `<!--` can keep a browser from seeing the `</script>`. In a script write `'<!' + '--'`; a style sheet needs none -/
#guard_msgs in
example : Html := html!"<script><!-- f({ x: 1 }) --></script>"
/-- error: The text ends in a comment, which needs `-->` -/
#guard_msgs in
example : Html := html!"<p>x</p><!-- the end"
/-- error: The text ends in the tag `</p`, or in a value in it. Perhaps a quote or a `>` is missing. If it is there, a `"` has ended the text: write `'` or `\"` -/
#guard_msgs in
example : Html := html!"<p>x</p"
/-- error: The text ends in the tag `<p`, or in a value in it. Perhaps a quote or a `>` is missing. If it is there, a `"` has ended the text: write `'` or `\"` -/
#guard_msgs in
example : Html := html!"<p title='x>y</p>"
/-- error: The text ends in a tag, which needs `>` -/
#guard_msgs in
example : Html := html!"<!DOCTYPE html"
/-- error: The text ends in a `<script>`, which needs `</script>`. If it is there, a `"` has ended the text: write `'` or `\"` -/
#guard_msgs in
example : Html := html!"<script>f()"

/-! ## Other types -/

/-- error: Type mismatch
  toString "<b>" ++ toString name ++ toString "</b>"
has type
  String
but is expected to have type
  Html -/
#guard_msgs in
example : Html := s!"<b>{name}</b>"
/-- error: failed to synthesize instance of type class
  ToHtml (Nat → Nat)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
example : Html := html!"<b>{fun (x : Nat) => x}</b>"

/-! ## Addresses -/

/-- error: An address begins with text, such as `url!"/users/{name}"` -/
#guard_msgs in
example : String := url!"{name}"
/-- error: Here a value would be a part of the site's name, so a `/` in it is written as `%2F`. Write the one behind the site as text: `https://example.org/{name}`. Two texts that are addresses already can be put together before: `{site ++ path}` -/
#guard_msgs in
example : String := url!"https://example.org{name}"
/-- error: A browser can read this address as code, so a text could do there whatever the page can -/
#guard_msgs in
example : String := url!"javascript:f({name})"

end Tests.HtmlRejected

import Std.Data.HashMap.Basic
import Std.Data.HashSet.Basic
import IC.Candid.Reference

/-!
The text of a `.did` file, from the types of a canister's methods.

    // The balance of an account.
    type Account = record {
      owner : principal;
      subaccount : opt blob;
    };
    service : {
      balance_of : (account : Account) -> (nat) query;
    }

A Lean type with a name gets a definition with the last part of that name. The documentation
comments of types, fields and methods become comments.
-/

namespace IC.Candid

/-- A method of a canister's interface. -/
structure Method where
  name : String
  kind : MethodKind
  /-- A parameter without a name has none in the text. -/
  parameters : List (Option String × Ty)
  results : List Ty
  doc? : Option String := none
  deriving Inhabited

/-- What a canister says of itself in a `.did` file. -/
structure Interface where
  /-- The parameters of the installation, if it has any. -/
  init : List (Option String × Ty) := []
  methods : List Method
  deriving Inhabited

namespace Did

/-! ## Names -/

/-- The words of the language, which are not names. -/
def keywords : List String := ["import", "type", "service", "func", "query", "oneway", "composite_query", "opt", "vec", "record",
  "variant", "blob", "principal", "null", "bool", "nat", "int", "nat8", "nat16", "nat32", "nat64", "int8", "int16", "int32",
  "int64", "float32", "float64", "text", "reserved", "empty", "true", "false"]

private def isNameChar (c : Char) : Bool := c == '_' || (c.isAlphanum && c.val < 128)

def isName (text : String) : Bool :=
  !text.isEmpty && !text.front.isDigit && text.all isNameChar && !keywords.contains text

/-- A string literal. -/
def quoted (text : String) : String :=
  text.foldl (init := "\"") (fun s c => match c with
    | '"' => s ++ "\\\"" | '\\' => s ++ "\\\\" | '\n' => s ++ "\\n" | '\r' => s ++ "\\r" | '\t' => s ++ "\\t"
    | c => if c.val < 32 || c.val == 127 then s ++ s!"\\u\{{String.ofList (Nat.toDigits 16 c.val.toNat)}}" else s.push c) |>.push '"'

def name (text : String) : String := if isName text then text else quoted text

def label : Label → String
  | .name text => name text
  | .id n => toString n

/-- The names that definitions have got, by the keys of their types. -/
structure Names where
  ofKey : Std.HashMap String String := {}
  used : Std.HashSet String := {}
  /-- The types to define, in the order in which they first occur. -/
  types : Array Ty := #[]

/-- A name of letters, digits and underscores that says something of the type. -/
private partial def describe (names : Names) (t : Ty) : String := match t.bare with
  | .prim p => primitiveName p
  | .opt t => s!"opt_{describe names t}"
  | .vec t => s!"vec_{describe names t}"
  | .record _ => "record" | .variant _ => "variant" | .func .. => "func" | .service _ => "service"
  | _ => (names.ofKey[t.key]?).getD "type"

private def plain (text : String) : String :=
  let text := text.map fun c => if isNameChar c then c else '_'
  if text.isEmpty || text.front.isDigit then "_" ++ text else text

/-- A name for a type that is not in use: the last part of its Lean name and what its arguments
are, or if that is taken more parts, or a number. -/
private def choose (names : Names) (lean : String) (arguments : List Ty) : String := Id.run do
  let parts := (lean.splitOn ".").filter (!·.isEmpty)
  let suffix := String.join (arguments.map fun t => "_" ++ describe names t)
  let free (candidate : String) : Bool := isName candidate && !names.used.contains candidate
  let from_ (n : Nat) : String := plain ("_".intercalate (parts.drop (parts.length - n))) ++ plain suffix
  for n in [1:parts.length + 1] do
    let candidate := if suffix.isEmpty then plain ("_".intercalate (parts.drop (parts.length - n))) else from_ n
    if free candidate then return candidate
  let base := plain ("_".intercalate parts)
  let mut i := 2
  while !free s!"{base}_{i}" do i := i + 1
  return s!"{base}_{i}"

/-- Finds the types to define in a type. -/
partial def collect (t : Ty) : StateM Names Unit := do
  let t := t.bare
  match t with
  | .prim _ | .where .. | .withDefault .. | .parent .. => return
  | .opt t | .vec t => collect t
  | .record fs | .variant fs => fs.forM fun (_, t) => collect t
  | .func args rets _ => args.forM collect; rets.forM collect
  | .service ms => ms.forM fun (_, t) => collect t
  | .named lean arguments _ body _ =>
    if (← get).ofKey.contains t.key then return
    arguments.forM collect
    modify fun names =>
      let name := choose names lean arguments
      { ofKey := names.ofKey.insert t.key name, used := names.used.insert name, types := names.types.push t }
    collect (body ())

/-! ## Text -/

open Std (Format)
open Std.Format

private def block (word : String) (items : List Format) (always : Bool) : Format :=
  let word := if word.isEmpty then "" else word ++ " "
  if items.isEmpty then f!"{word}\{}"
  else if always then f!"{word}\{" ++ nest 2 (join (items.map fun i => "\n" ++ i ++ ";")) ++ "\n}"
  else Format.group (f!"{word}\{" ++ nest 2 (line ++ joinSep items (";" ++ line)) ++ line ++ "}")

private def tuple (items : List Format) : Format :=
  Format.group ("(" ++ nest 2 (Format.join (match items with
    | [] => []
    | i :: is => [i] ++ is.map fun i => "," ++ line ++ i)) ++ ")")

private def comment (doc? : Option String) : Format := match doc? with
  | none => ""
  | some doc => join ((doc.trimAscii.toString.splitOn "\n").map fun l =>
      let l := l.trimAsciiEnd.toString
      (if l.isEmpty then "//" else f!"// {l}") ++ "\n")

/-- Prints types under the names that definitions have. `doc` finds what is said about a Lean
name, such as `Account.owner`. -/
structure Printer where
  names : Names
  doc : String → Option String

namespace Printer
variable (printer : Printer)

mutual

partial def type (t : Ty) : Format := match t with
  | .prim p => primitiveName p
  | .opt t => "opt " ++ type t
  | .vec t => match t.bare with
    | .prim .nat8 => "blob"
    | t => "vec " ++ type t
  | .record fs => block "record" (record fs none) false
  | .variant fs => block "variant" (variant fs none) false
  | .func args rets ann => "func " ++ signature (args.map (none, ·)) rets ann
  | .service ms => block "service" (ms.map fun (n, t) => f!"{name n} : " ++ method t) false
  | .named _ _ _ body _ => match printer.names.ofKey[t.key]? with
    | some name => name
    | none => type (body ())
  | .where _ _ t | .withDefault _ t | .parent _ t => type t

partial def argument : Option String × Ty → Format
  | (some n, t) => f!"{name n} : " ++ type t
  | (none, t) => type t

partial def signature (args : List (Option String × Ty)) (rets : List Ty) (ann : List _root_.Candid.Annotation) : Format :=
  tuple (args.map argument) ++ " -> " ++ tuple (rets.map type) ++ join (ann.map fun
    | .query => " query" | .oneway => " oneway" | .compositeQuery => " composite_query")

/-- The type of a method in a service, where the word `func` is left out. -/
partial def method (t : Ty) : Format := match t.bare with
  | .func args rets ann => signature (args.map (none, ·)) rets ann
  | t => type t

/-- The fields of a record. Labels that count up from 0 are left out. -/
partial def record (fs : List (Label × Ty)) (parent : Option String) : List Format :=
  let isTuple := (fs.zip (List.range fs.length)).all fun ((l, _), i) => l == .id i.toUInt32
  fs.map fun (l, t) =>
    comment (parent.bind fun p => printer.doc s!"{p}.{l}") ++ (if isTuple then type t else f!"{label l} : " ++ type t)

partial def variant (fs : List (Label × Ty)) (parent : Option String) : List Format :=
  fs.map fun (l, t) =>
    comment (parent.bind fun p => printer.doc s!"{p}.{l}") ++ match t.bare with
      | .prim .null => label l
      | t => f!"{label l} : " ++ type t

end

/-- The definition of a type with a name. -/
def definition (t : Ty) : Format := match t with
  | .named lean _ _ body _ =>
    let content := match (body ()).bare with
      | .record fs => block "record" (printer.record fs lean) true
      | .variant fs => block "variant" (printer.variant fs lean) true
      | t => printer.type t
    comment (printer.doc lean) ++ f!"type {(printer.names.ofKey[t.key]?).getD "?"} = " ++ content ++ ";\n"
  | _ => ""

end Printer

/-- The text of the `.did` file. `doc` finds the documentation of a Lean name. -/
def _root_.IC.Candid.Interface.toDid (interface : Interface) (doc : String → Option String := fun _ => none) : String :=
  let all := interface.init.map (·.2) ++ interface.methods.flatMap fun m => m.parameters.map (·.2) ++ m.results
  let (_, names) := (all.forM collect).run {}
  let printer : Printer := { names, doc }
  let definitions := names.types.toList.map printer.definition
  let methods := interface.methods.map fun m =>
    comment m.doc? ++ f!"{name m.name} : "
      ++ printer.signature m.parameters m.results m.kind.annotations
  let init := if interface.init.isEmpty then Format.nil
    else tuple (interface.init.map printer.argument) ++ " -> "
  (join definitions ++ "service : " ++ init ++ block "" methods true ++ "\n").pretty 100

/-- The text of a type, in which types with a name stand under that. -/
def _root_.IC.Candid.Ty.toDid (type : Ty) : String :=
  let (_, names) := (collect type).run {}
  (({ names, doc := fun _ => none } : Printer).type type).pretty 100

end Did

end IC.Candid

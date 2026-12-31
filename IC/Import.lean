import Std.Data.HashSet
import Candid.Did.Check
import IC.Candid.Label
import IC.Import.Keywords

/-!
Lean code for the interface in a `.did` file: its types, and functions that call its methods.

`import_candid` (`IC.Meta.Import`) makes it a part of a Lean file, and `lake exe ic import` writes
it to one. For

    type Account = record { owner : principal; subaccount : opt blob };
    service : { icrc1_balance_of : (Account) -> (nat) query };

and the name `Ledger` it is

    structure Ledger where
      canister : Principal

    structure Ledger.Account where
      owner : Principal
      subaccount : Option ByteArray := none
      deriving CandidType, Repr, BEq, Inhabited

    def Ledger.icrc1_balance_of (self : Ledger) : Account → Call Nat :=
      remote self.canister "icrc1_balance_of" (isQuery := true)

Fields, alternatives and methods keep their names, which are a part of the interface. The names of
types are not, and become Lean's kind of names: `canister_settings` is `CanisterSettings`. A record
or variant without a name is called after where it occurs: `Transfer.Account` is what the field
`account` of a `Transfer` has. If a field has that name itself, it is `Transfer.AccountValue`.

Lean has recursive structures and inductive types, but no recursive abbreviations. So a type such as
`type list = opt record { nat; list }` is written out where it is used within its own definition.
Two kinds of types have no counterpart, and are left out, with what depends on them: those that
consist of nothing but `opt`, `vec` and references to themselves, and those that contain a `service`
whose methods refer to them.

The results `(null)` and `()` both become `Unit`, for methods and for function types. The first would be
`Args Unit` to be exact, but it is easier to use without that, and it makes no difference for a canister:
each of the two types is a subtype of the other.
-/

namespace IC.Import

open _root_.Candid (FieldId Primitive Annotation hashFieldName)
open _root_.Candid.Text (TypeExpression lexNumber)

/-! ## What the parser does not tell

The parser of the reference implementation gives labels as numbers, and drops comments. -/

structure Source where
  /-- The names in the file by their hashes. -/
  names : Std.HashMap FieldId String := {}
  /-- The comments before definitions, under `type`, and before their fields, alternatives and methods,
  under `type.7` where 7 is the label or the hash of its name. Those in a `service : { … }` are under `.7`. -/
  docs : Std.HashMap String String := {}

namespace Source

/-- Where the scan is. -/
private structure Position where
  /-- The lines of a comment that nothing has followed yet. -/
  comment : Array String := #[]
  /-- What this line has had so far. -/
  lineHasToken : Bool := false
  lineHasComment : Bool := false
  /-- The definition it is in, the number of open brackets, and whether a new item may begin. -/
  definition? : Option String := none
  depth : Nat := 0
  atItem : Bool := false
  /-- After `type`. -/
  afterType : Bool := false

private def isWordStart (c : Char) : Bool := c.isAlpha || c == '_'
private def isWordRest (c : Char) : Bool := c.isAlphanum || c == '_'

/-- Reads the rest of a text literal. `\u{…}` and `\ff` do not occur in what this is for. -/
private partial def textLiteral (acc : String) : List Char → String × List Char
  | [] => (acc, [])
  | '"' :: rest => (acc, rest)
  | '\\' :: c :: rest => textLiteral (acc.push (match c with | 'n' => '\n' | 't' => '\t' | 'r' => '\r' | c => c)) rest
  | c :: rest => textLiteral (acc.push c) rest

private partial def skipBlock (depth : Nat) : List Char → List Char
  | '/' :: '*' :: rest => skipBlock (depth + 1) rest
  | '*' :: '/' :: rest => if depth ≤ 1 then rest else skipBlock (depth - 1) rest
  | _ :: rest => skipBlock depth rest
  | [] => []

partial def scan (source : Source) (text : String) : Source :=
  go source {} text.toList
where
  go (s : Source) (p : Position) : List Char → Source
    | [] => s
    | '\n' :: rest =>
      -- An empty line separates a comment from what follows.
      go s { p with comment := if p.lineHasToken || p.lineHasComment then p.comment else #[], lineHasToken := false, lineHasComment := false } rest
    | '/' :: '/' :: rest =>
      let line := rest.takeWhile (· != '\n')
      let line := String.ofList (line.dropWhile (· == '/'))
      let p := if p.lineHasToken then p else { p with comment := p.comment.push line.trimAsciiEnd.toString, lineHasComment := true }
      go s p (rest.dropWhile (· != '\n'))
    | '/' :: '*' :: rest => go s { p with comment := #[] } (skipBlock 1 rest)
    | '"' :: rest =>
      let (name, rest) := textLiteral "" rest
      word s p name true rest
    | c :: rest =>
      if c.isWhitespace then go s p rest
      else if isWordStart c then
        word s p (String.ofList (c :: rest.takeWhile isWordRest)) false (rest.dropWhile isWordRest)
      else if let .ok (.int label _, rest) := lexNumber false false (c :: rest) then
        go (item s p (toString label)) (next p) rest
      else
        let p := { p with lineHasToken := true, comment := #[], afterType := false }
        match c with
        | '{' | '(' => go s { p with depth := p.depth + 1, atItem := p.depth == 0 && c == '{' } rest
        | '}' | ')' => go s { p with depth := p.depth - 1, atItem := false } rest
        | ';' => go s { p with atItem := p.depth == 1, definition? := if p.depth == 0 then none else p.definition? } rest
        | _ => go s { p with atItem := false } rest
  /-- A name, or a keyword unless it is quoted. -/
  word (s : Source) (p : Position) (name : String) (quoted : Bool) (rest : List Char) : Source :=
    let s := { s with names := s.names.insert (hashFieldName name) name }
    -- A comment is before `type`, not before the name after it.
    if p.afterType then
      go (doc s p name) { next p with definition? := some name } rest
    else if p.depth == 0 && !quoted && name == "type" then go s { next p with afterType := true, comment := p.comment } rest
    else if p.depth == 0 && !quoted && name == "service" then go s { next p with definition? := p.definition?.getD "" } rest
    else go (item s p (toString (hashFieldName name))) (next p) rest
  /-- A field, an alternative or a method may begin here. -/
  item (s : Source) (p : Position) (label : String) : Source :=
    if p.atItem then doc s p s!"{p.definition?.getD ""}.{label}" else s
  /-- Something that the comment before it belongs to. -/
  doc (s : Source) (p : Position) (key : String) : Source :=
    if p.comment.isEmpty then s else { s with docs := s.docs.insertIfNew key ("\n".intercalate (unindent p.comment.toList)) }
  /-- After a name or a number. -/
  next (p : Position) : Position := { p with lineHasToken := true, comment := #[], atItem := false, afterType := false }
  /-- Without the spaces that all lines begin with. -/
  unindent (lines : List String) : List String :=
    let indent (line : String) := (line.toList.takeWhile (· == ' ')).length
    let common := (lines.filter (!·.isEmpty)).foldl (fun n line => min n (indent line)) 100
    lines.map fun line => (line.drop common).toString

end Source

/-! ## Types as code -/

/-- A Lean type. -/
inductive Code where
  /-- One that Lean or this library has. -/
  | builtin (name : String)
  /-- One that is declared for the interface. -/
  | declared (name : String)
  | apply (function : String) (arguments : List Code)
  /-- The last component is none itself, because Lean would take its components for more of this one. -/
  | tuple (parts : List Code)
  | function (parameters : List Code) (result : Code)
  /-- A reference to a canister with these methods, of this kind and signature. -/
  | service (methods : List (String × String × Code))
  deriving Inhabited

/-- What an alternative of a variant has for a value. -/
inductive Payload where
  | nothing
  /-- One value, or the fields of a tuple. -/
  | values (types : List Code)
  /-- The fields of a record. -/
  | fields (fields : List (String × Code))

inductive Body where
  | structure (fields : List (String × Code))
  | inductive (alternatives : List (String × Payload))
  | abbreviation (type : Code)

structure Declaration where
  /-- The name in Lean. -/
  name : String
  /-- The name in the file, unless the type has none there. -/
  origin? : Option String
  body : Body

partial def Code.references : Code → List String
  | builtin _ => []
  | declared name => [name]
  | apply _ arguments => arguments.flatMap references
  | tuple parts => parts.flatMap references
  | function parameters result => parameters.flatMap references ++ result.references
  | service methods => methods.flatMap (·.2.2.references)

/-- The types that a `service` in it refers to. -/
partial def Code.inServices : Code → List String
  | c@(service _) => c.references
  | apply _ arguments => arguments.flatMap inServices
  | tuple parts => parts.flatMap inServices
  | function parameters result => parameters.flatMap inServices ++ result.inServices
  | _ => []

/-- The types of the methods that a `service` in it has. -/
partial def Code.signatures : Code → List Code
  | service methods => methods.flatMap fun (_, _, type) => type :: type.signatures
  | apply _ arguments => arguments.flatMap signatures
  | tuple parts => parts.flatMap signatures
  | function parameters result => parameters.flatMap signatures ++ result.signatures
  | _ => []

/-- How many types it consists of. `sizes` has this for declared types that count as more than one. For each of them Lean needs
at most two instances to find that of `CandidType` for the whole, or that of a signature, and at most three for `BEq`. -/
partial def Code.size (sizes : Std.HashMap String Nat) : Code → Nat
  | declared name => sizes.getD name 1
  | apply _ arguments => (arguments.map (·.size sizes)).sum + 1
  | tuple parts => (parts.map (·.size sizes)).sum + 1
  | function parameters result => (parameters.map (·.size sizes)).sum + result.size sizes + 1
  | _ => 1

/-- Puts what `f` makes of them in the place of declared types. -/
partial def Code.map (f : String → Code) : Code → Code
  | declared name => f name
  | apply head arguments => apply head (arguments.map (·.map f))
  | tuple parts => tuple (parts.map (·.map f))
  | function parameters result => function (parameters.map (·.map f)) (result.map f)
  | service methods => service (methods.map fun (name, kind, type) => (name, kind, type.map f))
  | code => code

/-- Replaces declared types by what `f` has for them, and those in that too. -/
partial def Code.replace (f : String → Option Code) (code : Code) : Code := code.map fun name => match f name with
  | some code => code.replace f
  | none => .declared name

def Body.map (f : Code → Code) : Body → Body
  | .structure fields => .structure (fields.map fun (name, type) => (name, f type))
  | .inductive alternatives => .inductive <| alternatives.map fun (name, payload) => (name, match payload with
    | .nothing => .nothing
    | .values types => .values (types.map f)
    | .fields fields => .fields (fields.map fun (name, type) => (name, f type)))
  | .abbreviation type => .abbreviation (f type)

def Body.codes : Body → List Code
  | .structure fields => fields.map (·.2)
  | .inductive alternatives => alternatives.flatMap fun (_, payload) => match payload with
    | .nothing => []
    | .values types => types
    | .fields fields => fields.map (·.2)
  | .abbreviation type => [type]

/-- The labels that Lean makes functions or constructors of. -/
def Body.members : Body → List String
  | .structure fields => fields.map (·.1)
  | .inductive alternatives => alternatives.map (·.1)
  | .abbreviation _ => []

def Body.constructors : Body → List String
  | .structure _ => ["mk"]
  | .inductive alternatives => alternatives.map (·.1)
  | .abbreviation _ => []

def Declaration.references (d : Declaration) : List String := d.body.codes.flatMap (·.references)

/-- With the new names of the types. -/
def Declaration.renamed (names : Std.HashMap String String) (d : Declaration) : Declaration :=
  { d with name := names.getD d.name d.name, body := d.body.map (·.map fun name => .declared (names.getD name name)) }

def Declaration.abbreviation? (d : Declaration) : Option Code := match d.body with
  | .abbreviation type => some type
  | _ => none

/-! ## Names -/

private def capitalized (s : String) : String := match s.toList with
  | c :: rest => String.ofList (c.toUpper :: rest)
  | [] => ""

/-- The name of a type in Lean: `http_request_args` is `HttpRequestArgs`. -/
def typeName (name : String) : String :=
  let parts := name.splitToList (fun c => !(c.isAlphanum || c.val ≥ 128)) |>.filter (!·.isEmpty)
  let joined := parts.foldl (init := "") fun s part =>
    if !s.isEmpty && (part.toList.head?.any (·.isDigit)) then s ++ "_" ++ part else s ++ capitalized part
  if joined.toList.head?.all (·.isDigit) then "T" ++ joined else joined

/-- An identifier, in `«»` if Lean would not take it for one. -/
def identifier (name : String) (reserved : String → Bool := keywords.contains) : String :=
  let plain := match name.toList with
    | c :: rest => Lean.isIdFirst c && rest.all Lean.isIdRest
    | [] => false
  if plain && !reserved name then name else s!"«{name}»"

/-- Can Lean have it as a name at all? -/
def isNameable (name : String) : Bool := !name.isEmpty && name.all fun c => c != '»' && c != '«' && c.val ≥ 32

/-- Does Lean, or `deriving CandidType`, declare something with this name for a type, so that a
field or constructor cannot have it? Some come with a number, such as `rec_1`. -/
def isGenerated (name : String) : Bool :=
  let base := match (name.splitOn "_").reverse with
    | number :: rest => if !rest.isEmpty && number.isNat then "_".intercalate rest.reverse else name
    | [] => name
  name.startsWith "_sizeOf" || ["rec", "recOn", "casesOn", "noConfusion", "noConfusionType", "ctorIdx", "toCtorIdx", "ctorElim",
    "ctorElimType", "below", "brecOn", "candidType", "candidEncode", "candidDecode"].contains base

/-! ## From Candid types to code -/

structure State where
  taken : Std.HashSet String
  declarations : Array Declaration := #[]

structure Env where
  source : Source
  /-- The Lean names of the definitions. -/
  types : Std.HashMap String String
  /-- It is a part of a definition that refers to itself. That has to go through a type that is
  declared, and not only through `×` or `Except`. -/
  recursive : Bool := false

abbrev M := ReaderT Env (StateT State (Except String))

/-- The first of `name`, `name2`, `name3` and so on that is free. -/
def firstFree (name : String) (isFree : String → Bool) : String :=
  ((name :: (List.range 1000).map fun i => s!"{name}{i + 2}").find? isFree).getD name

/-- A name like `name` that nothing else has. -/
def fresh [Monad m] [MonadStateOf State m] (name : String) : m String := do
  let taken := (← getThe State).taken
  let name := firstFree name (!taken.contains ·)
  modifyThe State fun s => { s with taken := s.taken.insert name }
  return name

def primitive : Primitive → Code
  | .null => .builtin "Unit"
  | .bool => .builtin "Bool"
  | .nat => .builtin "Nat"
  | .int => .builtin "Int"
  | .nat8 => .builtin "UInt8"
  | .nat16 => .builtin "UInt16"
  | .nat32 => .builtin "UInt32"
  | .nat64 => .builtin "UInt64"
  | .int8 => .builtin "Int8"
  | .int16 => .builtin "Int16"
  | .int32 => .builtin "Int32"
  | .int64 => .builtin "Int64"
  | .float32 => .builtin "Float32"
  | .float64 => .builtin "Float"
  | .text => .builtin "String"
  | .reserved => .builtin "Reserved"
  | .empty => .builtin "Empty"
  | .principal => .builtin "Principal"

/-- The name of a label. One that is a number, or whose name cannot be used in Lean, is `_7_`: the
number stands for the name in messages. A name that is like this in the file, such as `_7_`, cannot be
used either, because it would stand for that number. -/
def label (id : FieldId) : M String := do
  match (← read).source.names[id]? with
  | some name => return if isNameable name && !isGenerated name && Candid.Label.ofName name matches .name _ then name else s!"_{id}_"
  | none => return s!"_{id}_"

/-- Are these the labels 0, 1, …, and at least two? -/
def isTuple (fields : List (FieldId × α)) : Bool := fields.length > 1 && fields.zipIdx.all fun ((id, _), i) => id.toNat == i

/-- The names that are the last component of a tuple somewhere, or the last of several results. -/
partial def lastNames : TypeExpression → List String
  | .opt t | .vec t => lastNames t
  | .record fields => (if isTuple fields then last (fields.map (·.2)) else []) ++ fields.flatMap (lastNames ·.2)
  | .variant alternatives => alternatives.flatMap (lastNames ·.2)
  | .func parameters results _ => (if results.length > 1 then last results else []) ++ (parameters ++ results).flatMap lastNames
  | .service methods => methods.flatMap (lastNames ·.2)
  | _ => []
where
  last (types : List TypeExpression) : List String := match types.getLast? with
    | some (.name name) => [name]
    | _ => []

def kind (annotations : List Annotation) : String :=
  if annotations.contains .query then ".query"
  else if annotations.contains .compositeQuery then ".compositeQuery"
  else if annotations.contains .oneway then ".oneway"
  else ".update"

mutual

/-- The code of a type. A record or variant in it that needs a declaration is named after `path`. -/
partial def code (path : String) : TypeExpression → M Code
  | .primitive p => return primitive p
  | .name name => do
    let some type := (← read).types[name]? | throw s!"unreachable: {name} is not defined"
    return .declared type
  | .opt t => return .apply "Option" [← code path t]
  | .vec (.primitive .nat8) => return .builtin "ByteArray"
  | .vec t => return .apply "Array" [← code path t]
  | .record fields => do
    if isTuple fields && !(← read).recursive then return .tuple (← parts path (fields.map (·.2)))
    recordStructure path fields
  | .variant alternatives => do
    if let some result ← result? path alternatives then return result
    let name ← fresh path
    declare name none (← alternative name alternatives)
    return .declared name
  | .func parameters results annotations => do
    return .apply "MethodRef" [.builtin (kind annotations), ← signature path parameters results]
  | .service methods => return .service <| ← methods.filterMapM fun (name, type) => do
    let some (kind, type) ← method (path ++ typeName name) type | return none
    return some (name, kind, type)

/-- A record as a structure. -/
partial def recordStructure (path : String) (fields : List (FieldId × TypeExpression)) : M Code := do
  let name ← fresh path
  declare name none (← structured name fields)
  return .declared name

/-- The components of a tuple, or several results. -/
partial def parts (path : String) (types : List TypeExpression) : M (List Code) :=
  types.zipIdx.mapM fun (t, i) => do
    let path := s!"{path}{i + 1}"
    match t with
    | .record fields => if i + 1 == types.length then recordStructure path fields else code path t
    | _ => code path t

partial def declare (name : String) (origin? : Option String) (body : Body) : M Unit :=
  modifyThe State fun s => { s with declarations := s.declarations.push { name, origin?, body } }

/-- `variant { Ok : α; Err : ε }` is `Except ε α`. -/
partial def result? (path : String) (alternatives : List (FieldId × TypeExpression)) : M (Option Code) := do
  let some ok := alternatives.lookup (hashFieldName "Ok") | return none
  let some err := alternatives.lookup (hashFieldName "Err") | return none
  if alternatives.length != 2 || (← read).recursive then return none
  return some (.apply "Except" [← code (path ++ "Error") err, ← code (path ++ "Ok") ok])

partial def fields (path : String) (fs : List (FieldId × TypeExpression)) : M (List (String × Code)) :=
  fs.mapM fun (id, t) => do
    let name ← label id
    return (name, ← code (path ++ "." ++ typeName name) t)

partial def structured (name : String) (fs : List (FieldId × TypeExpression)) : M Body := do
  -- `mk` is the constructor.
  return .structure <| (← fields name fs).map fun (label, t) => (if label == "mk" then s!"_{hashFieldName "mk"}_" else label, t)

partial def alternative (path : String) (alternatives : List (FieldId × TypeExpression)) : M Body :=
  return .inductive <| ← alternatives.mapM fun (id, t) => do
    let name ← label id
    return (name, ← payload (path ++ "." ++ typeName name) t)

partial def payload (path : String) : TypeExpression → M Payload
  | .primitive .null => return .nothing
  | .record fs => do
    -- `Value`, because `path` itself is the constructor if the label begins with a capital letter.
    if fs.isEmpty then return .values [← code (path ++ "Value") (.record fs)]
    if isTuple fs then return .values (← fs.mapM fun (i, t) => code s!"{path}{i.toNat + 1}" t)
    return .fields (← fields path fs)
  | t => return .values [← code (path ++ "Value") t]

/-- The type of a method as that of a Lean function. -/
partial def signature (path : String) (parameters results : List TypeExpression) : M Code := do
  let parameters ← parameters.zipIdx.mapM fun (t, i) =>
    code (path ++ "Argument" ++ (if parameters.length > 1 then toString (i + 1) else "")) t
  let result ← match results with
    | [] => pure (.builtin "Unit")
    | [t] => code (path ++ "Result") t
    | ts => (.apply "Args" [.tuple ·]) <$> parts (path ++ "Result") ts
  return .function parameters result

/-- The kind and signature of a method. The name of its type stands for a function type. -/
partial def method (path : String) (type : TypeExpression) : M (Option (String × Code)) := do
  match type with
  | .func parameters results annotations => return some (kind annotations, ← signature path parameters results)
  | .name name => match (← get).declarations.find? (·.origin? == some name) with
    | some { body := .abbreviation (.apply "MethodRef" [.builtin kind, signature]), .. } => return some (kind, signature)
    | some { body := .abbreviation (.declared other), .. } => match (← get).declarations.find? (·.name == other) with
      | some { origin? := some origin, .. } => method path (.name origin)
      | _ => return none
    | _ => return none
  | _ => return none

end

/-! ## Order, and what is left out -/

/-- The names in groups of those that refer to each other, directly or not. A group comes after
those that it refers to. -/
def components (names : List String) (references : String → List String) : List (List String) :=
  -- What can be reached from `name`, and the names in the order in which they were left, the last first.
  let rec visit : Nat → Std.HashSet String × List String → String → Std.HashSet String × List String
    | 0, state, _ => state
    | fuel + 1, (seen, left), name =>
      if seen.contains name then (seen, left) else
      let (seen, left) := (references name).foldl (visit fuel) (seen.insert name, left)
      (seen, name :: left)
  let visit := visit (names.length + 1)
  let reachable := names.foldl (fun (m : Std.HashMap String (Std.HashSet String)) name => m.insert name (visit ({}, []) name).1) {}
  let reaches (a b : String) : Bool := reachable[a]?.any (·.contains b)
  -- The group that is left last refers to others, and none of them to it.
  let (_, order) := names.foldl visit ({}, [])
  order.foldl (init := []) fun groups name =>
    if groups.any (·.contains name) then groups else (names.filter fun other => reaches name other && reaches other name) :: groups

/-- Declarations that refer to each other, or one that does not or only to itself. -/
abbrev Group := List Declaration

/-- The declarations in groups, each after those that it refers to, and those that have to be
left out, with the reason. -/
def arrange (declarations : Array Declaration) : List Group × List (String × String) := Id.run do
  let byName := declarations.foldl (fun (m : Std.HashMap String Declaration) d => m.insert d.name d) {}
  let components := IC.Import.components (declarations.toList.map (·.name)) fun name => (byName[name]?.map (·.references)).getD []
  let mut groups := []
  let mut omitted : List (String × String) := []
  for component in components do
    let ds := component.filterMap (byName[·]?)
    let inside (name : String) : Bool := component.contains name
    let recursive := ds.any (·.references.any inside)
    let missing := ds.findSome? fun d => d.references.find? fun name => omitted.any (·.1 == name)
    let abbreviations := ds.filter (·.abbreviation?.isSome)
    -- The abbreviations, each after those that it refers to.
    let order := IC.Import.components (abbreviations.map (·.name)) fun name =>
      ((byName[name]?.map (·.references)).getD []).filter fun other => abbreviations.any (·.name == other)
    let endless := order.any fun names => names.length > 1 || names.any fun name => (byName[name]?.any (·.references.contains name))
    let reason? :=
      if let some name := missing then some s!"it refers to {name}"
      else if ds.any (·.body.codes.any (·.inServices.any inside)) then some "a service in it refers to it"
      else if endless then some "it has no beginning: it refers to itself without a record or variant"
      else none
    if let some reason := reason? then
      omitted := omitted ++ component.map (·, reason)
    else if !recursive then groups := groups ++ [ds]
    else
      let expanded (d : Declaration) : Declaration :=
        { d with body := d.body.map (·.replace fun name => if inside name then byName[name]?.bind (·.abbreviation?) else none) }
      -- In the order of the file.
      let types := declarations.toList.filter fun d => inside d.name && d.abbreviation?.isNone
      groups := groups ++ [types.map expanded] ++ order.map (·.filterMap (byName[·]?))
  return (groups, omitted)

/-- Is this the name of `outer`, or of something inside it? -/
def isWithin (outer name : String) : Bool := s!"{name}.".startsWith s!"{outer}."

/-- New names for the types that would have the name of something else. The field `From` of a `Transfer` is `Transfer.From`
to Lean, and so are alternatives of variants, so the type of the field becomes `Transfer.FromValue`. The names of the types
inside that follow. With an `outer`, no type is called `{outer}.{x}` if one is called `x`. None has a name in `avoid` either. -/
def newNames (types : List Declaration) (outer : Option String) (avoid : List String := []) : Std.HashMap String String := Id.run do
  -- A type comes before those inside it, whose names are longer.
  let types := (types.mergeSort (·.name.length ≤ ·.name.length)).toArray
  let mut names := types.map (·.name)
  let mut members : Std.HashSet String := {}
  for (d, i) in types.zipIdx do
    let mut name := names[i]!
    let hides (name : String) := outer.any fun outer => names.any (name == s!"{outer}.{·}")
    if members.contains name || hides name || avoid.contains name then
      -- Nothing may be inside the new name yet.
      let isFree (new : String) := !members.contains new && !hides new && !avoid.contains new && !names.any fun other =>
        isWithin new other || outer.any (isWithin s!"{·}.{new}" other)
      let new := firstFree (if name.endsWith "Value" then name else s!"{name}Value") isFree
      names := names.map fun other => if isWithin name other then new ++ (other.drop name.length).toString else other
      name := new
    -- A label with a dot is a single part of a name, so no type has it.
    members := members.insertMany ((d.body.members.filter (!·.contains '.')).map (s!"{name}.{·}"))
  return .ofList ((types.map (·.name)).zip names).toList

/-- The names of the types that have a value, as Lean will find, and their places in an order in which each
needs only the values of those before it. If the given order is like that, it stays. -/
partial def inhabited (declarations : List Declaration) : Std.HashMap String Nat := go {} declarations
where
  go (known : Std.HashMap String Nat) (rest : List Declaration) : Std.HashMap String Nat :=
    match rest.find? (holds known ·.body) with
    | some d => go (known.insert d.name known.size) (rest.eraseP (·.name == d.name))
    | none => known
  code (known : Std.HashMap String Nat) : Code → Bool
    | .builtin name => name != "Empty"
    | .declared name => known.contains name
    | .apply "Except" (error :: _) => code known error
    | .tuple parts => parts.all (code known)
    | _ => true
  holds (known : Std.HashMap String Nat) : Body → Bool
    | .structure fields => fields.all (code known ·.2)
    | .inductive alternatives => alternatives.any fun (_, payload) => match payload with
      | .nothing => true
      | .values types => types.all (code known)
      | .fields fields => fields.all (code known ·.2)
    | .abbreviation type => code known type

/-- The names of the types that have no value, and of those that refer to them. Lean cannot derive everything for these. -/
def strange (declarations : List Declaration) : List String :=
  let inhabited := inhabited declarations
  let rec go (fuel : Nat) (names : List String) : List String := match fuel with
    | 0 => names
    | n + 1 =>
      let more := declarations.filter fun d => !names.contains d.name && d.references.any names.contains
      if more.isEmpty then names else go n (names ++ more.map (·.name))
  go declarations.length ((declarations.filter fun d => !inhabited.contains d.name).map (·.name))

/-! ## What Lean finds out by itself -/

/-- The parts of a full name. -/
abbrev Path := List String

/-- What Lean knows where it reads some code. -/
structure Scope where
  /-- The namespace that is open. For `structure Transfer.Account` Lean opens `Transfer`, and for types that are declared
  together the namespace that they have in common. -/
  inside : Path
  /-- The types that are being declared. -/
  own : List Path := []
  /-- What was declared before. -/
  declared : Std.HashSet Path
  /-- Can this be a field, which those after it can refer to? -/
  isVariable : String → Bool := fun _ => false

namespace Scope

/-- What Lean takes a name for, if that belongs to the interface. (`resolveLocalName` and `resolveGlobalName` are its rules.)
First come the types that are being declared, the last one before the others: the name has to be the end of the full name,
with at least what follows the open namespace. Then Lean looks in the open namespace, and in those around it. So inside
`structure Transfer.Account` the name `Account` is not the type `Account`, but this structure. -/
def find? (scope : Scope) (name : Path) : Option Path :=
  if name.head?.all scope.isVariable then none else
  (scope.own.reverse.find? fun type => name.isSuffixOf type && (type.drop scope.inside.length).isSuffixOf name).or <|
    (List.range (scope.inside.length + 1)).reverse.findSome? fun n =>
      let type := scope.inside.take n ++ name
      if scope.declared.contains type then some type else none

/-- Where these types are declared. -/
def declaring (scope : Scope) (types : List Path) : Scope :=
  let common (a b : Path) : Path := (a.zip b).takeWhile (fun (a, b) => a == b) |>.map (·.1)
  { scope with own := types, inside := match types.map (·.dropLast) with
    | [] => scope.inside
    | inside :: rest => rest.foldl common inside }

/-- After something was declared. -/
def after (scope : Scope) (names : List Path) : Scope := { scope with declared := scope.declared.insertMany names }

end Scope

/-- The types that hide a constructor of another one. What Lean derives for a type has the full names of its constructors, but Lean
looks for those in the open namespace first. So in the interface `Ledger` it takes `Ledger.Account.mk`, the constructor of `Account`,
for that of a type `Ledger.Account`, if there is one by then. (<https://github.com/leanprover/lean4/issues/17519>) -/
def hidingTypes (root : Path) (groups : List Group) : List String := Id.run do
  let all := groups.flatten
  let strange := strange all
  let path (d : Declaration) : Path := root ++ d.name.splitOn "."
  let mut found := []
  let mut scope : Scope := { inside := root, declared := {} }
  for group in groups do
    scope := scope.after (group.flatMap fun d => path d :: (d.body.members ++ d.body.constructors).map (path d ++ [·]))
    let after := { scope.declaring (group.map path) with own := [] }
    -- `CandidType`, which is all that is derived for a strange type, does not have this mistake, and an empty structure needs no constructor.
    for d in group.filter fun d => !strange.contains d.name && !d.body matches .structure [] do
      for constructor in d.body.constructors do
        let some other := after.find? (path d ++ [constructor]) | continue
        if other != path d ++ [constructor] then
          found := found ++ (all.filter fun d => path d == other || path d == other.dropLast).map (·.name)
  return found

/-- `newNames`, but so that no type hides a constructor of another one. -/
partial def visibleNames (root : Path) (groups : List Group) (outer : Option String) (avoid : List String := []) : Std.HashMap String String :=
  let names := newNames groups.flatten outer avoid
  match hidingTypes root (groups.map (·.map (·.renamed names))) with
  | [] => names
  | more => visibleNames root groups outer (avoid ++ more)

/-- Does this tell Lean that the types that are being declared, `isOwn`, are in `Type`? What is a part of another type is, and
so is the result of a function. -/
partial def Code.settlesUniverse (isOwn : Code → Bool) : Code → Bool
  | .apply _ parts | .tuple parts => parts.any fun type => isOwn type || type.settlesUniverse isOwn
  | .function parameters result => isOwn result || (result :: parameters).any (·.settlesUniverse isOwn)
  | _ => false

/-- Does Lean need to know it here, without being told? A parameter of a function could be in `Prop` as well. -/
partial def Code.needsUniverse (isOwn : Code → Bool) : Code → Bool
  | .apply _ parts | .tuple parts => parts.any (·.needsUniverse isOwn)
  | .function parameters result => parameters.any isOwn || (result :: parameters).any (·.needsUniverse isOwn)
  | _ => false

/-- Do these types have to say that they are in `Type`? Lean tries to find it out while it reads them, and gives up at the end
of the first field or constructor that needs to know it, if nothing up to there has told it. -/
def leavesUniverseOpen (group : Group) : Bool :=
  let isOwn : Code → Bool
    | .declared name => group.any (·.name == name)
    | _ => false
  let items := group.flatMap fun d => match d.body with
    | .inductive alternatives => alternatives.map fun alternative => (Body.inductive [alternative]).codes
    | body => body.codes.map ([·])
  match items.find? (·.any fun type => type.settlesUniverse isOwn || type.needsUniverse isOwn) with
  | some item => !item.any (·.settlesUniverse isOwn)
  | none => false

/-- If Lean needs more instances than this to find one, it gives up. That is the default of `synthInstance.maxSize`. -/
def maxInstances : Nat := 128

/-- The sizes of the types that are abbreviations, except for those of large functions. They get instances of their own, and so they
count as one type in others, also in those of users. -/
def abbreviationSizes (declarations : List Declaration) : Std.HashMap String Nat :=
  declarations.foldl (init := {}) fun sizes d => match d.abbreviation? with
    | none => sizes
    | some type =>
      let size := type.size sizes
      if type matches .apply "MethodRef" _ && 2 * size > maxInstances then sizes else sizes.insert d.name size

/-! ## Printing -/

/-- Text for a comment, which it cannot end. -/
private def comment (text : String) : String := text.replace "-/" "- /" |>.replace "/-" "/ -"

private def docComment (indent : String) (text? : Option String) : String := match text? with
  | none => ""
  | some text => s!"{indent}/-- {(comment text).trimAscii.toString.replace "\n" s!"\n{indent}"} -/\n"

structure Printer where
  /-- The names of Lean and of this library that have to be written in full, because something else
  has them too. -/
  shadowed : String → Bool
  reserved : String → Bool
  source : Source
  /-- A type that has no value, or that refers to one. Lean cannot derive everything for it. -/
  isStrange : Declaration → Bool
  isOption : Code → Bool
  sizes : Std.HashMap String Nat
  /-- The namespace of the interface. -/
  root : Path
  scope : Scope

/-- Names of Lean and of this library that the code uses, as they are in full. -/
private def usedNames : List (String × String) :=
  ["Unit", "Bool", "Nat", "Int", "UInt8", "UInt16", "UInt32", "UInt64", "Int8", "Int16", "Int32", "Int64", "Float32", "Float", "String",
    "Empty", "ByteArray", "Option", "Array", "Except", "Repr", "BEq", "Inhabited"].map (fun x => (x, s!"_root_.{x}")) ++
  ["Reserved", "Principal", "MethodRef", "ServiceRef", "Args", "Call", "CandidType", "Signature", "remote", "encodeCandid"].map (fun x => (x, s!"_root_.IC.{x}")) ++
  [("none", "_root_.Option.none"), ("true", "_root_.Bool.true"), ("inferInstance", "_root_.inferInstance")]

namespace Printer
variable (p : Printer)

/-- A name of Lean or of this library, or one in the namespace of that. -/
def builtin (name : String) (rest : Path := []) : String :=
  let isShadowed := p.shadowed name || (p.scope.find? (name :: rest)).isSome
  ".".intercalate ((if isShadowed then (usedNames.lookup name).getD name else name) :: rest)

def identifier (name : String) : String := Import.identifier name p.reserved

/-- A name with several parts. -/
def qualified (name : Path) : String := ".".intercalate (name.map p.identifier)

/-- The full name of a type of the interface. -/
def path (name : String) : Path := p.root ++ name.splitOn "."

/-- Something that belongs to the interface, with as many parts of its full name as Lean needs to find it: `Account`, or
`Ledger.Account` where `Account` is something else. -/
def reference (path : Path) : String :=
  let names := (List.range (p.root.length + 1)).map fun n => path.drop (p.root.length - n)
  match names.find? (p.scope.find? · == some path) with
  | some name => p.qualified name
  | none => p.qualified ("_root_" :: path)

/-- `level` is what the context binds with: 0 not at all, 1 as `→`, 2 as `×`, and 3 as a
function its argument. -/
partial def code (level : Nat) : Code → String
  | .builtin name => p.builtin name
  | .declared name => p.reference (p.path name)
  | .apply function arguments =>
    parens (level ≥ 3) s!"{p.builtin function} {" ".intercalate (arguments.map (code 3))}"
  | .tuple parts => parens (level ≥ 2) (" × ".intercalate (parts.map (code 2)))
  | .function parameters result => parens (level ≥ 1) (" → ".intercalate (parameters.map (code 1) ++ [code 0 result]))
  | .service methods =>
    let items := methods.map fun (name, kind, type) => s!"({repr name}, {p.builtin "Signature" ["type"]} {kind} {code 3 type})"
    parens (level ≥ 3) s!"{p.builtin "ServiceRef"} (.service [{", ".intercalate items}])"
where
  parens (needed : Bool) (s : String) : String := if needed then s!"({s})" else s

/-- The comment before a field or alternative. -/
private def doc (d : Declaration) (member : String) : Option String := do
  p.source.docs[s!"{← d.origin?}.{(Candid.Label.ofName member).fieldId}"]?

def deriving' (d : Declaration) : String :=
  let classes := if p.isStrange d then ["CandidType"] else ["CandidType", "Repr", "BEq", "Inhabited"]
  s!"  deriving {", ".intercalate (classes.map (p.builtin ·))}\n"

/-- `universe'` is what follows the name of a structure or an inductive type. -/
def declaration (universe' : String) (d : Declaration) : String :=
  let start := docComment "" (d.origin?.bind (p.source.docs[·]?))
  let name := p.qualified (d.name.splitOn ".")
  match d.body with
  | .structure fields =>
    let lines := fields.map fun (label, type) =>
      let default := if p.isOption type then s!" := {p.builtin "none"}" else ""
      s!"{docComment "  " (p.doc d label)}  {p.identifier label} : {p.code 0 type}{default}\n"
    s!"{start}structure {name}{universe'} where\n{String.join lines}{p.deriving' d}"
  | .inductive alternatives =>
    let lines := alternatives.map fun (label, payload) =>
      let arguments := match payload with
        | .nothing => ""
        | .values types => String.join (types.map fun type => s!" (_ : {p.code 0 type})")
        | .fields fields => String.join (fields.map fun (label, type) => s!" ({p.identifier label} : {p.code 0 type})")
      s!"{docComment "  " (p.doc d label)}  | {p.identifier label}{arguments}\n"
    s!"{start}inductive {name}{universe'} where\n{String.join lines}{p.deriving' d}"
  | .abbreviation type => s!"{start}abbrev {name} := {p.code 0 type}\n"

/-- What a command begins with in which Lean looks for `CandidType` for `types`, and also for `BEq` for `fields`. Where it reads the
type of a service, it looks for the signatures of the methods. -/
def limit (types : List Code) (fields : List Code := []) : String :=
  let most (instances : Nat) (types : List Code) := (types.map (instances * ·.size p.sizes)).foldl max 0
  let count := max (most 2 (types ++ (types ++ fields).flatMap (·.signatures))) (most 3 fields)
  if count > maxInstances then s!"set_option synthInstance.maxSize {count.nextPowerOfTwo} in\n" else ""

/-- The instance for the type of a large function, which has none of the `sizes`. -/
def instance' (d : Declaration) : String := match d.abbreviation? with
  | some type =>
    if p.sizes.contains d.name then "" else
    let p := { p with scope := p.scope.after [p.path d.name] }
    s!"\n{p.limit [type]}instance : {p.builtin "CandidType"} {p.code 0 (.declared d.name)} := {p.builtin "inferInstance"}\n"
  | none => ""

def group (g : Group) : String :=
  let inside := { p with scope := p.scope.declaring (g.map fun (d : Declaration) => p.path d.name) }
  let declarations := g.map (inside.declaration (if leavesUniverseOpen g then " : Type" else ""))
  let limit := match g.map (·.abbreviation?) with
    | [some type] => p.limit type.signatures
    | _ => p.limit [] (fields := g.flatMap (·.body.codes))
  limit ++ (if g.length > 1 then s!"mutual\n\n{"\n".intercalate declarations}\nend\n" else String.join declarations) ++ String.join (g.map p.instance')

end Printer

/-! ## The whole -/

structure Output where
  /-- Lean commands. They need `import IC` and `open IC`. -/
  text : String
  /-- What could not be expressed, with the reason. -/
  omitted : List (String × String)
  /-- The types in the file, and their names in Lean, for those that are not left out. -/
  types : List (String × String)
  /-- The Lean names of all inductive types, also of those without a name in the file, with their constructors. -/
  variants : List (String × List String)
  /-- Does the code declare a structure with the name of the interface? Without a service that is only a namespace. -/
  hasStructure : Bool
  /-- How many values the canister takes when it is installed. -/
  parameters : Nat

/-- The methods with the names of their functions. The structure for the canister has a field and a constructor, so the function for
`mk` is `mk'`, or `mk''` if there is a method `mk'` too. -/
def functionNames (methods : List String) : List (String × String) :=
  let (renamed, kept) := methods.partition fun method => ["canister", "mk"].contains method || isGenerated method
  renamed.foldl (init := kept.map fun method => (method, method)) fun names method =>
    let primed := (List.range (methods.length + 1)).map fun n => method.pushn '\'' (n + 1)
    (method, (primed.find? fun name => !names.any (·.2 == name)).getD method) :: names

/-- The labels of records, which are variables in the types of the fields after them. -/
private partial def recordLabels : TypeExpression → List FieldId
  | .opt t | .vec t => recordLabels t
  | .record fields => fields.map (·.1) ++ fields.flatMap (recordLabels ·.2)
  | .variant alternatives => alternatives.flatMap (recordLabels ·.2)
  | .func parameters results _ => (parameters ++ results).flatMap recordLabels
  | .service methods => methods.flatMap (recordLabels ·.2)
  | _ => []

/-- If the type is that of a service: the names that lead to its definition, and its methods. -/
private def methodsOf (definitions : List (String × TypeExpression)) : Nat → TypeExpression → Option (List String × List (String × TypeExpression))
  | _, .service methods => some ([], methods)
  | n + 1, .name name => do
    let (names, methods) ← methodsOf definitions n (← definitions.lookup name)
    return (name :: names, methods)
  | _, _ => none

/-- The code for the description `text`. `files` has the descriptions that it imports, by the paths
that it has for them. If the code is not for people to read, `inFull` makes it write all names of
Lean and of this library in full, so that it does not matter what else has them. `reserved` are the
words that cannot be names, and `around` is the namespace that the code will be in. If the canister takes
values when it is installed, `installation?` is the name for one more function, which makes a message of them. If
there are several, it takes them as a tuple. -/
def generate (name : String) (text : String) (files : _root_.Candid.Did.Files := []) (inFull : Bool := false)
    (reserved : String → Bool := keywords.contains) (around : Path := []) (installation? : Option Path := none) : Except String Output := do
  discard <| _root_.Candid.Did.checkDescriptionIn files text
  let description ← _root_.Candid.Did.expand ((_root_.Candid.Did.rootLocation, text) :: files)
  let source := (text :: files.map (·.2)).foldl Source.scan {}
  let definitions := description.definitions
  let service? := description.service.bind fun s => methodsOf definitions (definitions.length + 1) s.service
  let (serviceNames, methods) := service?.getD ([], [])
  let parameters := (description.service.bind (·.init)).getD []
  let installed := if installation?.isSome then parameters else []
  -- They are as the results of a function: several are a tuple, and the last of them cannot be one too.
  let installing : List TypeExpression := if installed.isEmpty then [] else [.func [] installed []]
  let labelsIn (types : List TypeExpression) := (types.flatMap recordLabels).filterMap (source.names[·]?)
  let labels := labelsIn (definitions.map (·.2) ++ methods.map (·.2))
  -- The type of the service itself is the structure `name`. It is a type of its own only if others refer to it.
  let itself? := serviceNames.head?.filter fun itself =>
    !((definitions.filter (·.1 != itself)).map (·.2) ++ methods.map (·.2)).any fun t => (_root_.Candid.Did.typeNames t).contains itself
  let definitions := definitions.filter (some ·.1 != itself?)
  let taken := ("canister" :: "mk" :: methods.map (·.1) ++ labels).foldl (·.insert ·) ({} : Std.HashSet String)
  let (types, state) := (definitions.foldlM (init := ({} : Std.HashMap String String)) fun types (candid, _) => do
    return types.insert candid (← fresh (typeName candid)) : StateM State _).run { taken }
  let components := IC.Import.components (definitions.map (·.1)) fun x => ((definitions.lookup x).map _root_.Candid.Did.typeNames).getD []
  let refersToItself (x : String) (t : TypeExpression) : Bool :=
    (_root_.Candid.Did.typeNames t).any fun y => components.any fun c => c.contains x && c.contains y
  let last := (definitions.map (·.2) ++ methods.map (·.2) ++ installing).flatMap lastNames |>.foldl (init := ({} : Std.HashSet String)) fun last name =>
    -- With what it is another name for.
    (List.range definitions.length).foldl (init := (last.insert name, name)) (fun (last, name) _ => match definitions.lookup name with
      | some (.name other) => (last.insert other, other)
      | _ => (last, name)) |>.1
  let define (candid lean : String) (t : TypeExpression) : M Unit := do
    match t with
    | .record fields =>
      if isTuple fields && !(← read).recursive && !last.contains candid then declare lean candid (.abbreviation (← code lean t))
      else declare lean candid (← structured lean fields)
    | .variant alternatives => match ← result? lean alternatives with
      | some result => declare lean candid (.abbreviation result)
      | none => declare lean candid (← alternative lean alternatives)
    | .opt _ | .vec _ => declare lean candid (.abbreviation (← code (lean ++ ".Item") t))
    | t => declare lean candid (.abbreviation (← code lean t))
  let build : M (List (String × Option (String × Code)) × Option Code) := do
    -- Function types first: the name of one can be the type of a method.
    let (functions, others) := definitions.partition (·.2 matches .func ..)
    for (candid, t) in functions ++ others do
      let some lean := types[candid]? | throw "unreachable: a definition without a name"
      withReader (fun env => { env with recursive := refersToItself candid t }) (define candid lean t)
    let methods ← methods.mapM fun (name, t) => return (name, ← method (typeName name ++ "") t)
    -- After the methods: types have the same names if this is left out.
    let installed? ← match installed with
      | [] => pure none
      | [t] => some <$> code "Installation" t
      | ts => (some <| .tuple ·) <$> parts "Installation" ts
    return (methods, installed?)
  let ((methods, installed?), state) ← build.run { source, types } |>.run state
  -- In the order of the file, with the types without a name before what they are a part of.
  let place (d : Declaration) : Nat := match d.origin? with
    | some origin => (definitions.findIdx? (·.1 == origin)).getD 0
    | none => 0
  let all := state.declarations
  let keyed := (List.range all.size).filterMap fun i => all[i]?.map fun d =>
    let owner := (all.extract i).find? fun (d : Declaration) => d.origin?.isSome
    (((owner.map place).getD definitions.length, i), d)
  let declarations := (keyed.mergeSort fun a b => a.1.1 < b.1.1 || (a.1.1 == b.1.1 && a.1.2 ≤ b.1.2)).toArray.map (·.2)
  let (groups, omitted) := arrange declarations
  let mut omitted := omitted.map fun (name, reason) => (s!"the type {name}", reason)
  let missing? (omitted : List (String × String)) (type : Code) := type.references.find? fun t => omitted.any (·.1 == s!"the type {t}")
  let mut callable := []
  for (method, type?) in methods do
    let some (kind, type) := type? | continue
    if let some missing := missing? omitted type then
      omitted := omitted ++ [(s!"the method {method}", s!"it refers to {missing}")]
    else if !isNameable method then
      omitted := omitted ++ [(s!"the method {repr method}", "Lean cannot have this name")]
    else callable := callable ++ [(method, kind, type)]
  let mut installed? := installed?
  if let some missing := installed?.bind (missing? omitted) then
    omitted := omitted ++ [("the type of an installation", s!"it refers to {missing}")]
    installed? := none
  -- If the interface `Ledger` has a type `Ledger`, the types inside that cannot have the names of others: what Lean derives
  -- for a type `Account` calls it `Ledger.Account`. Without functions Lean may accept such names, and then they stay.
  let root := around ++ [name]
  let hasFunctions := !callable.isEmpty || installed?.isSome
  let newNames := visibleNames root groups (if hasFunctions && groups.flatten.any (·.name == name) then some name else none)
  let renamed (type : Code) : Code := type.map fun name => .declared (newNames.getD name name)
  let groups : List Group := groups.map (·.map (·.renamed newNames))
  let all := groups.flatten
  let abbreviations := all.foldl (fun (m : Std.HashMap String Code) d => match d.abbreviation? with | some t => m.insert d.name t | none => m) {}
  let rec isOption (fuel : Nat) (t : Code) : Bool := match fuel, t with
    | _, .apply "Option" _ => true
    | n + 1, .declared name => (abbreviations[name]?.map (isOption n)).getD false
    | _, _ => false
  let names := (name :: all.map (·.name) ++ labels ++ methods.map (·.1)).foldl (·.insert ·) ({} : Std.HashSet String)
  let inhabited := inhabited all
  let strange := strange all
  let printer : Printer := {
    shadowed := fun x => inFull || names.contains x
    reserved, source, isStrange := fun d => strange.contains d.name, isOption := isOption 100, sizes := abbreviationSizes all
    root, scope := { inside := root, declared := {root} } }
  -- Lean derives `Inhabited` for the types of a group one after the other, so none can need the value of a
  -- later one. It is not derived for strange types, which stay as they are.
  let groups := groups.map fun g => if g.any printer.isStrange then g else
    g.mergeSort fun a b => inhabited.getD a.name 0 ≤ inhabited.getD b.name 0
  let mut scope := printer.scope
  let mut types := []
  for g in groups do
    types := types ++ [{ printer with scope := { scope with isVariable := (labels ++ labelsIn installed).contains } }.group g]
    scope := scope.after (g.flatMap fun d => printer.path d.name :: d.body.members.map fun label => printer.path d.name ++ [label])
  let mut functions := []
  let functionNames := functionNames (callable.map (·.1))
  let functionName (method : String) := (functionNames.lookup method).getD method
  for (method, kind, type) in callable do
    let type := match renamed type with
      | .function parameters result => .function parameters (.apply "Call" [result])
      | other => other
    let printer := { printer with scope }
    -- A type or a method can have the name of the interface too. In full it does not matter what else has it.
    let self := if inFull then printer.qualified ("_root_" :: root) else printer.reference root
    let comment? := source.docs[s!"{serviceNames.getLast?.getD ""}.{hashFieldName method}"]?
    let isQuery := if kind == ".query" || kind == ".compositeQuery" then s!" (isQuery := {printer.builtin "true"})" else ""
    functions := functions ++ [s!"{printer.limit [type]}{docComment "" comment?}def {printer.identifier (functionName method)} (self : {self}) : {printer.code 0 type} :=\n  {printer.builtin "remote"} self.canister {repr method}{isQuery}\n"]
    scope := scope.after [root ++ [functionName method]]
  if let (some path, some type) := (installation?, installed?.map renamed) then
    let printer := { printer with scope }
    let encode := printer.builtin "encodeCandid"
    let value := if installed.length > 1 then s!"fun values => {encode} ({printer.builtin "Args" ["mk"]} values)" else encode
    functions := functions ++ [s!"{printer.limit [type]}def {printer.qualified path} : {printer.code 0 (.function [type] (.builtin "ByteArray"))} :=\n  {value}\n"]
  let namespace' := printer.identifier name
  let structure' := if service?.isNone then "" else
    s!"/-- A canister with this interface. -/\nstructure {namespace'} where\n  canister : {printer.builtin "Principal"}\n  deriving {", ".intercalate (["Repr", "BEq", "Inhabited"].map (printer.builtin ·))}\n\n"
  let notes := omitted.map fun (what, reason) => s!"-- Left out: {what}. {capitalized reason}.\n"
  let text := s!"{structure'}namespace {namespace'}\n\n{"\n".intercalate (types ++ functions)}{if notes.isEmpty then "" else "\n"}{String.join notes}\nend {namespace'}\n"
  let variants := all.filterMap fun d => match d.body with | .inductive _ => some (d.name, d.body.constructors) | _ => none
  return { text, omitted, types := all.filterMap fun d => d.origin?.map (·, d.name), variants, hasStructure := service?.isSome, parameters := parameters.length }

/-- Reads a description, and those that it imports. -/
partial def readFiles (file : System.FilePath) : IO (String × _root_.Candid.Did.Files) := do
  let directory := file.parent.getD "."
  let text ← IO.FS.readFile file
  let rec visit (location text : String) (files : _root_.Candid.Did.Files) : IO _root_.Candid.Did.Files := do
    let .ok description := _root_.Candid.Did.parseDescription text | return files
    let mut files := files
    for i in description.imports do
      let .ok path := _root_.Candid.Did.resolvePath location i.ref | continue
      if path == _root_.Candid.Did.rootLocation || files.any (·.1 == path) then continue
      let file : System.FilePath := if path.startsWith "/" then path else directory / path
      let text ← IO.FS.readFile file
      files ← visit path text (files ++ [(path, text)])
    return files
  return (text, ← visit _root_.Candid.Did.rootLocation text [])

end IC.Import

import IC.Candid.Schema

/-!
What the bytes of a key mean, as a value that is saved with a map.

The keys of a map cannot be converted one by one as they are read, as its values can: the map finds a key by its
bytes, and they are in the order of the bytes. So a later version of a canister has to give the keys that are there
the same bytes. When it starts, the format of its keys is compared with the saved one, and a change that would make
other keys of the bytes stops the upgrade.
-/

namespace IC

open IC.Candid (Condition)

/-- What a type is called, with its parameters, as in `Ref(User.Number)`. In another version it can be in another namespace, or be called something else.
So it is known by each name in it alone, too. -/
structure StableKey.Format.TypeName where
  /-- Without namespaces: `Ref(Number)`. -/
  short : String
  full : String
  /-- Its own name and those of its parameters, each with none of its namespaces, with the innermost one, with the innermost two, and so on. -/
  parts : List String
  deriving Inhabited, BEq, CandidType

namespace StableKey.Format.TypeName

/-- The name of a type of the program. `names` has its own, first without namespaces, then with the innermost one, and at last with all. -/
def of (names : List String) (parameters : List TypeName) : TypeName :=
  let applied (name : String) (parameters : List String) := if parameters.isEmpty then name else s!"{name}({", ".intercalate parameters})"
  { short := applied (names.headD "") (parameters.map (·.short))
    full := applied (names.getLastD "") (parameters.map (·.full))
    parts := names ++ parameters.flatMap (·.parts) }

/-- What has no namespaces, such as a parameter that is a value. -/
def text (text : String) : TypeName := { short := text, full := text, parts := [text] }

/-- The type of `StableKey.Format.basic name`. That is its name in Lean, which no type of a program can have. -/
def ofBasic (name : String) : TypeName :=
  if name == "principal" then .of ["Principal", "IC.Principal"] [] else .text <| match name with
    | "nat" => "Nat" | "int" => "Int" | "bool" => "Bool" | "char" => "Char" | "text" => "String" | "blob" => "ByteArray"
    | name => if name.startsWith "nat" then s!"UInt{name.drop 3}" else if name.startsWith "int" then s!"Int{name.drop 3}" else name

/-- All texts by which another version knows the type. -/
def all (name : TypeName) : List String := (name.short :: name.full :: name.parts).eraseDups

end StableKey.Format.TypeName

/-- What the bytes of a key mean. -/
inductive StableKey.Format where
  /-- One of the types that this library has the bytes of. -/
  | basic (name : String)
  /-- Bytes, always this many. -/
  | bytes (size : Nat)
  | option (value : StableKey.Format)
  /-- The complement of the bytes of `value`. -/
  | down (value : StableKey.Format)
  /-- One after the other. A component of a tuple has no name. -/
  | fields (fields : List (String × StableKey.Format))
  /-- The number of a constructor, and its arguments. -/
  | constructors (constructors : List (String × StableKey.Format))
  /-- The bytes of `value`, for keys that satisfy a condition. -/
  | where (condition : Condition) (value : StableKey.Format)
  /-- The bytes of `value`, which belong to a type of the program. -/
  | named (type : StableKey.Format.TypeName) (value : StableKey.Format)
  deriving Inhabited, BEq, CandidType

namespace StableKey.Format

partial def toString : StableKey.Format → String
  | basic name => name
  | bytes size => s!"{size} bytes"
  | option value => s!"opt {value.toString}"
  | down value => s!"down {value.toString}"
  | fields [] => "nothing"
  | fields fs => s!"({", ".intercalate (fs.map field)})"
  | constructors cs => " | ".intercalate (cs.map constructor)
  | .where _ value | named _ value => value.toString
where
  field : String × StableKey.Format → String
    | ("", format) => format.toString
    | (name, format) => s!"{name} : {format.toString}"
  constructor : String × StableKey.Format → String
    | (name, fields []) => name
    | (name, value) => s!"{name} {value.toString}"

instance : ToString StableKey.Format := ⟨toString⟩

/-- What a type is called in the names of others and in conditions. -/
partial def typeName : StableKey.Format → TypeName
  | named type _ => type
  | basic name => .ofBasic name
  | option value => made "Option " [value]
  | down value => made "Down " [value]
  | fields fs => made "(" (fs.map (·.2)) ")"
  | .where condition value => made "(" [value] s!" where {condition.key})"
  | format => .text format.toString
where
  made (before : String) (values : List StableKey.Format) (after : String := "") : TypeName :=
    let types := values.map typeName
    let text (name : TypeName → String) := before ++ ", ".intercalate (types.map name) ++ after
    { short := text (·.short), full := text (·.full), parts := types.flatMap (·.parts) }

/-- The names of all types of the program in it. -/
partial def types : StableKey.Format → List TypeName
  | named type f => type :: f.types
  | option f | down f | .where _ f => f.types
  | fields fs | constructors fs => fs.flatMap (·.2.types)
  | basic _ | bytes _ => []

/-- All conditions on the keys. -/
partial def conditions : StableKey.Format → List Condition
  | .where condition f => condition :: f.conditions
  | option f | down f | named _ f => f.conditions
  | fields fs | constructors fs => fs.flatMap (·.2.conditions)
  | basic _ | bytes _ => []

/-! ## Parts

What is written one after the other are the parts of a key. Structures in structures make no difference to the bytes. But something without
bytes is a part too, since a text in front of it is not the last one, and is written in another way. -/

/-- How many parts a key has. -/
partial def size : StableKey.Format → Nat
  | fields (f :: fs) => ((f :: fs).map (·.2.size)).sum
  | .where _ f | named _ f => f.size
  | _ => 1

/-- Some parts that follow each other, the first of them with this number, counted from 0. -/
structure Place where
  first : Nat
  size : Nat
  /-- If they are inside of a part, in an option, a `Down`, or the arguments of a constructor: the number of this part, and the name of the
  constructor. If that one is inside of another, its number and constructor come first. -/
  within : List (Nat × String) := []
  deriving BEq

instance : ToString Place := ⟨fun p => match p.within with
  | [] => if p.size = 1 then s!"part {p.first + 1}" else s!"parts {p.first + 1} to {p.first + p.size}"
  | (part, _) :: _ => s!"in part {part + 1}"⟩

/-- A name for some of the parts: that of a field, or of the type that they belong to. -/
structure Name where
  /-- `field` or `type`. -/
  kind : String
  name : String
  /-- The same for messages: a field with those around it, a type with its namespace. -/
  path : String
  place : Place
  /-- By what it is known in another version. Several fields can have one name, so there are more ways to tell which it is. -/
  marks : List String
  /-- Those that it also has if all of these parts are inside of another one, and it is compared with names outside of that. -/
  inner : List String

/-- A condition, the path of what it belongs to, and the parts that this has. -/
structure Demand where
  path : String
  place : Place
  condition : Condition

/-- What there is in a key. -/
structure Parts where
  /-- What the parts are, each with a path for messages: the names of the fields around it, or their numbers. -/
  parts : Array (String × StableKey.Format) := #[]
  names : Array Name := #[]
  /-- The names inside of these parts. -/
  inside : Array Name := #[]
  demands : Array Demand := #[]

def join (path name : String) : String := if path.isEmpty then name else s!"{path}.{name}"

mutual

/-- What there is in a key of this format. All paths begin with `path`. -/
partial def parts (f : StableKey.Format) (path : String := "") : Parts := ((f.add path "").run {}).2

/-- Adds what a format has to the end. `around` has the names of the fields around it, without what `path` has as well: the numbers of those of
tuples, and the constructors. -/
partial def add (path around : String) (f : StableKey.Format) : StateM Parts Unit := do
  let place : Place := { first := (← get).parts.size, size := f.size }
  match f with
  | fields (g :: gs) =>
    for (name, field) in g :: gs, i in [1:gs.length + 2] do
      let path := join path (if name.isEmpty then s!"{i}" else name)
      if name.isEmpty then field.add path around else
        let here : Place := { first := (← get).parts.size, size := field.size }
        -- By its name, by its name and those around it, and by its name in the structure, wherever that may have come.
        let marks := [s!"field {name}", s!"path {join around name}", s!"field {name} in {place}"]
        modify fun k => { k with names := k.names.push { kind := "field", name, path, place := here, marks, inner := marks.take 2 } }
        field.add path (join around name)
  | .where condition f =>
    modify fun k => { k with demands := k.demands.push { path, place, condition } }
    f.add path around
  | named type f =>
    let marks := type.all.map (s!"type {·}")
    modify fun k => { k with names := k.names.push { kind := "type", name := type.short, path := type.full, place, marks, inner := marks } }
    f.add path around
  | option f | down f => inside [("", f)]
  | constructors cs => inside cs
  | _ => inside []
where
  /-- One part, with these formats in it, each with the name of its constructor. -/
  inside (fs : List (String × StableKey.Format)) : StateM Parts Unit := modify fun k =>
    let names := fs.toArray.flatMap fun (constructor, g) =>
      let inner := ((g.add (if constructor.isEmpty then path else join path constructor) around).run {}).2
      (inner.names ++ inner.inside).map fun n =>
        { n with marks := n.inner, place := { n.place with within := (k.parts.size, constructor) :: n.place.within } }
    { k with parts := k.parts.push (path, f), inside := k.inside ++ names }

end

/-- Do the bytes of all keys of the format `old` mean the same in the format `new`? If not, why? -/
partial def accepts (old new : StableKey.Format) : Except String Unit := together "the key" "" old new
where
  /-- `what` is the key, or something in it, and its paths begin with `path`. -/
  together (what path : String) (old new : StableKey.Format) : Except String Unit := do
    let (was, is) := (old.parts path, new.parts path)
    unless was.parts.size == is.parts.size do changed what old new
    stay what (was.names ++ was.inside) (is.names ++ is.inside)
    let called (part : String) := if part == path then what else s!"`{part}`"
    for demand in is.demands do
      let there := was.demands.filter (·.place.first == demand.place.first)
      let same := there.filter fun d => d.place == demand.place && d.condition == demand.condition
      -- A structure and a field in it can have the same condition on the same parts.
      let some before := same.find? (·.path == demand.path) <|> same[0]?
        | throw s!"{called demand.path} has to satisfy a condition now that those which are there were not checked for: \
            {demand.condition.shownBeside (there.toList.map (·.condition))}"
      if let some why := moved (mentioned before.path was) (mentioned demand.path is) then
        throw s!"{called demand.path}: in the condition `{demand.condition.shown}`, {why}"
    for (_, a) in was.parts, (path, b) in is.parts do part (called path) a b
  /-- What both versions have a name for has to stand for the same parts. -/
  stay (what : String) (old new : Array Name) (shown : Place → String := (s!"{·}")) : Except String Unit := do
    if let some why := moved old new shown then
      throw s!"{what}: {why} (if only names have changed, upgrade to a version without this name first)"
  /-- A name that has left its place and come to one that nothing of this name had. If both are `shown` in the same way, they are inside of the same part.
  That is found when what is in there is compared. -/
  moved (old new : Array Name) (shown : Place → String := (s!"{·}")) : Option String :=
    let has (names : Array Name) (mark : String) (place : Place) := names.any fun n => n.place == place && n.marks.contains mark
    old.findSome? fun a => a.marks.findSome? fun mark => do
      guard (!has new mark a.place)
      let b ← new.find? fun b => b.marks.contains mark && !has old mark b.place && shown a.place != shown b.place
      return s!"the {a.kind} `{a.path}` was {shown a.place} and is {shown b.place} now{if a.path == b.path then "" else s!", as `{b.path}`"}"
  /-- The fields that a condition can mention: those of its structure, and if two arguments of a constructor have the same name, the last one. -/
  mentioned (path : String) (key : Parts) : Array Name :=
    let own := key.names.toList.filter fun n => n.kind == "field" && n.path == join path n.name
    (own.reverse.eraseDupsBy (·.name == ·.name)).toArray.map fun n => { n with marks := [n.name] }
  part (what : String) : (old new : StableKey.Format) → Except String Unit
    | basic a, basic b =>
      unless a == b || (b == "blob" && (a == "principal" || a == "text")) do changed what (basic a) (basic b)
    | bytes n, bytes m => unless n == m do changed what (bytes n) (bytes m)
    | fields [], fields [] => return
    | option a, option b | down a, down b => together what "" a b
    | constructors cs, constructors ds => do
      numbers what (cs.map (·.1)) (ds.map (·.1))
      stay what (constructors cs).parts.inside (constructors ds).parts.inside fun place => s!"in `{(place.within.headD (0, "")).2}`"
      for (name, a) in cs, (_, b) in ds do together s!"`{name}`" name a b
    | a, b => changed what a b
  changed (what : String) (old new : StableKey.Format) : Except String Unit := throw s!"{what} was {old} and is {new} now"
  /-- Each constructor has to keep its number, with which its keys begin. -/
  numbers (what : String) (old new : List String) : Except String Unit := do
    for name in old, i in [0:old.length] do
      unless new[i]? == some name do
        if let some j := new.idxOf? name then throw s!"{what}: the constructor `{name}` was number {i + 1} and is number {j + 1} now"
        let instead := match new[i]?.filter (!old.contains ·) with
          | some other => s!". `{other}` has its number now, and would get them. If `{other}` is only a new name for `{name}`, `StableKey.via` to a \
              type with the old names keeps the keys"
          | none => ""
        throw s!"{what}: the constructor `{name}` is gone, which there may be keys of{instead}"

end StableKey.Format
end IC

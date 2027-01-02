/-
Values that stay where they are when their type changes (`IC.Candid.Schema`, `IC.Candid.History` and `IC.Candid.Stored`).

`histories` makes up types, changes them again and again as versions of a canister would, and writes values in between. What a version reads
of an entry is kept beside it, as if each version had written all entries again. So what the next version has to read is said without any
memory of older types: it is what that value becomes, by a simple function on values (`convert`) that knows nothing of bytes, or by a clause.
And a version must be refused if and only if there is an entry of which it could not read that, or of which nobody can know whether it would still
mean the same. Whether that is so, `canMeanOther` finds out by trying all meanings that the types can have.

Some of the versions are earlier ones that are installed again. These must read what they read before, unless they are refused.

If a version is refused, the error has to say what helps: another clause, another type, or to write all values again. There has to be a program that does
this and is not refused, or whose error asks for the next one of these.

`differential` does the same for one change of each Lean type of `Tests.Candid`, whose older version is made up, and asks Candid's
specification what the values are.
-/
import IC.Candid.Stored
import Tests.Candid

namespace Tests.Stored

open IC IC.Candid Tests.Candid
open _root_.Candid (Value Slot Primitive Composite FieldId RawTypeTable TypeTable hashFieldName)

/-! ## Types as data -/

/-- A part of a type: a primitive type, or the one with a number, and what Candid does not know of it. -/
structure Part where
  type : Slot
  /-- Conditions, and whether a value that is missing satisfies them. -/
  conditions : List (String × Bool) := []
  default : Option Value := none
  deriving Inhabited, Repr

inductive Node where
  | opt (t : Part)
  | vec (t : Part)
  | record (fields : List (String × Part))
  | variant (alternatives : List (String × Part))
  deriving Inhabited, Repr

/-- A type, whose parts refer to each other by their numbers. -/
structure Types where
  nodes : Array Node
  root : Part
  /-- What tells the names of the nodes apart (`Types.name`). -/
  naming : Nat := 0
  deriving Inhabited, Repr

namespace Types

def raw (T : Types) : RawTypeTable where
  entries := T.nodes.map fun
    | .opt t => .opt t.type
    | .vec t => .vec t.type
    | .record fs => .record (members fs)
    | .variant fs => .variant (members fs)
where members (fs : List (String × Part)) : List (FieldId × Slot) := _root_.Candid.sortById (fs.map fun (name, t) => (hashFieldName name, t.type))

/-- What Candid has before a value of the type. -/
def before (T : Types) (t : Slot) : ByteArray := IC.Candid.headerOf T.raw.entries [t]

def encode (T : Types) (t : Slot) (v : Value) : ByteArray := (do
  let message ← _root_.Candid.encode (← T.raw.check) [t] [v]
  return message.extract (T.before t).size message.size).getD ⟨#[0xde, 0xad]⟩

def decode (T : Types) (t : Slot) (bytes : ByteArray) : Option Value := do
  match ← (_root_.Candid.decode (T.before t ++ bytes)).toOption.map (·.values) with
  | [v] => return v
  | _ => none

/-- The parts of a node. -/
def _root_.Tests.Stored.Node.parts : Node → List Part
  | .opt t | .vec t => [t]
  | .record fs | .variant fs => fs.map (·.2)

/-- The nodes that these parts need. -/
partial def needed (T : Types) (parts : List Part) (seen : List Nat := []) : List Nat := match parts with
  | [] => seen
  | t :: parts => match t.type with
    | .ref i => if seen.contains i then T.needed parts seen else T.needed (T.nodes[i]!.parts ++ parts) (i :: seen)
    | _ => T.needed parts seen

/-- The types that are declared together with node `i`, as in a `mutual` block: those that need it and that it needs, and itself. -/
def blocks (T : Types) : Array (List Nat) :=
  let below := T.nodes.map fun node => T.needed node.parts
  below.mapIdx fun i needed => (List.range T.nodes.size).filter fun j => i == j || needed.contains j && below[j]!.contains i

/-- The name, the arguments and the text of the values of node `i`, whose place in its block is `place`. In most types all nodes have the same name, and
something that Candid does not know of the arguments is all that tells them apart. In the last three kinds nothing but their bodies does, as with parameters that
have no text. In the very last one a type has the first of its parts as an argument, as `Page (Text 20) 10` can have a `Text 20` and also a `Text 10` in it. -/
def name (T : Types) (place : Nat) (ty : Part → Ty) (i : Nat) : String × List Ty × Option String :=
  let one : Ty := .where (fun _ => toString i) (fun _ => false) (.prim .nat)
  match T.naming with
  | 0 => (s!"T{i}", [], none)
  | 1 => (s!"T{place}", [], some (toString i))
  | 2 => ("T", [one], none)
  | 3 => ("T", [.opt one], none)
  | 4 => ("T", [.vec one], none)
  | 5 => ("T", [.record [(.name "a", one)]], none)
  | 6 => ("T", [.record [(.name "a", .withDefault (fun _ => some ⟨#[i.toUInt8]⟩) (.prim .nat8))]], none)
  | 7 => ("T", [.where (fun _ => toString (i / 2)) (fun _ => i % 2 == 0) (.prim .null)], none)
  | 8 => (s!"T{place}", [], some "")
  | 9 => (s!"T{place}", [(i % 2).repeat .vec (.prim .nat)], some (toString (i % 3)))
  | _ => (s!"T{place}", (T.nodes[i]!.parts.take 1).filterMap fun t => match t.type with
      | .ref _ => if (T.needed [t]).contains i then none else some (ty t)
      | .primitive _ => none, some "")

/-- The type of a part. Those that are `marked` are only names in it. -/
partial def ty (T : Types) (t : Part) (blocks : Array (List Nat) := T.blocks) (marked : List Nat := []) : Ty :=
  let body (i : Nat) (marked : List Nat) : Ty :=
    let ty (t : Part) := T.ty t blocks marked
    match T.nodes[i]! with
    | .opt t => .opt (ty t)
    | .vec t => .vec (ty t)
    | .record fs => .record (fs.map fun (name, t) => (.name name, ty t))
    | .variant fs => .variant (fs.map fun (name, t) => (.name name, ty t))
  let type : Ty := match t.type with
    | .primitive p => .prim p
    | .ref i =>
      let block := blocks[i]!
      let (name, arguments, values) := T.name (block.idxOf i) (T.ty · blocks marked) i
      if marked.contains i then .named name [] none fun _ => default
      else .named name arguments (values.map fun text => (fun _ => text, fun _ => block.map (body · block))) fun _ => body i []
  let type := t.conditions.foldr (fun (condition, null) type => .where (fun _ => condition) (fun _ => null) type) type
  match t.default with
  | some value => .withDefault (fun _ => some (T.encode t.type value)) type
  | none => type

def schema (T : Types) : Schema := .of (T.ty T.root)

/-- The type as a program has it, for the values themselves. -/
@[reducible] def candidType (T : Types) : CandidType Value where
  type := T.ty T.root
  encode v bytes := bytes ++ T.encode T.root.type v
  decode input _ _ pos _ := match T.decode T.root.type (input.bytes.extract pos input.bytes.size) with
    | some v => .ok v input.bytes.size 0
    | none => .error { position := pos, rejection := .unreachable, message := "the value has another type" }

def opt? (T : Types) (t : Part) : Option Part := match t.type with
  | .ref i => match T.nodes[i]! with
    | .opt t => some t
    | _ => none
  | _ => none

end Types

def isNothing (t : Part) : Bool := t.type matches .primitive .null | .primitive .reserved | .primitive .empty

/-- Is there a node in this part of the type that needs itself? -/
def containsItself (T : Types) (t : Part) : Bool := (T.needed [t]).any fun i => (T.needed T.nodes[i]!.parts).contains i

/-- What is in all the options around a value. -/
partial def Types.withoutOptions (T : Types) (t : Part) (v : Value) : Part × Value := match T.opt? t, v with
  | some t, .opt v => T.withoutOptions t v
  | _, _ => (t, v)

/-- How many records, arrays and alternatives of a value of the type `t` lie in one another, or `none` if there is none. The record of an alternative belongs
to that, also if it is in an option. Options do not count, nor arrays without elements, nor what does not contain itself, nor an alternative at the end:
that is 0. -/
partial def levels? (T : Types) (t : Part) (v : Value) : Option Nat :=
  let most (ns : List (Option Nat)) : Option Nat := (ns.filterMap id).max?
  let fields (fs : List (String × Part)) (vs : List (FieldId × Value)) : Option Nat :=
    most (fs.map fun (name, t) => (vs.lookup (hashFieldName name)).bind (levels? T t))
  match t.type with
  | .primitive _ => none
  | .ref i => if !containsItself T t then none else match T.nodes[i]!, v with
    | .opt t, .opt v => levels? T t v
    | .vec t, .vec (v :: vs) => some (1 + (most ((v :: vs).map (levels? T t))).getD 0)
    | .record fs, .record vs => some (1 + (fields fs vs).getD 0)
    | .variant fs, .variant id v =>
      let inner := (fs.find? (hashFieldName ·.1 == id)).bind fun (_, t) =>
        let (t, v) := T.withoutOptions t v
        match t.type, v with
        | .ref j, .record vs => if let .record fs := T.nodes[j]! then fields fs vs else none
        | _, _ => levels? T t v
      some (inner.elim 0 (1 + ·))
    | _, _ => none

/-! ## What a change means, said once more -/

/-- What a field is if it is missing. -/
def missing? (B : Types) (t : Part) : Option Value :=
  if t.default.isSome then t.default
  else if t.conditions.all (·.2) && (t.type matches .primitive .null | .primitive .reserved || (B.opt? t).isSome) then some .null
  else none

/-- What becomes of a value of the type `s` when `t` takes its place. -/
partial def convert (A B : Types) (s t : Part) (v : Value) : Option Value := match s.type, t.type with
  | _, .primitive .reserved => some .null
  | .primitive .nat, .primitive .int => match v with
    | .nat n => some (.int n)
    | _ => none
  | .primitive p, .primitive q => if p == q then some v else if isNothing s && q == .null then some .null else none
  | .ref i, .primitive .null => if let .record fs := A.nodes[i]! then if fs.all (isNothing ·.2) then some .null else none else none
  | _, .primitive _ => none
  | _, .ref j => match A.opt? s, B.opt? t with
    | some s', some t' => match v with
      | .opt v => (convert A B s' t' v).map .opt
      | _ => some .null
    | none, some t' => if isNothing s then some .null else (convert A B s t' v).map .opt
    | _, none => match s.type, B.nodes[j]!, v with
      | .ref i, u, v => match A.nodes[i]!, u, v with
        | .vec s, .vec t, .vec vs => (vs.mapM (convert A B s t)).map .vec
        | .record fs, .record gs, .record vs => do
          let ws ← gs.mapM fun (name, t) => do
            let id := hashFieldName name
            match fs.lookup name, vs.lookup id with
            | some s, some v => if isNothing s && s.type != t.type then return (id, ← missing? B t) else return (id, ← convert A B s t v)
            | _, _ => return (id, ← missing? B t)
          return .record (_root_.Candid.sortById ws)
        | .variant fs, .variant gs, .variant id v => do
          let (name, s) ← fs.find? (hashFieldName ·.1 == id)
          return .variant id (← convert A B s (← gs.lookup name) v)
        | _, _, _ => none
      | _, .record gs, _ => if !isNothing s then none else do
        return .record (_root_.Candid.sortById (← gs.mapM fun (name, t) => return (hashFieldName name, ← missing? B t)))
      | _, _, _ => none

/-- Does something of a value get lost, so that two different ones can become the same one? -/
partial def forgets (A B : Types) (s t : Part) (seen : List (Nat × Nat) := []) : Bool := match s.type, t.type with
  | _, .primitive .reserved => !isNothing s
  | .ref i, .ref j => !seen.contains (i, j) &&
    let forgets (s t : Part) : Bool := forgets A B s t ((i, j) :: seen)
    let members (fs gs : List (String × Part)) : Bool := fs.any fun (name, s) => (gs.lookup name).any (forgets s)
    match A.nodes[i]!, B.nodes[j]! with
    | .opt s, .opt t | .vec s, .vec t => forgets s t
    | .record fs, .record gs | .variant fs, .variant gs => members fs gs
    | _, .opt t => forgets s t
    | _, _ => false
  -- What becomes an option is one only once. There is a type that is nothing but an option of itself.
  | _, .ref j => match B.nodes[j]! with
    | .opt t => (B.opt? t).isNone && forgets A B s t seen
    | _ => false
  | _, _ => false

/-- Is it an array whose elements are different ones? For something else these words mean nothing. -/
def isSet (B : Types) (t : Part) : Bool := t.conditions.any (·.1 == "no element twice") && match t.type with
  | .ref j => (B.nodes[j]! matches .vec _)
  | _ => false

/-- May `t` take the place of `s`, whatever values there are? Fields with the names `givenUp` can be missing, and with `hadDefaults` a new field needs no
default value. Pairs of types that are being compared already are in `seen`. -/
partial def accepts (A B : Types) (s t : Part) (givenUp : List String := []) (hadDefaults : Bool := false) (seen : List (Nat × Nat) := []) : Bool :=
  if s.type matches .primitive .empty then true else
  let becomesOption := (B.opt? t).isSome && (A.opt? s).isNone
  let had := if becomesOption then [] else s.conditions.map (·.1)
  t.conditions.all (had.contains ·.1) && match s.type, t.type with
  | _, .primitive .reserved => true
  | .primitive p, .primitive q => p == q || (p == .nat && q == .int) || isNothing s && q == .null
  | .ref i, .primitive .null => if let .record fs := A.nodes[i]! then fs.all fun (name, t) => isNothing t || givenUp.contains name else false
  | _, .primitive _ => false
  | _, .ref j => match B.opt? t, A.opt? s with
    | some t', none => isNothing s || (!isNothing t' && (B.opt? t').isNone && accepts A B s t' givenUp hadDefaults seen)
    | _, _ => match s.type with
      | .primitive _ => if let .record gs := B.nodes[j]! then isNothing s && gs.all (canBeNew ·.2) else false
      -- The elements of a set have to stay different. This is asked at each place, and not only once for the two types.
      | .ref i => !(isSet B t && forgets A B s t) && (seen.contains (i, j) || (
        let accepts (s t : Part) : Bool := accepts A B s t givenUp hadDefaults ((i, j) :: seen)
        match A.nodes[i]!, B.nodes[j]! with
        | .opt s, .opt t => ((B.opt? t).isNone || (A.opt? s).isSome) && accepts s t
        | .vec s, .vec t => accepts s t
        | .record fs, .record gs =>
          (fs.all fun (name, s) => match gs.lookup name with
            | some t => if isNothing s && s.type != t.type then canBeNew t else accepts s t
            | none => isNothing s || givenUp.contains name) &&
          gs.all fun (name, t) => (fs.lookup name).isSome || canBeNew t
        | .variant fs, .variant gs =>
          (fs.all fun (name, s) => match gs.lookup name with
            | some t => accepts s t
            | none => s.type == .primitive .empty)
        | _, _ => false))
where canBeNew (t : Part) : Bool := hadDefaults || (missing? B t).isSome
/-- Is it the same type? The order of members and conditions makes no difference, and none whether a type that occurs twice is one node or two.
Pairs of nodes that are being compared already are in `seen`. -/
partial def isSame (A B : Types) (s t : Part) (seen : List (Nat × Nat) := []) : Bool :=
  let within (xs ys : List (String × Bool)) : Bool := xs.all fun (x, _) => ys.any (·.1 == x)
  within s.conditions t.conditions && within t.conditions s.conditions && match s.type, t.type with
  | .primitive p, .primitive q => p == q
  | .ref i, .ref j => seen.contains (i, j) || (
    let isSame (s t : Part) : Bool := isSame A B s t ((i, j) :: seen)
    let members (fs gs : List (String × Part)) (check : Part → Part → Bool) : Bool :=
      fs.length == gs.length && fs.all fun (name, s) => (gs.lookup name).any fun t => isSame s t && check s t
    match A.nodes[i]!, B.nodes[j]! with
    | .opt s, .opt t | .vec s, .vec t => isSame s t
    | .record fs, .record gs => members fs gs fun s t => (missing? A s).map (A.encode s.type) == (missing? B t).map (B.encode t.type)
    | .variant fs, .variant gs => members fs gs fun _ _ => true
    | _, _ => false)
  | _, _ => false

/-! ## Random types and changes -/

def names : Array String := #["a", "b", "c", "d", "e", "owner", "balance"]
def conditions : Array String := #["n > 0", "x is even", "text.length < 20", "no element twice"]

def anyPart (size : Nat) : Gen Part := do
  let type ← if size > 0 && (← once 2) then pure (.ref (← below size)) else
    pure (.primitive (← pick #[.nat, .nat, .int, .text, .bool, .nat8, .nat64, .null, .reserved, .principal, .float64, .empty]))
  return { type, conditions := ← if ← once 6 then pure [(← pick conditions, ← once 2)] else pure [] }

def anyMembers (size : Nat) : Gen (List (String × Part)) := do
  let chosen := (← times (← below 5) (pick names)).eraseDups
  chosen.mapM fun name => return (name, ← anyPart size)

def anyNode (size : Nat) : Gen Node := do match ← below 6 with
  | 0 => return .opt (← anyPart size)
  | 1 => return .vec (← anyPart size)
  | 2 | 3 | 4 => return .record (← anyMembers size)
  | _ => return .variant (← anyMembers size)

/-- Gives the fields that a function chooses another default value. -/
def withDefaults (T : Types) (chosen : TypeTable → Part → Gen Bool) : Gen Types := do
  let some table := T.raw.check | return T
  let nodes ← T.nodes.mapM fun
    | .record fs => do
      let fs ← fs.mapM fun (name, t) => do
        unless ← chosen table t do return (name, t)
        return (name, { t with default := ← anyValue table 3 t.type })
      return .record fs
    | node => pure node
  return { T with nodes }

/-- After a change, the default values of which some have an earlier type: these are others then. -/
def repaired (T : Types) : Gen Types := withDefaults T fun table t => return t.default.any fun value => (_root_.Candid.encode table [t.type] [value]).isNone

def anyTypes : Gen Types := do
  let size := 1 + (← below 4)
  let T : Types := { nodes := (← times size (anyNode size)).toArray, root := { type := .ref 0 }, naming := ← below 11 }
  withDefaults T fun _ _ => once 5

/-- Another type at one place. Mostly one that keeps the values. -/
def changePart (T : Types) (t : Part) : Gen (Types × Part) := do
  match ← below 16 with
  | 0 => return (T, { t with type := .primitive .reserved, default := none })
  | 1 => return (T, { t with conditions := t.conditions.drop (1 + (← below 2)) })
  | 2 => return (T, { t with conditions := t.conditions.insertIdx (← below (t.conditions.length + 1)) (← pick conditions, ← once 2) })
  | 3 => return (T, ← anyPart T.nodes.size)
  | 4 | 5 | 6 | 7 =>
    if (T.opt? t).isSome then return (T, t)
    if isNothing t then
      -- A structure whose fields can be missing, as the arguments of a case that had none.
      let (a, b) := (("a", { type := .primitive .null }), ("b", { type := .ref (T.nodes.size + 1) }))
      let fields ← pick #[[], [a], [b], [b, a]]
      return ({ T with nodes := T.nodes ++ #[.record fields, .opt { type := .primitive .nat }] }, { type := .ref T.nodes.size, conditions := t.conditions })
    -- The other way round, if nothing is left of the fields.
    if let .ref i := t.type then if let .record fs := T.nodes[i]! then if fs.all (isNothing ·.2) then
      return (T, { t with type := .primitive .null, default := none })
    -- An option around it. A condition on that is another one, also with the same text.
    let inner := { t with default := none }
    return ({ T with nodes := T.nodes.push (.opt inner) }, { type := .ref T.nodes.size, conditions := if ← once 8 then t.conditions else [] })
  | _ => return (T, if t.type == .primitive .nat then { t with type := .primitive .int, default := none } else t)

/-- Changes one member of a record or a variant. -/
def changeMember (T : Types) (members : List (String × Part)) : Gen (Types × List (String × Part)) := do
  let i ← below members.length
  let some (_, t) := members[i]? | return (T, members)
  let (T, t) ← changePart T t
  return (T, members.modify i fun (name, _) => (name, t))

/-- The type in the next version. -/
def change (T : Types) : Gen Types := do
  let i ← below (T.nodes.size + 1)
  if i == T.nodes.size then
    let (T, root) ← changePart T T.root
    return { T with root }
  let set (T : Types) (node : Node) : Types := { T with nodes := T.nodes.set! i node }
  match T.nodes[i]! with
  | .opt t => let (T, t) ← changePart T t; return set T (.opt t)
  | .vec t => let (T, t) ← changePart T t; return set T (.vec t)
  | .record fs =>
    match ← below 8 with
    | 0 | 1 | 2 | 3 =>
      -- A new field. Mostly it can be missing.
      let some name := names.find? fun name => (fs.lookup name).isNone | return T
      let t ← anyPart T.nodes.size
      let T := set T (.record (fs.insertIdx (← below (fs.length + 1)) (name, t)))
      if ← once 4 then return T
      -- Without another change, or the values of all others would be drawn anew.
      let some table := T.raw.check | return T
      let default ← anyValue table 3 t.type
      return set T (match T.nodes[i]! with
        | .record fs => .record (fs.map fun (n, t) => (n, if n == name then { t with default } else t))
        | node => node)
    | 4 | 5 =>
      -- Fields that are not needed any more.
      if ← once 10 then return set T (.record (fs.drop 1)) else return set T (.record (fs.filter (!isNothing ·.2)))
    | _ => let (T, fs) ← changeMember T fs; return set T (.record fs)
  | .variant fs =>
    match ← below 6 with
    | 0 | 1 | 2 =>
      let some name := names.find? fun name => (fs.lookup name).isNone | return T
      return set T (.variant (fs.insertIdx (← below (fs.length + 1)) (name, ← anyPart T.nodes.size)))
    | 3 => if ← once 5 then return set T (.variant (fs.drop 1)) else return T
    | _ => let (T, fs) ← changeMember T fs; return set T (.variant fs)

/-- Puts a list in another order. -/
def shuffled (xs : List α) : Gen (List α) := do
  let mut ys := []
  for x in xs do ys := ys.insertIdx (← below (ys.length + 1)) x
  return ys

/-- The same type, put in another way: the nodes have other numbers, one of them is there twice, and members and conditions are in another order. -/
def turned (T : Types) : Gen Types := do
  let needed := T.needed [T.root, { type := .ref 0 }]
  let twin ← pick needed.toArray
  -- `none` is the second one of the twins.
  let places ← shuffled (none :: needed.map some)
  let part (t : Part) : Gen Part := do
    let conditions ← shuffled t.conditions
    let .ref i := t.type | return { t with conditions }
    let place := places.idxOf (if i == twin && (← once 2) then none else some i)
    return { t with conditions, type := .ref place }
  let members (fs : List (String × Part)) : Gen (List (String × Part)) := do shuffled (← fs.mapM fun (name, t) => return (name, ← part t))
  let nodes ← places.mapM fun place => match T.nodes[place.getD twin]! with
    | .opt t => .opt <$> part t
    | .vec t => .vec <$> part t
    | .record fs => .record <$> members fs
    | .variant fs => .variant <$> members fs
  return { T with nodes := nodes.toArray, root := ← part T.root }

/-- A few types with fields that come and go. In histories with these, the same types come back all the time, and there are so few of them that nearly
everything happens that can. The number says where the fields are: in the value itself, or in one that is a part of it. -/
def small (place : Nat) : Array Types :=
  let nat : Part := { type := .primitive .nat }
  let ref (i : Nat) : Part := { type := .ref i }
  let types := #[[], [("b", ref 1)], [("b", { type := .primitive .reserved })], [("b", ref 1), ("c", { type := .primitive .reserved })],
    [("b", { type := .primitive .reserved }), ("c", ref 1)]].map (nat, ·)
  -- One that is the second one of these but for a default value.
  types.push ({ nat with default := some (.nat 5) }, [("b", ref 1)]) |>.map fun (nat, fields) =>
    let inner : Node := .record (("a", nat) :: fields)
    let (nodes, root) : Array Node × Nat := match place with
      | 0 => (#[inner, .opt nat], 0)
      | 1 => (#[inner, .opt nat, .opt (ref 0)], 2)
      | 2 => (#[inner, .opt nat, .vec (ref 0)], 2)
      | 3 => (#[inner, .opt nat, .record [("d", ref 0)]], 2)
      | 4 => (#[inner, .opt nat, .variant [("d", ref 0), ("e", nat)]], 2)
      | 5 => (#[inner, .opt nat, .vec (ref 0), .opt (ref 2)], 3)
      -- A type that contains itself.
      | _ => (#[.record (("a", nat) :: ("next", ref 2) :: fields), .opt nat, .opt (ref 0)], 0)
    { nodes, root := ref root }
/-- How many numbers `small` knows. -/
def places : Nat := 7

/-! ## Histories -/

/-- A version of a canister: the type of its values, and the types of its clauses with what they make of an old value. -/
structure Version where
  types : Types
  clauses : List (Types × (Value → Value)) := []
  /-- Which program it is. The same one can come back. -/
  program : Nat := 0
  deriving Inhabited

def areSame (A B : Types) : Bool := isSame A B A.root B.root

def Version.hasClauseFor (v : Version) (types : Types) : Bool := v.clauses.any (areSame ·.1 types)

/-- What a version has read of an entry. -/
structure Reading where
  value : Value
  /-- If this was made by a clause, the number of the first version that the entry had the type of the clause in. -/
  clause : Option Nat := none
  deriving Inhabited

/-- An entry of a structure. -/
structure Entry where
  /-- The number of the version that wrote it. -/
  version : Nat
  bytes : ByteArray
  /-- What that version and each one since then has read. In a heap, there would be the last one of these. -/
  readings : Array Reading
  deriving Inhabited

/-- Do values get the type of version `m` once more, after they have had another one? -/
def comesBack (versions : Array Version) (m : Nat) : Bool :=
  let same (v : Version) := areSame v.types versions[m]!.types
  ((versions.toList.drop m).dropWhile same).any same

/-- Values of the type `A` have become ones of the type `B`, by steps that are allowed. Have they lost something that the type `C` has a place for? This goes
to all places that a value of the type `A` has, and looks at what the three types have there. -/
def loses (A B C : Types) : Bool := Id.run do
  let within (T : Types) (t : Part) : Part := (T.opt? t).getD t
  let node? (T : Types) (t? : Option Part) : Option Node := t?.bind fun t => match t.type with
    | .ref i => T.nodes[i]!
    | .primitive _ => none
  let mut places : Array (Part × Option Part × Option Part) := #[(A.root, B.root, C.root)]
  let mut next := 0
  while next < places.size do
    let (s, t?, u?) := places[next]!
    next := next + 1
    -- An option can have come later.
    let (t', u') := if (A.opt? s).isSome then (t?, u?) else (t?.map (within B), u?.map (within C))
    let isGone (t? : Option Part) : Bool := t?.all (·.type == .primitive .reserved)
    if isNothing s || isGone u' then continue
    if isGone t' then return true
    let more : List (Part × Option Part × Option Part) := match node? A s with
      | some (.opt s) => [(s, t'.map (within B), u'.map (within C))]
      | some (.vec s) => match node? B t', node? C u' with
        | some (.vec t), some (.vec u) => [(s, t, u)]
        | _, _ => []
      | some (.record fs) => match node? B t', node? C u' with
        | some (.record gs), some (.record hs) => fs.map fun (name, s) => (s, gs.lookup name, hs.lookup name)
        | _, _ => []
      | some (.variant fs) => match node? B t', node? C u' with
        | some (.variant gs), some (.variant hs) => fs.map fun (name, s) => (s, gs.lookup name, hs.lookup name)
        | _, _ => []
      | _ => []
    for (s, t?, u?) in more do
      unless places.any fun (s', t?', u?') => s'.type == s.type && t?'.map (·.type) == t?.map (·.type) && u?'.map (·.type) == u?.map (·.type) do
        places := places.push (s, t?, u?)
  return false

/-- The names of the fields that are `Reserved`. -/
def Types.reserved (T : Types) : List String := (T.needed [T.root]).flatMap fun i => match T.nodes[i]! with
  | .record fields => (fields.filter (·.2.type == .primitive .reserved)).map (·.1)
  | _ => []

/-- The types of values do not say what these mean. Can those of the last one of the versions mean something else than those of the type `types`? This tries
everything that is possible, if each type means one of two things, such as dollars and cents. If a version with a new type means something else than the
one before it, it has a clause for the type of that one, or for one that surely means the same. -/
def canMeanOther (versions : List Version) (types : Types) : Bool := Id.run do
  let mut known : Array Types := #[]
  -- Each of these says for all known types which of the two things they mean, in the bits of a number.
  let mut possible : List Nat := [0]
  let withOne (possible : List Nat) (n : Nat) : List Nat := possible ++ possible.map (· + 2 ^ n)
  let mut last := 0
  -- Versions with the same type count as one that has all of their clauses.
  for run in versions.splitBy fun v w => areSame v.types w.types do
    let clauses := run.flatMap (·.clauses.map (·.1))
    let (types, n, before) := ((run.headD default).types, known.size, last)
    if let some i := known.findIdx? (areSame types) then last := i else
      let isConverted := clauses.any fun c => (known.findIdx? (areSame c)).any fun i => possible.all fun μ => μ.testBit i == μ.testBit before
      known := known.push types
      possible := withOne possible n
      unless n == 0 || isConverted do possible := possible.filter fun μ => μ.testBit n == μ.testBit before
      last := n
    for c in clauses do unless known.any (areSame c) do
      possible := withOne possible known.size
      known := known.push c
  let some i := known.findIdx? (areSame types) | return false
  return possible.any fun μ => μ.testBit i != μ.testBit last

/-- Does the last one of the versions know of one that came after version `m`, which had the same type? Then it has a clause that no version with this type
had up to then. Otherwise it can be version `m` once more. -/
def knows (versions : Array Version) (m : Nat) : Bool :=
  let new := versions.back!
  new.clauses.any fun (types, _) => (versions.extract (m + 1) (versions.size - 1)).any (areSame types ·.types) &&
    !(versions.extract 0 (m + 1)).any fun v => areSame v.types new.types && v.hasClauseFor types

/-- Do these two types have the same fields? -/
def haveSameFields (A B : Types) : Bool := match A.schema.read, B.schema.read with
  | .ok known, .ok other => (known.differences? other).isSome
  | _, _ => false

/-- What the last one of the versions has to read of each entry, or `none` if it must not start as long as there is that entry. -/
def expected (versions : Array Version) (entries : Array Entry) : Array (Option Reading) :=
  let canMeanOther := canMeanOther (versions.toList.take (versions.size - 1)) versions.back!.types
  let new := versions.back!
  let last := versions.size - 2
  -- For the versions `m` and `m + n + 1`, whether the second one has given something up that the first one had, and that there is a place for now.
  let gaveUp := (Array.range (last + 1)).map fun m => (versions.extract (m + 1) (last + 1)).map (loses versions[m]!.types ·.types new.types)
  let read (entry : Entry) : Option Reading := do
    -- The first type of the entry for which there is a clause now.
    let clause? := ((List.range (last + 1)).drop entry.version).findSome? fun m => do
      let (_, convert) ← new.clauses.find? fun (types, _) => areSame types versions[m]!.types
      return (m, convert)
    -- If a version had the type again, and a clause for one in between, nobody knows for which entries the clause is.
    if let some (m, _) := clause? then
      for n in [m + 1:last + 1] do if areSame versions[n]!.types versions[m]!.types then
        guard (!(versions.extract (m + 1) n).any (versions[n]!.hasClauseFor ·.types))
    let onTheWay := (List.range (clause?.elim (last + 1) (·.1))).drop entry.version
    for m in onTheWay do
      -- Has the entry had the new type, and another one since? Then the new version knows of the others, or it has no clause for any of them.
      if m < last && areSame versions[m]!.types new.types && !areSame versions[m + 1]!.types new.types then
        guard (knows versions m || !(versions.extract (m + 1) (last + 1)).any (new.hasClauseFor ·.types))
      -- Up to where the clause takes it, nothing has been given up that there is a place for now.
      guard (!(gaveUp[m]!.extract 0 (clause?.elim last (·.1) - m)).contains true)
    -- For each type that it had on the way and that has no clause: the new version can have clauses for others, which no version with that type had.
    for m in onTheWay do
      let types := versions[m]!.types
      unless areSame types new.types || new.hasClauseFor types do
        let (before, after) := (versions.toList.take (last + 1)).splitAt m
        let itself := before.reverse.takeWhile (areSame types ·.types) ++ after.takeWhile (areSame types ·.types)
        let since := after.dropWhile (areSame types ·.types)
        let isLast := since.all (areSame new.types ·.types)
        let next := (since.head?.getD new).types
        for (other, _) in new.clauses do unless itself.any (·.hasClauseFor other) do
          -- If this canister never had a version with that type, one can have been left out: between this type and the next one, or before the program.
          let isLeftOut := !versions.any (areSame other ·.types)
          let couldBecome := accepts types other types.root other.root next.reserved (hadDefaults := isLeftOut)
          let couldComeBetween := isLast || isLeftOut && !haveSameFields other next && accepts other next other.root next.root
          -- Then the clause would be for this entry as well.
          guard (!(couldBecome && couldComeBetween))
          -- And one that is almost right is no use to anybody, if it is not for other entries.
          guard (!(haveSameFields types other && (isLast || isLeftOut)))
    -- What clauses of other versions have made of it, the new one does not know.
    let earlier := entry.readings.toList.filterMap (·.clause)
    if let some (m, convert) := clause? then
      guard (earlier.all (m ≤ ·))
      return { value := convert entry.readings[m - entry.version]!.value, clause := some m }
    guard earlier.isEmpty
    let (old, value) := (versions[last]!.types, entry.readings.back!.value)
    if areSame old new.types then return { value }
    guard (accepts old new.types old.root new.types.root && !canMeanOther)
    return { value := ← convert old new.types old.root new.types.root value }
  entries.map read

/-- Is the last one of the versions an earlier one that comes back? It can be one if none of the entries is from a version since then, and if it does not
know of these. Then the number of the earlier one. -/
def backTo? (versions : Array Version) (entries : Array Entry) : Option Nat := do
  let past := versions.size - 1
  let m ← (List.range past).reverse.find? fun m => areSame versions[m]!.types versions.back!.types
  guard (m + 1 < past && !entries.any (·.version > m) && !knows versions m)
  return m

/-- What the reasons say if an earlier version is what makes values unreadable. -/
def reasons : List (String × String) := [
  ("needsClause", "an earlier version had a clause"), ("unclear", "they have become others since then"),
  ("older", "which had their type again"),
  ("dropped", "values have their type again. So it is not clear whether"), ("there again", "there is a place for it again"),
  ("meansOther", "they can mean something else than the values of this one"),
  ("skipped", "if a version with that type had been in between"), ("almost", "has a type with the same fields")]

/-- Another type, for which the values of this one need no clause: with one more field, or an `Option` of it. -/
def another? (T : Types) : Option Types :=
  match (T.needed [T.root]).find? (T.nodes[·]! matches .record _) with
  | some i =>
    let field : String × Part := ("inBetween", { type := .primitive .reserved })
    some { T with nodes := T.nodes.modify i fun | .record fields => .record (field :: fields) | node => node }
  | none => if isNothing T.root || (T.opt? T.root).isSome then none else
    some { T with nodes := T.nodes.push (.opt T.root), root := { type := .ref T.nodes.size } }

/-- All ways to leave some of them out. -/
def sublists : List α → List (List α)
  | [] => [[]]
  | a :: as => let others := sublists as; others.map (a :: ·) ++ others

structure Tally where
  versions : Nat := 0
  refused : Nat := 0
  /-- How many of them for each one of the `reasons`. -/
  because : List (String × Nat) := reasons.map fun (name, _) => (name, 0)
  /-- Those of them that say that a clause is not enough, because other values have the type of the program. -/
  notByClause : Nat := 0
  /-- Those of them that ask for a version in between, which writes all values again. -/
  inBetween : Nat := 0
  /-- Entries that versions have read. -/
  reads : Nat := 0
  /-- Those that had an older type, those of them that a clause was for, and those that had gone through more than one change. -/
  old : Nat := 0
  byClause : Nat := 0
  far : Nat := 0
  /-- Those whose type has come back after another one. -/
  cameBack : Nat := 0
  /-- Versions that were earlier ones again, those of all versions whose program had been there before, and the entries from that time. -/
  back : Nat := 0
  again : Nat := 0
  readAgain : Nat := 0
  /-- Versions that had to look which values there are. -/
  looked : Nat := 0
  deriving Repr

/-- As the directory does it: it only looks which values there are if this makes a difference. The second part of the answer says if it did. -/
def openAs (α : Type) [CandidType α] (generations : Array Generation) (former : List (Former α) := []) (used : Array Bool := #[]) :
    Except String (Stored.Opened α × Bool) := do
  let checked (opened : Stored.Opened α) (hasLooked : Bool) : Except String (Stored.Opened α × Bool) := do
    unless opened.stored.isFirst == opened.generations.back?.any (·.empty) do throw "a first value would not be noted"
    return (opened, hasLooked)
  if let some opened ← Stored.open generations former then return ← checked opened false
  if let some opened ← Stored.open generations former (some used) then return ← checked opened true
  throw "it is not enough to know which values there are"

/-- What the directory has after a value was written. -/
def noted (generations : Array Generation) : Array Generation := generations.modify (generations.size - 1) ({ · with empty := false })

/-- Clauses for a program whose values have the type `types`, for some of the types that there have been, or of the `small` ones, if the history only has
such types: each one has one once in `rare` programs. What a clause makes of an old value is one of up to three values. Now and then there is one for a type
that these values never had. -/
def anyClauses (types : Types) (table : TypeTable) (versions : Array Version) (small? : Option (Array Types)) (rare : Nat) :
    Gen (List (Types × (Value → Value))) := do
  let converted := (← times 3 (anyValue table 4 types.root.type)).filterMap id
  if converted.isEmpty then return []
  let mut olds : List Types := []
  if let some small := small? then for T in small do if ← once rare then olds := T :: olds
  for v in versions, m in [0:versions.size] do
    if ← once (if comesBack versions m then 2 else if m + 1 == versions.size then rare else 2 * rare) then olds := v.types :: olds
  if small?.isNone && (← once 8) then
    let other ← repaired (← change (← pick (versions.map (·.types) |>.push types)))
    unless other.raw.check.isNone do olds := other :: olds
  let mut clauses := []
  for old in olds do unless areSame old types || clauses.any (areSame ·.1 old) do
    clauses := (← turned old, fun v => converted[(hash (toString (repr (canonical v)))).toNat % converted.length]!) :: clauses
  return clauses

/-- One history: `length` versions, and values that come and go between them. -/
def history (length : Nat) (tally : Tally) : StateT StdGen (Except String) Tally := do
  let draw {α : Type} (x : Gen α) : StateT StdGen (Except String) α := fun g => .ok (x.run g)
  let mut tally := tally
  -- Those that count: if a version has gone back to an earlier one, those in between do not.
  let mut versions : Array Version := #[]
  -- All programs that there ever were.
  let mut programs : Array Version := #[]
  let mut generations : Array Generation := #[]
  let mut entries : Array Entry := #[]
  -- All that were ever written, but not those of a generation that turned out to have none any more when a version had to look for them.
  let mut written : Array Entry := #[]
  -- In some histories, versions after the first one write little or nothing, and are likely to be undone.
  let news ← draw (pick #[1, 2, 4])
  let small? : Option (Array Types) ← draw do if ← once 2 then return none else return some (small (← below places))
  let rare ← draw (pick #[3, 6, 50])
  for i in [0:length] do
    -- The next version. Sometimes it is an earlier program again, or one with the same type or the same clauses.
    let next ← if !programs.isEmpty && (← draw (once (2 + news))) then draw (pick programs) else do
      let mut types ← match small?, versions.back? with
        | some small, _ => draw (pick small)
        | none, none => draw anyTypes
        | none, some last =>
          if ← draw (once (2 + news)) then pure versions[← draw (below versions.size)]!.types else
            let mut types := last.types
            for _ in [0:← draw (below 3)] do types ← draw (do repaired (← change types))
            if ← draw (once 6) then types ← draw (withDefaults types fun _ _ => once 3)
            pure types
      if ← draw (once 3) then types ← draw (turned types)
      let some table := types.raw.check | continue
      pure { types, clauses := ← draw (anyClauses types table versions small? rare), program := programs.size }
    let { types, clauses, .. } := next
    let some table := types.raw.check | continue
    if next.program == programs.size then programs := programs.push next
    tally := { tally with versions := tally.versions + 1 }
    -- If it is an earlier version that comes back, those in between are forgotten.
    let start (entries : Array Entry) : Array Version × Array Entry := match backTo? (versions.push next) entries with
      | some m => ((versions.extract 0 (m + 1)).push next, entries.map fun entry => { entry with readings := entry.readings.extract 0 (m + 1 - entry.version) })
      | none => (versions.push next, entries)
    let reads (entries : Array Entry) : Bool := let (versions, entries) := start entries; (expected versions entries).all (·.isSome)
    -- Nobody has to look which values there are if the version can start, whatever is left of those that were written.
    let looks := !reads written
    let maybe := if looks then written.filter fun old => entries.any (Stored.generationOf ·.bytes == Stored.generationOf old.bytes) else written
    let (all, maybe) := start maybe
    let isBack : Bool := all.size ≤ versions.size
    let found := entries.map fun entry => { entry with readings := entry.readings.extract 0 (all.size - 1 - entry.version) }
    let context : String := s!"{repr (all.toList.map (·.types))}, clauses for {repr (all.toList.map (·.clauses.map (·.1)))}"
    let ofWritten := expected all maybe
    let expected := expected all found
    -- What the library says.
    let former : List (Former Value) := clauses.map fun (types, convert) => { Old := Value, type := types.candidType, convert }
    let _ := types.candidType
    if let some (_, problem) := Stored.problem? former then throw s!"a clause is refused: {problem}"
    let used := generations.mapIdx fun i _ => entries.any fun entry => Stored.generationOf entry.bytes == some i
    -- Has the program run before, as a version that has not been forgotten?
    let ran? := (List.range versions.size).reverse.find? (versions[·]!.program == next.program)
    match openAs Value generations former used with
    | .error why =>
      if expected.all (·.isSome) then throw s!"a version is refused: {why}\n{context}"
      if let some m := ran? then
        unless entries.any (·.version > m) || (versions.extract (m + 1)).any (areSame ·.types types) do
          throw s!"an earlier version is refused, though nothing is left of what others have written: {why}\n{context}"
      let because := (tally.because.zip reasons).map fun ((name, n), _, words) => (name, n + (why.contains words).toNat)
      let othersHaveIt := "Other values have the type that values have now"
      let asksForAnother := "let a version in between do so"
      tally := { tally with
        refused := tally.refused + 1, because, notByClause := tally.notByClause + (why.contains othersHaveIt).toNat
        inBetween := tally.inBetween + (why.contains asksForAnother).toNat }
      let advice : List String := [
        "A clause `from (old : T) => …` after", "ake the type another one", "let it write all of them again first", "It has to be the type that they had"]
      unless advice.any fun words => why.contains words do throw s!"it does not say what helps: {why}\n{context}"
      -- Does it help to do what it says? Then there is a program that starts, with clauses for some more types.
      let clausesFor (types : List Types) : List (Former Value) := types.map fun T => { Old := Value, type := T.candidType, convert := id }
      let past := (versions.toList.map (·.types)).foldl (init := []) fun past T => if past.any (areSame T) then past else T :: past
      let others := past.filter fun T => !areSame T types && !next.hasClauseFor T
      let withClauses (more : List Types) := openAs Value generations (clausesFor more ++ former) used
      let asksForClause := "A clause `from (old : T) => …` after the declaration"
      if why.contains asksForClause then
        -- After that the version before this one can have to write values again.
        unless (sublists others).any fun more => match withClauses more with
            | .ok _ => true
            | .error why => why.contains "let it write all of them again first"
          do throw s!"no clause helps, though it says so: {why}\n{context}"
      if why.contains "add one for these" then
        -- After that something else can be in the way. The values of several types can need one.
        unless (sublists others).any fun more => match withClauses more with
            | .ok _ => true
            | .error next => !next.contains "add one for these"
          do throw s!"a clause for these does not help, though it says so: {why}\n{context}"
      -- If it is about the type that the values were written with, no other clause can do.
      if why.contains othersHaveIt && why.contains "each of the two types" && others.any fun T => (withClauses [T]).isOk then
        throw s!"a clause is enough, though it says that it is not: {why}\n{context}"
      if why.contains "ake the type another one" then
        let helps (U : Types) : Bool := (sublists others).any fun more =>
          match @openAs Value U.candidType generations (clausesFor (types :: more) ++ former) used with
          | .ok _ => true
          | .error why => why.contains asksForAnother
        unless (another? types).all helps do throw s!"another type does not help, though it says so: {why}\n{context}"
      if why.contains "leave out the clauses for types since then" then
        unless (sublists former).any fun kept => kept.length < former.length && (sublists others).any fun more =>
            (openAs Value generations (clausesFor more ++ kept) used).isOk do
          throw s!"it does not help to leave out clauses, though it says so: {why}\n{context}"
      -- When a version with this type and these clauses has written all values again, no more than a clause for its type can be needed.
      let canFollow (T : Types) (clauses : List (Former Value)) : Bool :=
        match @openAs Value T.candidType generations clauses used with
        | .error _ => false
        | .ok ({ generations, .. }, _) => [[], [T]].any fun more =>
          (openAs Value (noted generations) (clausesFor more ++ former) (generations.mapIdx fun i _ => i + 1 == generations.size)).isOk
      if why.contains "let it write all of them again first" then
        unless versions.back?.any fun last => canFollow last.types (last.clauses.map fun (T, convert) => { Old := Value, type := T.candidType, convert }) do
          throw s!"it does not help if the old version writes all values again, though it says so: {why}\n{context}"
      if why.contains asksForAnother then
        -- The version in between has no clause for the type `T` of these values, which is that of a clause of this one. It has a type that there was before, or
        -- one that can follow it.
        let helps (T U : Types) : Bool := (sublists (past.filter (!areSame T ·))).any fun more => canFollow U (clausesFor more)
        unless next.clauses.any fun (T, _) => (another? T).isNone || (past ++ past.filterMap another?).any (helps T) do
          throw s!"no version in between helps, though it says so: {why}\n{context}"
    | .ok (opened, hasLooked) =>
      if let some i := expected.findIdx? (·.isNone) then throw s!"a version is not refused, though there are values of version {found[i]!.version}\n{context}"
      unless hasLooked == looks do throw s!"it has looked for values: {hasLooked}, and not {looks}\n{context}"
      let isAgain := !isBack && !versions.back?.any (areSame ·.types types) && versions.any (areSame ·.types types)
      unless (opened.again matches .back) == isBack && (opened.again matches .new _) == isAgain do
        throw s!"is it an earlier version, or a type that comes back? {isBack}, {isAgain}\n{context}"
      tally := { tally with looked := tally.looked + looks.toNat, back := tally.back + isBack.toNat, again := tally.again + ran?.isSome.toNat }
      -- There is a generation for each time that the type has changed, with all clauses that there were since then.
      let runs := all.toList.splitBy fun v w => areSame v.types w.types
      let distinct (types : List Types) : List Types := types.foldl (fun found T => if found.any (areSame T) then found else T :: found) []
      let noted' := runs.map fun run => (distinct (run.flatMap (·.clauses.map (·.1)))).length
      unless opened.generations.toList.map (·.clauses.length) == noted' do throw s!"the generations have other clauses, and not {noted'}\n{context}"
      let unused := clauses.filter fun (types, _) => !all.any (areSame ·.types types)
      unless opened.unused.length == unused.length do throw s!"clauses are for no values: {opened.unused}, and not {repr (unused.map (·.1))}\n{context}"
      -- It is known which generations never had values, and once somebody has looked, which ones have none any more.
      for { empty, .. } in opened.generations, i in [0:runs.length] do
        unless empty == !maybe.any (Stored.generationOf ·.bytes == some i) do throw s!"generation {i} of {runs.length}: empty is {empty}\n{context}"
      let some again ← Stored.open opened.generations former | throw s!"the same version looks for values once more\n{context}"
      unless again.generations == opened.generations && again.again == .no do throw s!"the same version changes the generations\n{context}"
      -- What gets lost on the way from an earlier version to this one, if there are only steps between them that need no clause.
      let known ← types.schema.read
      let steps := (all.toList.zip (all.toList.drop 1)).reverse.takeWhile fun (v, w) => accepts v.types w.types v.types.root w.types.root
      for (v, _) in steps, i in [0:steps.length] do for (w, _) in steps.take i do
        let isLost := loses v.types w.types types
        unless ((← v.types.schema.read).lost? (← w.types.schema.read) known).isSome == isLost do
          throw s!"has something been lost? {isLost} for {repr v.types} and {repr w.types}\n{context}"
      -- What it reads.
      let mut readings := #[]
      for entry in found, reading in expected, whole in entries do
        let some reading := reading | throw "unreachable"
        for stored in [opened.stored, again.stored] do match stored.read entry.bytes with
          | .error e => throw s!"a value of version {entry.version} cannot be read: {e}\n{repr (entry.readings.map (·.value))}\n{context}"
          | .ok read => unless canonical read == canonical reading.value do
            throw s!"a value of version {entry.version} became {repr read}, and not {repr reading.value}\n{repr (entry.readings.map (·.value))}\n{context}"
        -- A program that has run before reads what it did then, whatever has happened since.
        if let some m := ran? then if entry.version ≤ m then
          let before := whole.readings[m - entry.version]!.value
          unless canonical reading.value == canonical before do
            throw s!"a value of version {entry.version} was {repr before}, and is {repr reading.value} for the same program\n{context}"
          tally := { tally with readAgain := tally.readAgain + 1 }
        let changes := ((all.toList.drop entry.version).splitBy fun v w => areSame v.types w.types).length - 1
        tally := { tally with
          reads := tally.reads + 1
          old := tally.old + min changes 1
          byClause := tally.byClause + reading.clause.isSome.toNat
          far := tally.far + min (changes - 1) 1
          cameBack := tally.cameBack + (comesBack all entry.version).toNat }
        readings := readings.push reading
      -- What it writes.
      let n := all.size - 1
      let write (value : Value) : Entry := { version := n, bytes := opened.stored.write value, readings := #[{ value }] }
      let unbounded := unbounded known.table
      unless opened.stored.isTooDeep?.isSome == containsItself types types.root && unbounded.contains true == containsItself types types.root do
        throw s!"does the type contain itself?\n{context}"
      let mut kept := #[]
      let mut fresh := #[]
      let most ← draw (pick #[3, 10, 100])
      -- Now and then all are written again.
      let isWritingAll := (← draw (below (if i == 0 then 6 else 2 * news))) == 1
      for entry in found, reading in readings do
        let fate ← if isWritingAll then pure 1 else draw (below most)
        match fate with
        | 0 => pure ()
        | 1 =>
          fresh := fresh.push (write reading.value)
          kept := kept.push fresh.back!
        | _ => kept := kept.push { entry with readings := entry.readings.push reading }
      for _ in [0:← draw (below (if i == 0 then 6 else news))] do
        let some value ← draw (anyValue table (1 + i % 5) types.root.type) | continue
        fresh := fresh.push (write value)
        -- Some are erased at once.
        unless ← draw (once 6) do kept := kept.push fresh.back!
        let bytes := types.encode types.root.type value
        let n := (levels? types types.root value).getD 0
        for limit in [0:n + 2] do
          let ends := endWithin (limit + 1) { bytes, table := known.table, common := { memory := .new [], dear := 0, strict := true }, room := 0 } unbounded known.type 0
          unless ends == if limit < n then none else some bytes.size do throw s!"{repr value} has {n} levels, and {ends} with {limit}\n{context}"
      entries := kept
      written := (← (maybe.zip ofWritten).mapM fun (entry, reading?) => do
        let some reading := reading? | throw s!"unreachable: what is known of the generations was enough\n{context}"
        return { entry with readings := entry.readings.push reading }) ++ fresh
      versions := all
      generations := if fresh.isEmpty then opened.generations else noted opened.generations
  return tally

def histories (seed rounds : Nat) : IO Tally := do
  let mut g := mkStdGen seed
  let mut tally : Tally := {}
  for round in [0:rounds] do
    let start := g
    match (history (2 + round % 9) tally).run g with
    | .ok (after, g') => tally := after; g := g'
    | .error e => throw (IO.userError s!"history {round}, {repr start}: {e}")
  return tally

/-! ## The types of programs -/

/-- A type of a program, and what it reads. -/
structure Subject where
  name : String
  type : Ty
  /-- Reads a value of an earlier type, or gives `none` if the type may not take the place of the earlier one. -/
  read : Schema → ByteArray → Except String (Option Value)
  deriving Inhabited

def subject (name : String) (α : Type) [CandidType α] : Subject where
  name
  type := CandidType.type α
  read old bytes := do
    let some { stored, generations, .. } ← Stored.open (α := α) #[{ schema := old, empty := false }] | return none
    let a ← (stored.read (pushNat 0 .empty ++ bytes)).mapError toString
    -- Written again it is a value of the last generation, which a program that starts later can read, too.
    let written := stored.write a
    unless Stored.generationOf written == some (generations.size - 1) do throw "another generation"
    let (again, _) ← openAs α generations
    unless again.generations == generations do throw "there are more generations, though the type is the same"
    let b ← (again.stored.read written).mapError toString
    unless again.stored.write b == written do throw "another value than was written"
    match Candid.decode (encodeCandid a) with
    | .ok { values := [v], .. } => return some v
    | _ => throw "wrote a malformed value"

def subjects : Array Subject := #[
  subject "Nat" Nat, subject "Int" Int, subject "Option Int" (Option Int), subject "Option (Option Nat)" (Option (Option Nat)),
  subject "String" String, subject "ByteArray" ByteArray, subject "List (Option UInt64)" (List (Option UInt64)),
  subject "Reserved" Reserved, subject "Principal" Principal, subject "Account" Account, subject "TransferError" TransferError,
  subject "Except TransferError Nat" (Except TransferError Nat), subject "Generic" (Generic Int (Nat × String)),
  subject "Tree" (Tree Int), subject "Rose" Rose, subject "Numbers" Numbers, subject "Nulls" (Array Nulls),
  subject "Many" (Many Nat String), subject "Long" Long, subject "Alternatives" (Array Alternatives), subject "References" References,
  subject "Tuple" (Nat × Option String × Bool × (Int × Unit) × Option Nat), subject "Pages" (Array Page)]

/-- Is `w`, of the type `t`, all that `v` is? -/
partial def kept (t : Ty) (v w : Value) : Bool := match t.body, v, w with
  | .prim .reserved, _, _ | .record _, .null, .record _ => true
  | .prim .null, .record vs, .null => vs.all (·.2 matches .null)
  | .opt t, .opt v, .opt w => kept t v w
  | .opt _, .null, .null => true
  | .opt t, v, .opt w => kept t v w
  | .vec t, .vec vs, .vec ws => vs.length == ws.length && (vs.zip ws).all fun (v, w) => kept t v w
  | .record ts, .record vs, .record ws => vs.all fun (id, v) =>
    (match ts.find? (·.1.fieldId == id), ws.find? (·.1 == id) with
    | some (_, t), some (_, w) => kept t v w
    | _, _ => v matches .null) -- which says nothing
  | .variant ts, .variant i v, .variant j w => i == j && ts.any fun (l, t) => l.fieldId == i && kept t v w
  | .prim .int, .nat n, .int i => i == n
  | .prim .principal, .service p, .principal q => p == q
  | _, v, w => canonical v == canonical w

/-- Without the alternatives that have no values, and the fields that say nothing, and with `record {}` instead of `null` and of an old `reserved`. By
Candid's rules such an alternative may not go away, such a field may not become `null`, and `null` no record, but nothing gets lost with them. -/
def withoutNothing (t : ClosedType) (isOld : Bool) : ClosedType :=
  let slot : Slot → Slot
    | .primitive .null => .ref t.table.size
    | .primitive .reserved => if isOld then .ref t.table.size else .primitive .reserved
    | t => t
  let entries := t.table.map fun
    | .opt t => .opt (slot t)
    | .vec t => .vec (slot t)
    | .variant alternatives => .variant ((alternatives.filter (!·.2 matches .primitive .empty)).map fun (id, t) => (id, slot t))
    | .record fields => .record ((if isOld then fields else fields.filter (!·.2 matches .primitive .null | .primitive .reserved)).map fun (id, t) => (id, slot t))
    | entry => entry
  { t with table := entries.push (.record #[]), type := slot t.type }

structure Counts where
  types : Nat := 0
  accepted : Nat := 0
  values : Nat := 0
  /-- Types that are refused although they are subtypes, so that messages would do. -/
  strict : Nat := 0
  /-- Values of which Candid would lose something. -/
  better : Nat := 0
  /-- Values with another bit somewhere that are no values any more. -/
  damaged : Nat := 0
  /-- Values with another bit that are none of the old type, but some of the new one. -/
  grown : Nat := 0
  deriving Repr

/-- Changes each type `rounds` times at random, and reads values of the changed type. -/
def differential (seed rounds : Nat) : IO Counts := do
  let mut g := mkStdGen seed
  let mut counts : Counts := {}
  for s in subjects do
    let fail {α : Type} (message : String) : IO α := throw (IO.userError s!"{s.name}: {message}")
    let (raw, slots) := internAll [s.type]
    let some table := raw.check | fail "the type is not well formed"
    let own := Schema.of s.type
    -- Is `v` what Candid reads in the message, which is `w`? It can be something else only where Candid loses something, and this library does not: an option
    -- of something that cannot be a `null` by Candid's rules.
    let agrees (message : ByteArray) (v w : Value) : IO Bool := do
      if canonical v == canonical w then return true
      let .ok { values := [sent], .. } := Candid.decode message | fail s!"{message.toList}: its own type does not fit"
      unless kept s.type sent v && !kept s.type sent w do fail s!"{message.toList}: expected {repr w}, got {repr v}"
      return false
    for _ in [0:rounds] do
      let (sent, g') := (senderTypes raw slots).run g
      g := g'
      let some (T, [slot]) := sent | continue
      let header : ByteArray := ⟨(headerOf T [slot]).toArray⟩
      let old : Schema := { header, names := [], conditions := [], missing := [] }
      -- Some of the types that are made up refer to none.
      let some known := old.read.toOption | continue
      let step := known.changeTo (← IO.ofExcept own.read)
      let subtype := isSubtype ⟨known.table, known.type⟩ s.type.closed
      if step.isOk && !subtype && !isSubtype (withoutNothing ⟨known.table, known.type⟩ true) (withoutNothing s.type.closed false) then
        fail s!"{header.toList}: a type may take the place of one that is no subtype of it"
      counts := { counts with
        types := counts.types + 1, accepted := counts.accepted + step.isOk.toNat, strict := counts.strict + (!step.isOk && subtype).toNat }
      for _ in [0:8] do
        let (drawn, g') := (do
          let some value ← anyValue T (1 + (← below 5)) slot | return none
          let some message := Candid.encode T [slot] [value] | return none
          return some (value, message) : Gen _).run g
        g := g'
        let some (value, message) := drawn | continue
        match s.read old (message.extract header.size message.size), Candid.decodeAt message table slots none with
        | .error e, _ => fail s!"{message.toList}: {e}"
        | .ok none, _ => if step.isOk then fail s!"{message.toList}: it is not read"
        | .ok (some v), .ok (.ok (some [w])) =>
          let better := !(← agrees message v w)
          unless kept s.type value v do fail s!"{message.toList}: something is lost: {repr value} became {repr v}"
          counts := { counts with values := counts.values + 1, better := counts.better + better.toNat }
        | .ok (some v), _ =>
          if subtype || !kept s.type value v then fail s!"{message.toList}: Candid does not read it, and here it is {repr v}"
        -- Another bit makes it another value, or none, and that has to be noticed. (The highest bit would make small numbers very large, and
        -- nobody looks for values of the type `empty`, whose number is 111.)
        if message.size = header.size || header.toList.contains 111 then continue
        let ((place, bit), g') := (do return (header.size + (← below (message.size - header.size)), ← below 7) : Gen _).run g
        g := g'
        let message := message.set! place (message[place]! ^^^ (1 <<< bit.toUInt8))
        match s.read old (message.extract header.size message.size), Candid.decodeAt message table slots none with
        | .ok (some v), .ok (.ok (some [w])) => discard <| agrees message v w
        | .ok (some v), _ =>
          -- If a type has only got more alternatives, behind those that it had, its values are read as they are. So the number of a new one can be in an old
          -- value, which nobody has written there. Then it is what a new value with these bytes is.
          if subtype then
            let isNew := step.toOption.any (·.isNone) && match Candid.decodeAt (own.header ++ message.extract header.size message.size) table slots none with
              | .ok (.ok (some [w])) => canonical v == canonical w
              | _ => false
            unless isNew do fail s!"{message.toList}: Candid does not read it, and here it is {repr v}"
            counts := { counts with grown := counts.grown + 1 }
        | .error e, .ok (.ok (some [w])) => fail s!"{message.toList}: expected {repr w}, got {e}"
        | _, _ => counts := { counts with damaged := counts.damaged + 1 }
  return counts

/-- If two types have the same text, they are the same, up to what Candid does not know for the shorter one of the texts. These types are small, so that
many of them look the same. -/
def texts : Gen (Option String) := do
  let size := 2 + (← below 6)
  let part : Gen Part := do
    if ← once 2 then return { type := .ref (← below (min size (← pick #[2, 3, size]))) }
    return { type := .primitive (← pick #[.nat, .int]), conditions := if ← once 4 then [("n > 0", false)] else [] }
  let node : Gen Node := do return .record ((← times (1 + (← below 2)) part).zipIdx.map fun (t, i) => (names[i]!, t))
  let T : Types := { nodes := (← times size node).toArray, root := default, naming := 8 + (← below 3) }
  let free : Types := { T with nodes := T.nodes.map fun
    | .record fs => .record (fs.map fun (name, t) => (name, { t with conditions := [] }))
    | node => node }
  for i in [0:size] do for j in [0:i] do
    let (s, t) : Part × Part := ({ type := .ref i }, { type := .ref j })
    for (all, T') in [(true, T), (false, free)] do
      if (T.ty s).key all == (T.ty t).key all && !isSame T' T' s t then
        return some s!"nodes {i} and {j} are not the same, and have the text {(T.ty s).key all}\n{repr T}"
  return none

/-- More generations than a byte can number, and values of each of them. -/
def numbers : IO Unit := do
  let fail {α : Type} (message : String) : IO α := throw (IO.userError s!"numbers of generations: {message}")
  let schema := Schema.of (CandidType.type Account)
  -- They differ in the default value of a field.
  let earlier : Array Generation := (Array.range 300).map fun i =>
    { schema := { schema with missing := (0, hashFieldName "owner", pushNat i .empty) :: schema.missing }, empty := false }
  let account : Account := { owner := .anonymous, subaccount := some ⟨#[1, 2, 3]⟩ }
  let value := CandidType.encode account .empty
  for n in [0, 1, 127, 128, 129, 300] do
    let ({ stored, generations, .. }, _) ← IO.ofExcept (openAs Account (earlier.extract 0 n))
    unless generations.size == n + 1 && generations.back!.schema == schema do fail "the last one is not new"
    unless stored.write account == pushNat n .empty ++ value do fail s!"generation {n}: {(stored.write account).toList}"
    for i in [0:n + 2] do
      match stored.read (pushNat i .empty ++ value) with
      | .ok a => unless i ≤ n && CandidType.encode a .empty == value do fail s!"{i} of {n + 1} was read"
      | .error e => if i ≤ n then fail s!"{i} of {n + 1}: {e}"
    -- When it starts once more, there is nothing to add.
    let (again, _) ← IO.ofExcept (openAs Account generations)
    unless again.generations == generations && again.stored.write account == stored.write account do fail "another number"
  -- An upgrade that looks for old values reads only so many bytes of each.
  for n in [0, 127, 128, 300, 2 ^ 63, 2 ^ 70 - 1] do
    unless Stored.generationOf ((pushNat n .empty ++ value).extract 0 Stored.maxNumberSize) == some n do fail s!"{n} is not in the first bytes"
  -- What is no value.
  let ({ stored, .. }, _) ← IO.ofExcept (openAs Account #[])
  let written := stored.write account
  for size in [0:written.size] do if (stored.read (written.extract 0 size)).isOk then fail s!"{size} bytes of a value were read"
  if (stored.read (written.push 0)).isOk then fail "a value with a byte behind it was read"
  -- The same for an old one. As a value of today, what comes after its number would be `some 5`.
  let ({ stored, .. }, _) ← IO.ofExcept (openAs (Option Nat) #[{ schema := Schema.of (CandidType.type Nat), empty := false }])
  if (stored.read ⟨#[0, 1, 5]⟩).isOk then fail "an old value with a byte behind it was read"
  -- A value can have more elements than a message may have, also one of an earlier type.
  let ({ stored, generations, .. }, _) ← IO.ofExcept (openAs (Array Unit) #[])
  let many := stored.write (.replicate 3000000 ())
  let (next, _) ← IO.ofExcept (openAs (Option (Array Unit)) (noted generations))
  match stored.read many, next.stored.read many with
  | .ok a, .ok (some b) => unless a.size == 3000000 && b.size == 3000000 do fail "elements are missing"
  | _, _ => fail "a value with many elements was not read"

/-! ## Types that change -/

/-- What an old value becomes when a type takes the place of another, or why it cannot. -/
def after (Old : Type) {New : Type} [CandidType Old] [CandidType New] (old : Old) (former : List (Former New) := []) : Except String New := do
  let ({ stored, generations, .. }, _) ← openAs Old #[]
  let (opened, _) ← openAs New (noted generations) former #[true]
  (opened.stored.read (stored.write old)).mapError toString

end Tests.Stored

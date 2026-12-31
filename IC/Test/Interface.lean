import Candid.DecodeAt
import Candid.Did.Check
import IC.Call

/-!
The interface of a canister as data, and messages whose values have no Lean types.

DFINITY's specification of Candid (the package `candid`) writes and reads these messages, and `IC.Candid` has no part in them. So they
show a mistake that it makes alike in writing and in reading. Between two sides that both use it, such a mistake cancels out.
-/

namespace IC.Test

open _root_.Candid (Slot Composite TypeTable Annotation Value)

/-- A method, as its canister's `.did` file has it. -/
structure Method where
  name : String
  arguments : List Slot
  results : List Slot
  annotations : List Annotation
  /-- What the types refer to. -/
  table : TypeTable

/-- The methods in a `.did` file. `files` are those that it imports. -/
def Internal.methodsIn (did : String) (files : _root_.Candid.Did.Files := []) : Except String (List Method) := do
  let { table, service, .. } ← _root_.Candid.Did.checkDescriptionIn files did
  let entry? : Slot → Option Composite | .ref i => table.lookup? i | .primitive _ => none
  let some (.service methods) := service.bind (entry? ·.2) | throw "it has no service"
  return methods.filterMap fun (name, type) => match entry? type with
    | some (.func arguments results annotations) => some { name, arguments, results, annotations, table }
    | _ => none

/-- A call that cannot be made. The number of its cycles is where a call can say that. -/
def Internal.impossible (canister : Principal) (method why : String) : Call (List Value) :=
  { callee := canister, method, argument := .empty, decode := fun _ => .error "", cycles := throw why }

/-- These types, with a table that has nothing else: a message has the whole table in it. -/
private def alone (T : TypeTable) (types : List Slot) : Option (TypeTable × List Slot) := do
  let targets (slots : List Slot) := slots.filterMap fun | .ref i => some i | _ => none
  let mut needed := #[]
  let mut next := targets types
  while !next.isEmpty do
    needed := needed ++ next.eraseDups
    next := (next.flatMap fun i => targets T.raw.entries[i]!.slots).filter (!needed.contains ·)
  let move : Slot → Slot | .ref i => .ref (needed.idxOf i) | type => type
  let entries := needed.map fun i => match T.raw.entries[i]! with
    | .opt type => .opt (move type)
    | .vec type => .vec (move type)
    | .record fields => .record (fields.map fun (id, type) => (id, move type))
    | .variant fields => .variant (fields.map fun (id, type) => (id, move type))
    | .func arguments results annotations => .func (arguments.map move) (results.map move) annotations
    | .service methods => .service (methods.map fun (name, type) => (name, move type))
    | type => type
  return (← (_root_.Candid.RawTypeTable.mk entries).check, types.map move)

namespace Method

/-- Whether it is a query, or a composite query. -/
def isQuery (method : Method) : Bool := method.annotations.any (· != .oneway)

/-- A message with these values, or an error if they do not have the types of the arguments. -/
def encode (method : Method) (values : List Value) : Except String ByteArray :=
  match do let (table, types) ← alone method.table method.arguments; _root_.Candid.encode table types values with
  | some message => .ok message
  | none => .error s!"`{method.name}` does not take such values: {((repr values).pretty.take 1000).toString}"

/-- A call with a message that is there already. -/
def send (method : Method) (canister : Principal) (message : ByteArray) : Call (List Value) where
  callee := canister
  method := method.name
  argument := message
  isQuery := method.isQuery
  decode reply := match _root_.Candid.decodeAt reply method.table method.results with
    | .ok (.ok (some values)) => .ok values
    | .ok _ => .error "it has values of other types"
    | .error e => .error s!"malformed Candid at byte {e.position}: {e.message}"

/-- A call with these values. -/
def call (method : Method) (canister : Principal) (values : List Value) : Call (List Value) := match method.encode values with
  | .ok message => method.send canister message
  | .error e => Internal.impossible canister method.name e

end Method

/-- A message with these values. Their types are written as in a `.did` file, and so are the definitions of the names in them:

    let fiveAndNull := message "(nat, opt text)" [.nat 5, .null]
    let emptyList := message "(List)" [.variantOf "empty"]
      (definitions := "type List = variant { empty; more : List };")
-/
def message (types : String) (values : List Value) (definitions : String := "") : ByteArray :=
  match Internal.methodsIn s!"{definitions}\nservice : \{ message : {types} -> () }" with
  | .ok [method] => match method.encode values with
    | .ok message => message
    | .error e => panic! e
  | .ok _ => unreachable!
  | .error e => panic! s!"{types}: {e}"

end IC.Test

/-! ## Values

The specification has fields and alternatives by the hashes of their names, and a blob as a `vec nat8`. -/

namespace Candid.Value

/-- `.principalOf (user "alice")`: `.principal` itself takes the bytes. -/
def principalOf (principal : IC.Principal) : Value := .principal principal.bytes.toList
/-- `.recordOf [("owner", .principalOf (user "alice")), ("subaccount", .null)]` -/
def recordOf (fields : List (String × Value)) : Value := .record (sortById (fields.map fun (name, value) => (hashFieldName name, value)))
/-- `.variantOf "Ok" (.nat 5)`. An alternative of type `null` needs no value: `.variantOf "empty"`. -/
def variantOf (name : String) (value : Value := .null) : Value := .variant (hashFieldName name) value
/-- A record whose fields have no names: `.tuple [.nat 1, .text "a"]`. -/
def tuple (components : List Value) : Value := .record (components.mapIdx fun i value => (i.toUInt32, value))
/-- Bytes. -/
def blob (bytes : ByteArray) : Value := .vec (bytes.toList.map .nat8)

end Candid.Value

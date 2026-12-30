import Lean
import IC.StableMap.Move
import IC.StableKey.Derive
import IC.Meta.State

/-!
The command `stable state`: what it declares, what it demands of the types, and what it says if they do not have it.
-/

namespace IC.StateCommand
open Lean Parser Elab Command Meta

/-! ## The syntax -/

/-- `from (old : T) => value` or `from state (old : T) => value`. -/
def fromClause : Parser := leading_parser
  ppIndent (ppLine >> " from " >> optional (nonReservedSymbol "state " true) >> "(" >> Term.binderIdent >> " : " >> termParser >> ")" >>
    optional (" => " >> termParser))

/-- `stable state users : StableMap Principal User` declares a structure in stable memory: a `StableMap`, a `StableSet` or a `StableArray`.
Its entries are read and written one by one, so it can be larger than the heap, and an upgrade leaves it where it is.

When the type of the values changes, those that are there stay as they are, and are read as if they had been converted. A field may be new
if it is an `Option` or has a default value, but not with one that depends on other fields or that a tactic makes, and a case may be new. For other
changes the clause `from (old : T) => value` says what to make of a value that has the earlier type `T`.

If the structure was a `state` before, in the heap, the clause `from state (old : T)` moves its entries when the canister is upgraded.
`T` is exactly the type that the `state` had. `from state (old : T) => entries` moves what this makes of it.

`former stable state users : T` gives access to a structure that the version before had, for a `@[post_upgrade]` function that copies and
clears it. `former stable state users` drops it.

In stable memory a structure has the full name of its declaration, or the one in `stable "name" state users : T`. So the declaration can
get another name if it says the old one from then on. -/
@[command_parser] def stableState := leading_parser
  Command.declModifiers false >> optional (nonReservedSymbol "former" true) >> nonReservedSymbol "stable" true >> optional strLit >>
  nonReservedSymbol "state " true >> ident >> optional Term.typeSpec >> optional (" := " >> termParser) >> many fromClause

/-- The `stable state` of all modules: the names in stable memory, and the functions that give their `Stable.Structure`. -/
initialize stableStates : SimplePersistentEnvExtension (String × Name) (Array (String × Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun entries => entries.foldl (· ++ ·) #[] }

/-! ## What the types have to be -/

/-- The part of a type that has no instance of a class, if this is why the type has none. -/
private partial def withoutInstance? (cls : Name) (type : Expr) : MetaM (Option Expr) := do
  if (← synthInstance? (← mkAppM cls #[type])).isSome then return none
  for a in (← whnfR type).getAppArgs do
    if ← isType a then if let some part ← withoutInstance? cls a then return some part
  return some type

private def partOf (part type : Expr) : MessageData := if part == type then m!"`{type}` has" else m!"`{part}`, a part of `{type}`, has"

/-- How the type gets an instance, if `deriving` can give it one. -/
private def howToDerive (cls : Name) (part : Expr) : MetaM MessageData := do
  let some name := part.getAppFn.constName? | return m!""
  let env ← getEnv
  let isLibrary := (env.getModuleIdxFor? name).any fun i => [`Init, `Std, `Lean, `IC].contains (env.header.moduleNames[i.toNat]!).getRoot
  if isLibrary || !(← getConstInfo name) matches .inductInfo _ then return m!""
  return m!"\n\n`deriving {.ofConstName cls}` at the end of the definition of `{name}` gives it one. If the definition is not yours, \
    `deriving instance {.ofConstName cls} for {name}` does."

private def requireKey (type : Term) (κ : Expr) : TermElabM Unit := do
  if let some part ← withoutInstance? ``StableKey κ then
    throwErrorAt type "Keys in stable memory are found by their bytes, but {partOf part κ} no `StableKey` instance\
      {← StableKey.Derive.arguments.hint part}{← howToDerive ``StableKey part}"

private def requireValue (type : Term) (α : Expr) : TermElabM Unit := do
  if let some part ← withoutInstance? ``CandidType α then
    let nested := if structures.any (← whnf part).isAppOf then m!" A `stable state` cannot be a part of another one. Take the \
        keys of both together: `StableMap (κ₁ × κ₂) α` instead of `StableMap κ₁ (StableMap κ₂ α)`. Then `m.under k₁` is what belongs to one of the first."
      else m!""
    throwErrorAt type "Values in stable memory are written as Candid values, but {partOf part α} no `CandidType` instance.{nested}\
      {← howToDerive ``CandidType part}"

/-- What to say of a type that is no structure in stable memory. -/
private def refuseValue {α} (x : Ident) (type : Term) (t : Expr) (value? : Option Term) : TermElabM α := do
  let unfolded ← whnf t
  let (head, args) := unfolded.getAppFnArgs
  if structures.contains head then
    throwErrorAt type "`{type}` is a `{unfolded}`, but a `def` is not looked up here. With `abbrev` instead of `def` it is, and can be the type \
      of a `stable state`"
  let similar? := if [``Std.TreeMap, ``Std.HashMap, ``Std.ExtTreeMap, ``Std.ExtHashMap].contains head then some (``StableMap, 2)
    else if [``Std.TreeSet, ``Std.HashSet, ``Std.ExtTreeSet, ``Std.ExtHashSet].contains head then some (``StableSet, 1)
    else if [``Array, ``List].contains head then some (``StableArray, 1) else none
  if let some (name, count) := similar? then
    let similar := mkAppN (mkConst name) (args.take count)
    -- Its instances may be missing.
    let similar := mkAppN similar (← forallMetaTelescope (← inferType similar)).1
    throwErrorAt type "`{type}` is a type of the heap. In stable memory this is a `{similar}`: `stable state {x.getId} : {similar}`"
  if head == ``Region then throwErrorAt type "A `Region` of stable memory needs no `state`: `def {x.getId} : Region := region 0`"
  let fields ← match (← getEnv).find? head with
    | some (.inductInfo info) => info.ctors.mapM fun c => return (← getConstInfo c).type
    | _ => pure []
  if ← (unfolded :: fields).anyM (mentionsStructure ·) then
    throwErrorAt type "A `StableMap`, a `StableSet` or a `StableArray` cannot be a part of another type. Each of them is a `stable state` of its own"
  let value := match value? with
    | some value => m!"{value}"
    | none => "…"
  throwErrorAt type "A `stable state` is a `StableMap κ α`, a `StableSet κ` or a `StableArray α`, and not a single value. For this there is \
    `state {x.getId} : {type} := {value}`, which an upgrade keeps as well"

/-- Ends the command if something wrong has been found and reported. -/
private def stopAtErrors : TermElabM Unit := do if ← MonadLog.hasErrors then throwAbortCommand

/-- The type of a declaration. The instances that a structure in stable memory needs may be missing in it, since `requireKey` and
`requireValue` say more about them than Lean. -/
private def elabStructure (type : Term) : TermElabM Expr := do
  let t ← withTheReader Term.Context ({ · with ignoreTCFailures := true }) do
    let t ← Term.elabType type
    Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
    instantiateMVars t
  stopAtErrors
  for unknown in ← getMVars t do
    let some cls ← isClass? (← unknown.getType) | throwErrorAt type "the type of a `stable state` must be complete"
    unless [``StableKey, ``CandidType].contains cls do discard <| withRef type <| Term.synthesizeInstMVarCore unknown
  -- An abbreviation can be wrong itself, which Lean has said there.
  if (← whnfR t).hasSyntheticSorry then throwAbortCommand
  if t.hasFVar then throwErrorAt type "the type of a `stable state` cannot depend on a `variable`"
  return t

/-- The type `T` of a clause `from (old : T)` or `from state (old : T)`. If it has no `CandidType` instance, `reading` begins the message, and
if it is a structure in stable memory, `ofStructure` is the message for the types in it. -/
private def oldType (type : Term) (reading : String) (ofStructure : Array Expr → MessageData) : TermElabM Expr := do
  let T ← Term.elabTermEnsuringType type (mkSort 1)
  Term.synthesizeSyntheticMVarsNoPostponing
  stopAtErrors
  let T ← instantiateMVars T
  if T.hasExprMVar then throwErrorAt type "the type of what there was before must be complete"
  let T' ← whnf T
  if structures.any T'.isAppOf then throwErrorAt type (ofStructure (← T'.getAppArgs.filterM (isType ·)))
  if let some part ← withoutInstance? ``CandidType T then
    throwErrorAt type "{reading} as a Candid value, but {partOf part T} no `CandidType` instance{← howToDerive ``CandidType part}"
  return T

/-- A clause `from (old : T) => value` has to give a value of the type `α`. -/
private def checkClause (old : Ident) (type value : Term) (α : Expr) : TermElabM Unit := do
  let T ← oldType type "An old value is read" fun args => m!"this clause is about one value, and not about all of them: `from ({old} : {args.back!}) => …`"
  discard <| Term.elabTermEnsuringType (← `(fun $old => $value)) (← mkArrow T α)
  Term.synthesizeSyntheticMVarsNoPostponing
  stopAtErrors

-- In `from state (old : T) => value`, Lean knows from the structure what the elements of the value have to be, where the value alone does not
-- say it. If it does not say which collection it is either, it is an array.
section
open Stable.MovesInto
attribute [default_instance 1001] instArrayProdStableMap instArrayStableSet instArrayStableArray
attribute [default_instance] instListProdStableMap instListStableSet instListStableArray instHashMapStableMap instHashSetStableSet
  instTreeMapStableMap instTreeSetStableSet
end

/-- What is wrong with a collection in the heap if its elements have other types than those of the structure `t`, and how a clause for the
variable `old` converts them. -/
private def otherElements? (made t : Expr) (old : Ident) : MetaM (Option (MessageData × MessageData)) := do
  let differ (what : String) (is should : Expr) (convert : String) (new := should) : MetaM (Option (MessageData × MessageData)) := do
    if ← isDefEq is should then return none
    return some (m!"has {what} of the type `{is}`, but a `{t}` needs {what} of the type `{should}`", m!"{old}{convert} => (… : {new})")
  match (← whnfR t).getAppFnArgs, (← whnfR made).getAppFnArgs with
  | (``StableMap, #[κ, α, _, _]), (``Std.TreeMap, #[κ', α', _]) | (``StableMap, #[κ, α, _, _]), (``Std.HashMap, #[κ', α', _, _]) =>
    if let some other ← differ "keys" κ' κ ".toArray.map fun (key, value)" (← mkAppM ``Prod #[κ, α]) then return other
    differ "values" α' α ".map fun _ value"
  | (``StableMap, #[κ, α, _, _]), (``Array, #[a]) | (``StableMap, #[κ, α, _, _]), (``List, #[a]) => differ "elements" a (← mkAppM ``Prod #[κ, α]) ".map fun x"
  | (``StableSet, #[κ, _]), (``Std.TreeSet, #[a, _]) | (``StableSet, #[κ, _]), (``Std.HashSet, #[a, _, _]) => differ "elements" a κ ".toArray.map fun x"
  | (_, #[α, _]), (``Array, #[a]) | (_, #[α, _]), (``List, #[a]) => differ "elements" a α ".map fun x"
  | _, _ => return none

/-- A clause `from state (old : T) => value` has to give something whose elements can become those of the structure `t`. -/
private def checkMove (clause : Syntax) (old : Ident) (type : Term) (value? : Option Term) (t : Expr) : TermElabM Unit := do
  let T ← oldType type "An upgrade reads the old variable" fun _ => m!"a `state` was in the heap, and had another type. If this was a `stable state` with \
    another name, the declaration begins with `stable \"name\" state`"
  let made ← mkFreshExprMVar (some (mkSort 1))
  let elabFunction : TermElabM Expr := do Term.elabTermEnsuringType (← `(fun $old => $(value?.getD old))) (some (← mkArrow T made))
  let isRight ← observing? do
    discard elabFunction
    discard <| Term.mkInstMVar (← mkAppM ``Stable.MovesInto #[made, t])
    Term.synthesizeSyntheticMVarsNoPostponing
    stopAtErrors
  if isRight.isSome then return
  -- What is wrong? First the types are compared, and then Lean says what is wrong with the function.
  discard elabFunction
  Term.synthesizeSyntheticMVars
  let refuse (why : MessageData) (remedy := m!"…") : TermElabM Unit := match value? with
    | some value => throwErrorAt value "What is made of the old variable {why}"
    | none => throwErrorAt clause "The old variable {why}: `from state ({old} : {type}) => {remedy}`"
  if let some (why, remedy) ← otherElements? (← instantiateMVars made) t old then refuse why remedy
  Term.synthesizeSyntheticMVarsNoPostponing
  stopAtErrors
  -- Is it right after all? With `{ a, b }`, which could be a set, Lean has to know the type from the beginning.
  if (← synthInstance? (← mkAppM ``Stable.MovesInto #[← instantiateMVars made, t])).isSome then
    let element ← match (← whnfR t).getAppFnArgs with
      | (``StableMap, #[κ, α, _, _]) => mkAppM ``Prod #[κ, α]
      | (_, args) => pure args[0]!
    refuse m!"needs the type of its elements, which Lean cannot find out here. Write it down for one of them, as in `(… : {element})`"
  let possible := match (← whnfR t).getAppFnArgs with
    | (``StableMap, #[κ, α, _, _]) => m!"a `Std.TreeMap`, a `Std.HashMap`, or an array or a list of pairs, with keys of the type `{κ}` and values of the \
        type `{α}`"
    | (``StableSet, #[κ, _]) => m!"a `Std.TreeSet`, a `Std.HashSet`, an array or a list, with elements of the type `{κ}`"
    | (_, #[α, _]) => m!"an array or a list, with elements of the type `{α}`"
    | _ => m!"another type"
  refuse m!"is a `{← instantiateMVars made}`, whose elements cannot become those of a `{t}`. They can if it is {possible}"

/-- What is wrong with the types of a declaration, whatever there is in stable memory. -/
def problem? (T : Type) [structured : Stable.Container T α] (former : List (Candid.Former α)) : Option (Option Nat × String) :=
  if let some condition := structured.key.conditions.find? (·.key.contains Candid.Derive.unknown) then
    some (none, s!"Nobody could see in a later version whether this condition on the keys is still the same, since something in it has no \
      text: {condition.shown}. A value has a text if its type has a `CandidType` instance")
  else if let some type := structured.key.types.find? (·.full.contains Candid.Derive.unknown) then
    some (none, s!"Nobody could see in a later version whether this type in the keys is still the same, since a parameter of it has no text: \
      {type.full}. A value has a text if its type has a `CandidType` instance, and a type if it is in `Type`")
  else
    have := structured.value
    Candid.Stored.problem? former

private unsafe def evaluateUnsafe (problem : Term) : TermElabM (Option (Option Nat × String)) := Term.withoutErrToSorry do
  Term.evalTerm _ (← mkAppM ``Option #[← mkAppM ``Prod #[← mkAppM ``Option #[mkConst ``Nat], mkConst ``String]]) problem
@[implemented_by evaluateUnsafe] private opaque evaluate (problem : Term) : TermElabM (Option (Option Nat × String))

/-! ## The command -/

private structure Clause where
  stx : Syntax
  isState : Bool
  old : Ident
  type : Term
  value? : Option Term

private def Clause.of (stx : Syntax) : Clause where
  stx
  isState := !stx[1].isNone
  -- A clause without `=>`, and what is said of it, needs a name also if the program has `_` there. With `=>` it stays `_`, which nothing can mention.
  old := if stx[3].isIdent then ⟨stx[3]⟩ else mkIdentFrom stx[3] (if stx[7].isNone then `_old else `_)
  type := ⟨stx[5]⟩
  value? := if stx[7].isNone then none else some ⟨stx[7][1]⟩

/-- Looks at a part of the declaration before anything is declared. If nothing is wrong, the warnings are left out, since they come again
when it is declared. -/
private def beforehand (x : TermElabM α) : CommandElabM α := do
  let messages := (← get).messages
  let a ← runTermElabM fun _ => do let a ← x; stopAtErrors; return a
  modify ({ · with messages })
  return a

@[command_elab stableState] def elabStableState : CommandElab := fun stx => do
  let modifiers : TSyntax ``Command.declModifiers := ⟨stx[0]⟩
  let isFormer := !stx[1].isNone
  let x : Ident := ⟨stx[5]⟩
  let type? : Option Term := if stx[6].isNone then none else some ⟨stx[6][0][1]⟩
  let value? : Option Term := if stx[7].isNone then none else some ⟨stx[7][1]⟩
  let (moves, clauses) := (stx[8].getArgs.map Clause.of).partition (·.isState)
  let name ← fullName x
  let itself := fullIdent x name
  let saved : StrLit := (stx[3].getOptional?.map (⟨·⟩)).getD (Syntax.mkStrLit (Candid.Derive.textOfName name))
  let limit := StableTree.maxKeySize BaseIO
  if saved.getString.utf8ByteSize > limit then throwErrorAt saved "the name of a `stable state` can have {limit} bytes"
  -- Without a type nothing is declared as `x`, only beside it.
  if type?.isSome then discard <| newName modifiers x
  let env ← getEnv
  if (stableStates.getState env).any fun (_, other) => [name, mkPrivateName env name].any (· ++ `structure == other) then
    throwErrorAt x "there is a `stable state {x.getId}` already, maybe a former one. To drop an old one and begin again, give the new one another name, or \
      drop the old one a version earlier"
  let vis? := visibility? modifiers
  let register (value : Term) : CommandElabM Unit := do
    let declared ← newName modifiers x `structure
    -- Not a constant, but a function, for the same reason as the instance in `IC.StableMap.Memory`: a native program may import this.
    elabCommand (← `(/-- What becomes of this structure when a version of the canister starts. -/
      $[$vis?:visibility]? def $(mkIdentFrom x (x.getId ++ `structure)) (_ : Unit) : IC.Stable.Structure := $value))
    modifyEnv fun env => stableStates.addEntry env (saved.getString, declared)
  let refuseInitial : CommandElabM Unit := do
    if let some value := value? then throwErrorAt value "a `stable state` begins without entries, so it has no initial value"
  let some type := type? | do
    unless isFormer do throwErrorAt x "a `stable state` needs a type: `stable state {x.getId} : StableMap κ α`"
    refuseInitial
    if let some clause := (moves ++ clauses)[0]? then throwErrorAt clause.stx "without a type the old entries are dropped, so there are no values to convert"
    return ← register (← `(IC.Stable.drop $saved))
  -- The types.
  beforehand do
    let t ← elabStructure type
    let α ← match (← whnfR t).getAppFnArgs with
      | (``StableMap, #[κ, α, _, _]) => do
        requireKey type κ
        requireValue type α
        pure α
      | (``StableSet, #[κ, _]) => do
        requireKey type κ
        if let some clause := clauses[0]? then
          let label := if stx[3].isNone then m!"" else m!"{saved} "
          throwErrorAt clause.stx "the elements of a set are found by their bytes, so they cannot change where they are. Give the new set another name, and \
            copy what `former stable {label}state {x.getId} : …` gives access to"
        pure (mkConst ``Unit)
      | (``StableArray, #[α, _]) => do
        requireValue type α
        pure α
      | _ => do
        let α ← mkFreshExprMVar (some (mkSort 1))
        if (← synthInstance? (← mkAppM ``Stable.Container #[t, α])).isNone then refuseValue x type t value?
        instantiateMVars α
    for clause in clauses do
      let some value := clause.value? | throwErrorAt clause.stx "say what to make of an old value: `from ({clause.old} : {clause.type}) => …`"
      checkClause clause.old clause.type value α
    if h : 0 < moves.size then
      if isFormer then throwErrorAt moves[0].stx "only a `stable state` takes the entries of a `state`, and not a former one"
      if let some other := moves[1]? then throwErrorAt other.stx "there is a clause `from state` already"
      checkMove moves[0].stx moves[0].old moves[0].type moves[0].value? t
  refuseInitial
  -- The clauses.
  let former : Array Term ← clauses.filterMapM fun clause => clause.value?.mapM fun value =>
    `({ Old := $(clause.type), convert := fun ($(clause.old) : $(clause.type)) => $value })
  if let some (clause?, text) := ← beforehand do evaluate (← `(IC.StateCommand.problem? $type [$former,*])) then
    throwErrorAt ((clause?.bind (clauses[·]?)).elim type.raw (·.type.raw)) text
  elabCommand (← `($modifiers:declModifiers initialize $x : $type ← IC.Stable.Container.new))
  if (← get).messages.hasErrors then return
  -- What an upgrade does with it.
  if isFormer then
    register (← `({
      name := $saved
      isFormer := true
      attach := fun
        | none => return none
        | old => some <$> IC.Stable.Container.attach $itself $saved [$former,*] old
      finish := IC.Stable.finishFormer $saved (IC.Stable.Container.isEmpty $itself) (IC.Stable.Container.forget $itself) }))
  else if h : 0 < moves.size then
    let clause := moves[0]
    -- The clause may mention anything that the program can have a name for.
    let inHeap := Name.mkSimple "in the heap"
    let old := clause.old
    discard <| newName modifiers x inHeap
    elabCommand (← `(/-- What the version before had in the heap, until its entries have moved. -/
      $[$vis?:visibility]? former $saved:str state $(mkIdentFrom x (x.getId ++ inHeap)) : $(clause.type)))
    register (← `({
      name := $saved
      attach := fun old => some <$> IC.Stable.Container.attach $itself $saved [$former,*] old
      move := IC.FormerState.moveInto $(fullIdent x (name ++ inHeap)) (fun $old => $(clause.value?.getD old)) $itself }))
  else register (← `({ name := $saved, attach := fun old => some <$> IC.Stable.Container.attach $itself $saved [$former,*] old }))

end IC.StateCommand

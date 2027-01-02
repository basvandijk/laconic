import Lean
import IC.Certified
import IC.StableArray
import IC.StableSet

/-!
The commands `state`, `transient state` and `former state` (`IC.State`), and `certified state` (`IC.Certified`).

What only the compiler runs is in `IC.Meta`. A canister contains the code of a module only if it
uses something of it, and Lean's compiler should not be a part of canisters.
-/

namespace IC

namespace StateCommand
open Lean Parser Elab Command

/-- The words before `state`. They are words only here, and names elsewhere. -/
def certified : Parser := leading_parser nonReservedSymbol "certified" true >> optional strLit
def former : Parser := leading_parser nonReservedSymbol "former" true >> optional strLit
def kind : Parser := optional (nonReservedSymbol "transient" true <|> former)

/-- `state x : T := initial` declares a variable of the canister, which keeps its value between
messages and in upgrades. Instead of `:= initial`, `← action` runs an `IO` action for the initial
value. `transient state` declares one that starts again at every upgrade, and `former state x : T`
gives access to a variable of an earlier version, whose name can also be in `former "name" state x : T`.

Queries can prove what is in a `certified state`. In the hash tree of the canister its label is its name, or the text in
`certified "label" state`. -/
@[command_parser] def state := leading_parser
  Command.declModifiers false >> optional certified >> kind >> nonReservedSymbol "state " true >> ident >>
  optional Term.typeSpec >> optional ((" := " >> termParser) <|> (unicodeSymbol " ← " " <- " >> termParser))

/-- The variables that upgrades save or read, in all modules: the names under which they are saved, and the declarations of
their `Persistent` values. -/
initialize persistentStates : SimplePersistentEnvExtension (String × Name) (Array (String × Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun entries => entries.foldl (· ++ ·) #[] }

/-- The certified variables of all modules, with their labels. -/
initialize certifiedStates : SimplePersistentEnvExtension (String × Name) (Array (String × Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun entries => entries.foldl (· ++ ·) #[] }

/-- The type, and whether it has an instance of a class. -/
private def hasInstance (cls : Name) (type : TSyntax `term) : TermElabM (Expr × Bool) := do
  let t ← Term.elabType type
  Term.synthesizeSyntheticMVarsNoPostponing
  let t ← instantiateMVars t
  if t.hasExprMVar then throwErrorAt type "the type of a variable must be complete"
  return (t, (← Meta.synthInstance? (← Meta.mkAppM cls #[t])).isSome)

private def requireCandidType (type : TSyntax `term) (instead : String) : CommandElabM Unit := runTermElabM fun _ => do
  let (t, ok) ← hasInstance ``CandidType type
  unless ok do
    throwErrorAt type "An upgrade saves this variable as a Candid value, but `{t}` has no `CandidType` instance.\n\n\
      Derive one, or {instead}."

private def requireHashTree (type : TSyntax `term) : CommandElabM Unit := runTermElabM fun _ => do
  let remedy := "For a map use `CertifiedMap`, whose keys are texts, byte arrays, principals, hashes, `UInt32`, `UInt64`, or have an instance of `ToLabel`. \
    For other values `instance : ToHashTree T := .candid` certifies the Candid message, and with `.fields` each field gets a label."
  -- A `CertifiedMap` has the instances of its keys and values in its type, which is none without them.
  let (t, ok) ← try Term.withoutErrToSorry (hasInstance ``ToHashTree type) catch e =>
    let message ← e.toMessageData.toString
    if [``ToHashTree, ``ToLabel].any fun cls => message.contains (toString cls) then throwErrorAt type "{e.toMessageData}\n\n{remedy}" else throw e
  unless ok do
    throwErrorAt type "Clients have to know what stands for this variable in the hash tree, but `{t}` has no `ToHashTree` instance.\n\n{remedy}"

/-- The full name of what a command declares as `x`. -/
def fullName (x : Ident) : CommandElabM Name := do
  -- The parser has said already that the name is missing.
  if x.getId.isAnonymous then throwAbortCommand
  if (`_root_).isPrefixOf x.getId then return x.getId.replacePrefix `_root_ .anonymous
  return (← getCurrNamespace) ++ x.getId

/-- What a command has declared as `x`, or beside it. What the commands of this library declare for `count` is in the namespace `count`, where
the name of a variable could be that of something else. So it is mentioned by its full name. -/
def fullIdent (x : Ident) (name : Name) : Ident := mkIdentFrom x (`_root_ ++ name)

/-- The word `private` before `x`, if it is there. What a command declares beside `x` has it too, so that several modules can have an `x` of
their own. -/
def visibility? (modifiers : TSyntax ``Command.declModifiers) : Option (TSyntax ``Command.visibility) :=
  modifiers.raw[2].getOptional?.map (⟨·⟩)

/-- The compiler's name for what a command is going to declare: `x`, or a part beside it such as `x.persistent`. It has to be free. -/
def newName (modifiers : TSyntax ``Command.declModifiers) (x : Ident) (part : Name := .anonymous) : CommandElabM Name := withRef x do
  -- `initialize` takes none of `protected`, `noncomputable` and `partial`.
  for i in [3, 4, 6] do
    if let some word := modifiers.raw[i].getOptional? then throwErrorAt word "a variable of a canister cannot be `{word}`"
  let visibility ← elabVisibility (visibility? modifiers)
  try applyVisibility { visibility } ((← fullName x) ++ part) catch e =>
    if part.isAnonymous then throw e
    throwError "{e.toMessageData}, and the declaration of `{x.getId}` needs this name as well. Give one of the two another name"

/-- The types of the structures in stable memory. -/
def structures : List Name := [``StableMap, ``StableSet, ``StableArray]

/-- Is one of them a part of the type, also behind an abbreviation? -/
def mentionsStructure (type : Expr) : MetaM Bool := do
  let unfolded ← Meta.transform type (pre := fun e => return .continue (← Meta.whnfR e))
  return (unfolded.find? fun e => structures.any e.isConstOf).isSome

/-- Maps, sets and arrays in stable memory are no values. -/
private def refuseStructure (x : Ident) (type : TSyntax `term) (former : String := "") (isCertified := false) : CommandElabM Unit :=
  runTermElabM fun _ => do
  -- If something else is wrong with the type, that is said where it is used, and once.
  let t? ← withoutModifyingState <| withTheReader Term.Context ({ · with ignoreTCFailures := true }) do
    try some <$> Term.withoutErrToSorry do Meta.whnf (← instantiateMVars (← Term.elabType type)) catch _ => return none
  let some t := t? | return
  if structures.any t.isAppOf then
    if isCertified then throwErrorAt type "A `{t}` is in stable memory, and cannot be certified. A `CertifiedMap`, which is in the heap, can"
    throwErrorAt type "A `{t}` is in stable memory, and has no initial value: `{former}stable state {x.getId} : {t}`"

@[command_elab state] def elabState : CommandElab := fun stx => do
  let modifiers : TSyntax ``Command.declModifiers := ⟨stx[0]⟩
  let isFormer := !stx[2].isNone && stx[2][0].isOfKind ``former
  let kind := if stx[2].isNone then "state" else if isFormer then "former" else "transient"
  let x : Ident := ⟨stx[4]⟩
  let type? : Option Term := if stx[5].isNone then none else some ⟨stx[5][0][1]⟩
  let value? : Option (Bool × Term) := if stx[6].isNone then none else
    some (stx[6][0].getAtomVal.trimAscii.toString == ":=", ⟨stx[6][1]⟩)
  -- The name under which it is saved is the full name of the declaration, or the one that a former variable says it had.
  let name ← fullName x
  let saved : StrLit := ((if isFormer then stx[2][0][1].getOptional? else none).map (⟨·⟩)).getD (Syntax.mkStrLit (Candid.Derive.textOfName name))
  -- And that is its label, if it is certified and has no other. But clients know nothing of the marks around a name like `«my names»`, so there it has none.
  let label? : Option StrLit := if stx[1].isNone then none else
    some ((stx[1][0][1].getOptional?.map (⟨·⟩)).getD (Syntax.mkStrLit (Candid.Derive.textOfName name (marks := false))))
  let itself := fullIdent x name
  let vis? := visibility? modifiers
  let declared ← newName modifiers x
  let register (value : Term) : CommandElabM Unit := do
    let persistent ← newName modifiers x `persistent
    elabCommand (← `(/-- How upgrades treat this variable. -/
      $[$vis?:visibility]? def $(mkIdentFrom x (x.getId ++ `persistent)) : IC.Persistent := $value))
    modifyEnv fun env => persistentStates.addEntry env (saved.getString, persistent)
  if kind == "former" then
    if value?.isSome then throwErrorAt stx[6] "a former variable has no initial value"
    if label?.isSome then throwErrorAt stx[1] "a former variable cannot be certified"
    -- Without a type nothing is declared as `x`, only beside it.
    let some type := type? | return ← register (← `(IC.FormerState.dropped $saved))
    refuseStructure x type "former "
    requireCandidType type "leave out the type to drop the saved value"
    elabCommand (← `($modifiers:declModifiers initialize $x : IC.FormerState $type ← IC.FormerState.new))
    if (← getEnv).contains declared then register (← `(IC.FormerState.persistent $itself $saved))
    return
  let some type := type? | throwErrorAt x "a variable needs a type: `state {x.getId} : T := …`"
  refuseStructure x type (isCertified := label?.isSome)
  if label?.isSome then requireHashTree type
  let (stateType, new, upgrades) : Term × Term × Term ← match label? with
    | none => pure (← `(IC.State $type), ← `(IC.State.new), ← `(IC.State.persistent $itself $saved))
    | some label => pure (← `(IC.CertifiedState $type), ← `(IC.CertifiedState.new $label), ← `(IC.CertifiedState.persistent $itself $saved))
  let some (pure, value) := value? | throwErrorAt x "a variable needs an initial value: `state {x.getId} : T := …`"
  if kind == "state" then requireCandidType type "declare it as `transient state` if it may start again at every upgrade"
  if pure then
    -- The value may mention what the program calls `initial`.
    let part := Name.mkSimple "initial value"
    let initialName ← newName modifiers x part
    let initial := mkIdentFrom x (x.getId ++ part)
    elabCommand (← `(/-- The initial value of this variable. -/ $[$vis?:visibility]? def $initial : $type := $value))
    if (← getEnv).contains initialName then
      elabCommand (← `(section
        local instance : Nonempty $type := ⟨$initial⟩
        $modifiers:declModifiers initialize $x : $stateType ← ($new $initial)
        end))
  else
    elabCommand (← `($modifiers:declModifiers initialize $x : $stateType ←
      (do let initial ← ($value : IO $type); ($new initial))))
  unless (← getEnv).contains declared do return
  if kind == "state" then register upgrades
  if let some label := label? then modifyEnv fun env => certifiedStates.addEntry env (label.getString, declared)

end StateCommand

end IC

import Lean
import IC.Certified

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
def kind : Parser := optional (nonReservedSymbol "transient" true <|> nonReservedSymbol "former" true)

/-- `state x : T := initial` declares a variable of the canister, which keeps its value between
messages and in upgrades. Instead of `:= initial`, `← action` runs an `IO` action for the initial
value. `transient state` declares one that starts again at every upgrade, and `former state x : T`
gives access to a variable of an earlier version.

Queries can prove what is in a `certified state`. In the hash tree of the canister its label is its name, or the text in
`certified "label" state`. -/
@[command_parser] def state := leading_parser
  Command.declModifiers false >> optional certified >> kind >> nonReservedSymbol "state " true >> ident >>
  optional Term.typeSpec >> optional ((" := " >> termParser) <|> (unicodeSymbol " ← " " <- " >> termParser))

/-- The variables that upgrades save or read, in all modules: the declarations of their
`Persistent` values. -/
initialize persistentStates : SimplePersistentEnvExtension Name (Array Name) ←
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

/-- What a command has declared as `x`, or beside it. What the commands of this library declare for `count` is in the namespace `count`, where
the name of a variable could be that of something else. So it is mentioned by its full name. -/
def fullIdent (x : Ident) (name : Name) : Ident := mkIdentFrom x (`_root_ ++ name)

@[command_elab state] def elabState : CommandElab := fun stx => do
  let modifiers : TSyntax ``Command.declModifiers := ⟨stx[0]⟩
  let kind := if stx[2].isNone then "state" else (stx[2][0].getAtomVal.trimAscii).toString
  let x : Ident := ⟨stx[4]⟩
  let type? : Option Term := if stx[5].isNone then none else some ⟨stx[5][0][1]⟩
  let value? : Option (Bool × Term) := if stx[6].isNone then none else
    some (stx[6][0].getAtomVal.trimAscii.toString == ":=", ⟨stx[6][1]⟩)
  -- The name under which it is saved is the full name of the declaration, as Lean writes it. If that needs marks, as in
  -- `«my names»`, they have to stay, because canisters have saved variables with them.
  let space ← getCurrNamespace
  let name := if (`_root_).isPrefixOf x.getId then x.getId.replacePrefix `_root_ .anonymous else space ++ x.getId
  let saved := Syntax.mkStrLit (toString name)
  -- And that is its label, if it is certified and has no other. But clients know nothing of the marks, so there it has none.
  let label? : Option StrLit := if stx[1].isNone then none else
    some ((stx[1][0][1].getOptional?.map (⟨·⟩)).getD (Syntax.mkStrLit (name.toString (escape := false))))
  let persistent := mkIdentFrom x (x.getId ++ `persistent)
  let itself := fullIdent x name
  let register (value : Term) : CommandElabM Unit := do
    elabCommand (← `(/-- How upgrades treat this variable. -/ def $persistent : IC.Persistent := $value))
    modifyEnv fun env => persistentStates.addEntry env (name ++ `persistent)
  if kind == "former" then
    if value?.isSome then throwErrorAt stx[6] "a former variable has no initial value"
    if label?.isSome then throwErrorAt stx[1] "a former variable cannot be certified"
    let type := type?.getD (← `(IC.Reserved))
    requireCandidType type "leave out the type to drop the saved value"
    elabCommand (← `($modifiers:declModifiers initialize $x : IC.FormerState $type ← IC.FormerState.new))
    register (← `(IC.FormerState.persistent $itself $saved))
    return
  let some type := type? | throwErrorAt x "a variable needs a type: `state {x.getId} : T := …`"
  if label?.isSome then requireHashTree type
  let (stateType, new, upgrades) : Term × Term × Term ← match label? with
    | none => pure (← `(IC.State $type), ← `(IC.State.new), ← `(IC.State.persistent $itself $saved))
    | some label => pure (← `(IC.CertifiedState $type), ← `(IC.CertifiedState.new $label), ← `(IC.CertifiedState.persistent $itself $saved))
  let some (pure, value) := value? | throwErrorAt x "a variable needs an initial value: `state {x.getId} : T := …`"
  if kind == "state" then requireCandidType type "declare it as `transient state` if it may start again at every upgrade"
  if pure then
    -- The value may mention what the program calls `initial`.
    let initialName := Name.mkSimple "initial value"
    let initial := mkIdentFrom x (x.getId ++ initialName)
    elabCommand (← `(/-- The initial value of this variable. -/ def $initial : $type := $value))
    if (← getEnv).contains (name ++ initialName) then
      elabCommand (← `(section
        local instance : Nonempty $type := ⟨$initial⟩
        $modifiers:declModifiers initialize $x : $stateType ← ($new $initial)
        end))
  else
    elabCommand (← `($modifiers:declModifiers initialize $x : $stateType ←
      (do let initial ← ($value : IO $type); ($new initial))))
  let env ← getEnv
  let some declared := [name, mkPrivateName env name].find? env.contains | return
  if kind == "state" then register upgrades
  if let some label := label? then modifyEnv fun env => certifiedStates.addEntry env (label.getString, declared)

end StateCommand

end IC

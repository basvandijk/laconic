/-
The commands `state`, `transient state` and `former state` (`IC.State`).

What only the compiler runs is in `IC.Meta`. A canister contains the code of a module only if it
uses something of it, and Lean's compiler should not be a part of canisters.
-/
import Lean
import IC.State

namespace IC

namespace StateCommand
open Lean Parser Elab Command

/-- The words before `state`. They are words only here, and names elsewhere. -/
def kind : Parser := optional (nonReservedSymbol "transient" true <|> nonReservedSymbol "former" true)

/-- `state x : T := initial` declares a variable of the canister, which keeps its value between
messages and in upgrades. Instead of `:= initial`, `← action` runs an `IO` action for the initial
value. `transient state` declares one that starts again at every upgrade, and `former state x : T`
gives access to a variable of an earlier version. -/
@[command_parser] def state := leading_parser
  Command.declModifiers false >> kind >> nonReservedSymbol "state " true >> ident >>
  optional Term.typeSpec >> optional ((" := " >> termParser) <|> (unicodeSymbol " ← " " <- " >> termParser))

/-- The variables that upgrades save or read, in all modules: the declarations of their
`Persistent` values. -/
initialize persistentStates : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun entries => entries.foldl (· ++ ·) #[] }

private def requireCandidType (type : TSyntax `term) (instead : String) : CommandElabM Unit := runTermElabM fun _ => do
  let t ← Term.elabType type
  Term.synthesizeSyntheticMVarsNoPostponing
  let t ← instantiateMVars t
  if t.hasExprMVar then throwErrorAt type "the type of a variable must be complete"
  if (← Meta.synthInstance? (← Meta.mkAppM ``CandidType #[t])).isNone then
    throwErrorAt type "An upgrade saves this variable as a Candid value, but `{t}` has no `CandidType` instance.\n\n\
      Derive one, or {instead}."

@[command_elab state] def elabState : CommandElab := fun stx => do
  let modifiers : TSyntax ``Command.declModifiers := ⟨stx[0]⟩
  let kind := if stx[1].isNone then "state" else (stx[1][0].getAtomVal.trimAscii).toString
  let x : Ident := ⟨stx[3]⟩
  let type? : Option Term := if stx[4].isNone then none else some ⟨stx[4][0][1]⟩
  let value? : Option (Bool × Term) := if stx[5].isNone then none else
    some (stx[5][0].getAtomVal.trimAscii.toString == ":=", ⟨stx[5][1]⟩)
  -- The name under which it is saved is the full name of the declaration.
  let space ← getCurrNamespace
  let name := if (`_root_).isPrefixOf x.getId then x.getId.replacePrefix `_root_ .anonymous else space ++ x.getId
  let saved := Syntax.mkStrLit (toString name)
  let persistent := mkIdentFrom x (x.getId ++ `persistent)
  let register (value : Term) : CommandElabM Unit := do
    elabCommand (← `(/-- How upgrades treat this variable. -/ def $persistent : IC.Persistent := $value))
    modifyEnv fun env => persistentStates.addEntry env (name ++ `persistent)
  if kind == "former" then
    if value?.isSome then throwErrorAt stx[5] "a former variable has no initial value"
    let type := type?.getD (← `(IC.Reserved))
    requireCandidType type "leave out the type to drop the saved value"
    elabCommand (← `($modifiers:declModifiers initialize $x : IC.FormerState $type ← IC.FormerState.new))
    register (← `(IC.FormerState.persistent $x $saved))
    return
  let some type := type? | throwErrorAt x "a variable needs a type: `state {x.getId} : T := …`"
  let some (pure, value) := value? | throwErrorAt x "a variable needs an initial value: `state {x.getId} : T := …`"
  if kind == "state" then requireCandidType type "declare it as `transient state` if it may start again at every upgrade"
  if pure then
    let initial := mkIdentFrom x (x.getId ++ `initial)
    elabCommand (← `(/-- The initial value of this variable. -/ def $initial : $type := $value))
    if (← getEnv).contains (name ++ `initial) then
      elabCommand (← `(section
        local instance : Nonempty $type := ⟨$initial⟩
        $modifiers:declModifiers initialize $x : IC.State $type ← IC.State.new $initial
        end))
  else
    elabCommand (← `($modifiers:declModifiers initialize $x : IC.State $type ←
      (do let initial ← ($value : IO $type); IC.State.new initial)))
  let env ← getEnv
  if kind == "state" && (env.contains name || env.contains (mkPrivateName env name)) then register (← `(IC.State.persistent $x $saved))

end StateCommand

end IC

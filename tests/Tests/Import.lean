/-
Checks of `import_candid`, of the code that `lake exe ic import` writes, and of `IC.Management`: what
they declare for a `.did` file has the types that the file has according to the reference implementation, and
their calls know which methods are queries. And each function of `IC.Management` calls the method that it is named after.

This has the commands. `Tests.Import.Management`, `Tests.Import.Examples`, `Tests.Import.Icrc3`,
`Tests.Import.Names`, `Tests.Import.Large` and `Tests.Import.Comments` use them, and the checks run when
these are compiled.
-/
import Lean
import IC.Meta.Import
import Tests.Same

namespace Tests.Import

open Lean Elab Command Meta IC IC.Candid

private unsafe def evaluateUnsafe (e : Expr) : MetaM Ty := do evalExpr Ty (mkConst ``Ty) (← instantiateMVars e)
@[implemented_by evaluateUnsafe] private opaque evaluate (e : Expr) : MetaM Ty

/-- The signature of the method that the type `α → … → Call β` of a function is for, without those
parameters that only say how to make the call. -/
private partial def signature (type : Expr) : MetaM Expr := do
  match type with
  | .forallE name t b i =>
    if name == `cycles || name == `expected then signature b
    else return .forallE name t (← signature b) i
  | .app (.const ``Call _) t => return t
  | t => throwError "a function that does not give a call, but{indentExpr t}"

private def read (file : TSyntax `str) : CommandElabM (String × Candid.Did.Files) := do
  IC.Import.readFiles (((System.FilePath.mk (← getFileName)).parent.getD ".") / file.getString)

/-- What a file says, as the reference implementation reads it. -/
private def interfaceOf (file : TSyntax `str) : CommandElabM Candid.Did.Interface := do
  let (text, files) ← read file
  IO.ofExcept (Candid.Did.checkDescriptionIn files text)

private def closed (interface : Candid.Did.Interface) (slot : Candid.Slot) : ClosedType :=
  ⟨interface.table.raw.entries.map .ofComposite, slot⟩

/-- For the comparison Lean may look for more instances than the imported code can count on. -/
private def withLargeTypes (scope : Scope) : Scope := { scope with opts := Meta.synthInstance.maxSize.set scope.opts 1000 }

/-- What a field of the call is that a function makes, such as the name of its method. -/
private def fieldOfCall (function field : Name) : MetaM Expr := do
  forallTelescopeReducing (← getConstInfo function).type fun args _ => withTransparency .all do whnf (← mkAppM field #[mkAppN (mkConst function) args])

/-- Compares functions with the methods in a file. `find` has the name of the function for a method, and its type
as that of a Lean function from arguments to a `Call`. Gives the numbers of methods that are the same,
and of those that have no function. -/
private def compareMethods (file : TSyntax `str) (interface : Candid.Did.Interface) (find : String → CommandElabM (Option (Name × Expr))) :
    CommandElabM (Nat × Nat) := do
  let mut found := 0
  let mut missing := 0
  let some (_, .ref i) := interface.service | return (0, 0)
  let some (.service methods) := interface.table.lookup? i | return (0, 0)
  for (method, slot) in methods do
    let .ref j := slot | throwError "unreachable"
    let some (.func _ _ annotations) := interface.table.lookup? j | throwError "unreachable"
    let some (function, type) ← find method | missing := missing + 1; continue
    let kind := if annotations.contains .query then ``MethodKind.query else if annotations.contains .compositeQuery then ``MethodKind.compositeQuery
      else if annotations.contains .oneway then ``MethodKind.oneway else ``MethodKind.update
    let actual ← liftTermElabM do evaluate (← mkAppOptM ``IC.Signature.type #[mkConst kind, ← signature type, none])
    unless same actual.closed (closed interface slot) do throwErrorAt file "the method {method} has another type"
    let isQuery ← liftTermElabM (fieldOfCall function ``Call.isQuery)
    unless isQuery.isConstOf (if annotations.any (· != .oneway) then ``true else ``false) do
      throwErrorAt file "whether the method {method} is a query: the function `{function}` says{indentExpr isQuery}"
    found := found + 1
  return (found, missing)

elab "compare_import " name:ident file:str omitted:(num)? : command => withScope withLargeTypes do
  let interface ← interfaceOf file
  let (text, files) ← read file
  let around := (← getCurrNamespace).components.map (·.toString (escape := false))
  let names := (← IO.ofExcept (IC.Import.generate name.getId.toString text files (around := around))).types
  let name := (← getCurrNamespace) ++ name.getId
  let mut compared := 0
  let mut missing := 0
  for (candid, slot) in interface.types do
    let some type := names.lookup candid | missing := missing + 1; continue
    let type := name ++ type.toName
    let actual ← liftTermElabM do evaluate (← mkAppOptM ``IC.CandidType.type #[mkConst type, none])
    unless same actual.closed (closed interface slot) do throwErrorAt file "{candid}: {type} is another type"
    compared := compared + 1
  let (found, without) ← compareMethods file interface fun method => do
    -- The name can have apostrophes at the end, so this looks for the function that calls the method.
    let env ← getEnv
    let functions := (List.range 4).filterMap fun n => env.find? (name ++ .mkSimple (method.pushn '\'' n))
    let some function := functions.find? fun f => f.value?.any fun value => (value.find? (· == .lit (.strVal method))).isSome | return none
    let .forallE _ self type _ := function.type | return none
    unless self.isConstOf name do throwErrorAt file "the function for {method} is one of{indentExpr self}\nand not of the canister"
    return some (function.name, type)
  let expected := (omitted.map (·.getNat)).getD 0
  unless missing + without == expected do
    throwErrorAt file "{missing + without} types and methods are left out, and not {expected}"
  if compared + found + expected == 0 then throwErrorAt file "nothing was compared"

/-- `check_import Name "file.did"` imports the file, and compares every type and method. A number at
the end says how many there are that Lean cannot express. -/
syntax "check_import " ident str (num)? : command
macro_rules
  | `(check_import $name $file $[$omitted]?) => `(import_candid $name from $file:str
      compare_import $name $file $[$omitted]?)

/-- Elaborates the code that `lake exe ic import` writes for a file. -/
elab "import_text " name:ident file:str : command => do
  let (text, files) ← read file
  let around := (← getCurrNamespace).components.map (·.toString (escape := false))
  let output ← IO.ofExcept (IC.Import.generate name.getId.toString text files (around := around))
  let input := Parser.mkInputContext s!"section\nopen IC\n{output.text}end\n" file.getString
  let mut state : Parser.ModuleParserState := {}
  repeat
    let scope := (← get).scopes.head!
    let (command, next, messages) := Parser.parseCommand input
      { env := ← getEnv, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls } state {}
    if messages.hasErrors then throwErrorAt file "this is not Lean: {← messages.toList.mapM (·.toString)}"
    if Parser.isTerminalCommand command then break
    state := next
    elabCommand command

/-- `check_text Name "file.did"` checks the code that `lake exe ic import` writes, as `check_import` does it for
`import_candid`. -/
syntax "check_text " ident str (num)? : command
macro_rules
  | `(check_text $name $file $[$omitted]?) => `(import_text $name $file
      compare_import $name $file $[$omitted]?)

/-- `check_functions Name "file.did" n` compares the functions in a namespace with the methods of the
file: `rawRand` must have the type of `raw_rand`, and call it. `n` of the methods have no function. -/
elab "check_functions " name:ident file:str omitted:num : command => do
  let interface ← interfaceOf file
  let (found, missing) ← compareMethods file interface fun method => do
    let function := (IC.Import.typeName method).decapitalize
    let some info := (← getEnv).find? (name.getId ++ .mkSimple function) | return none
    let called ← liftTermElabM (fieldOfCall info.name ``Call.method)
    unless called == mkStrLit method do throwErrorAt file "`{function}` calls {called}, and not {mkStrLit method}"
    return some (info.name, info.type)
  unless missing == omitted.getNat do throwErrorAt file "{missing} methods have no function, and not {omitted.getNat}"
  if found == 0 then throwErrorAt file "nothing was compared"

/-- Checks a file without its warnings, which say what is left out. -/
macro "check_example " name:ident file:str omitted:(num)? : command => do
  let omitted := omitted.getD (quote 0)
  `(#guard_msgs(drop warning) in check_import $name $file $omitted)

end Tests.Import

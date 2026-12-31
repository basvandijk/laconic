import IC.Import
import IC.Call
import IC.Candid.Derive

/-!
`import_candid`: another canister's interface, from its `.did` file, as a part of a Lean file.

    /-- The ledger of ICP. -/
    import_candid Ledger from "ledger.did"

    def icp : Ledger := ⟨principal! "ryjl3-tyaaa-aaaaa-aaaba-cai"⟩

    @[update] def balance (account : Ledger.Account) : Update Nat := do
      await (icp.icrc1_balance_of account)

`IC.Import` has more about the code that this makes. `lake exe ic import ledger.did` writes the same
code to a file, to read, or to have instead.
-/

namespace IC.Import

open Lean Elab Command

/-- `import_candid Name from "file.did"` declares the types of the interface in the file, in the
namespace `Name`, and a structure `Name` for a canister with the interface, with functions that call
its methods. As for other declarations, the name can have several parts. A comment before the command
is that of the structure. If the file has no service, there is only the namespace. The file is found
relative to this one. Lean does not notice when it changes: in a `lean_lib` of a `lakefile.toml`,
`needs` can name it as an `input_file`. -/
syntax (name := import_candid) (docComment)? "import_candid " ident &" from " str : command

/-- The same syntax with another place. -/
private partial def relocate (info : SourceInfo) : Syntax → Syntax
  | .node _ kind arguments => .node info kind (arguments.map (relocate info))
  | .atom _ value => .atom info value
  | .ident _ raw value resolved => .ident info raw value resolved
  | .missing => .missing

/-- The full name of what is declared here with this name. -/
def fullName (name : Name) : CommandElabM Name := do
  if name.getRoot == rootNamespace then return name.replacePrefix rootNamespace .anonymous
  return (← getCurrNamespace) ++ name

/-- Declares the interface that is described in `text`, as `import_candid name from source` does for a file. `comment` is that before the command, and
`path` is what errors call the description. `installation?` is that of `generate`. Gives the full name of the interface too. -/
def declareInterface (comment name source : Syntax) (path text : String) (files : _root_.Candid.Did.Files) (installation? : Option Path := none) :
    CommandElabM (Output × Name) := do
  -- `import_candid A.B` is like `import_candid B` in `namespace A`.
  let root ← fullName name.getId
  let .str around base := root | throwErrorAt name "`{name.getId}` is not a name for a type"
  let tokens := Parser.getTokenTable (← getEnv)
  let output ← match generate base text files (inFull := true) (reserved := fun word => (tokens.find? word).isSome)
      (around := around.components.map (·.toString (escape := false))) installation? with
    | .ok output => pure output
    | .error e => throwErrorAt source "{path}: {e}"
  if output.hasStructure && (← getEnv).contains root then
    throwErrorAt name "`{root}` has already been declared. Choose another name for the import, or one in a namespace, such as `{Name.str `Canisters base}`"
  let info := SourceInfo.fromRef name (canonical := true)
  -- All names in the code are in full, and no namespace is open. Otherwise Lean could find two instances `instBEqError`: the one that
  -- it derives, and that of `IC`. `open scoped` is for the instance `Repr ByteArray`.
  let input := Parser.mkInputContext s!"section\nopen scoped _root_.IC\n{output.text}end\n" path
  withScope ({ · with currNamespace := around, openDecls := [] }) do
    let mut state : Parser.ModuleParserState := {}
    -- The structure is the first declaration.
    let mut first := output.hasStructure
    repeat
      let scope := (← get).scopes.head!
      let (command, state', messages) := Parser.parseCommand input
        { env := ← getEnv, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls } state {}
      if messages.hasErrors then
        throwErrorAt source "{path}: unreachable: the generated code is not Lean: {← messages.toList.mapM (·.toString)}"
      if Parser.isTerminalCommand command then break
      state := state'
      let command := relocate info command
      -- The comment before the command is that of the structure.
      let command := if first && command.isOfKind ``Parser.Command.declaration && comment.getNumArgs > 0
        then command.modifyArg 0 (·.setArg 0 comment) else command
      if command.isOfKind ``Parser.Command.declaration then first := false
      elabCommand command
  for (what, reason) in output.omitted do logWarningAt source m!"{what} is left out: {reason}"
  if comment.getNumArgs > 0 && !output.hasStructure then
    logWarningAt comment m!"this comment is left out: the file has no service, so `{name.getId}` is only a namespace, and Lean has no comments for those"
  return (output, root)

@[command_elab «import_candid»] def elabImportCandid : CommandElab := fun stx => do
  let some path := stx[4].isStrLit? | throwUnsupportedSyntax
  let file := ((System.FilePath.mk (← getFileName)).parent.getD ".") / path
  let (text, files) ← try readFiles file catch e => throwErrorAt stx[4] e.toMessageData
  discard <| declareInterface stx[0] stx[2] stx[4] path text files

end IC.Import

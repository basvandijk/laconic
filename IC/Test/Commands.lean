import Lean
import IC.Meta.Import
import IC.Test.Basic

/-!
The commands of tests: `import_canister`, `test` and `check`.

`test` writes a definition whose steps say where they are, so that a failure can show the line, the text of the step and the variables in it. It also
notes the test for the program that runs it, with the canisters that it uses. And it refuses some slips which Lean would accept, or
of which it would say something that is hard to understand.
-/

namespace IC.Test.Internal

open Lean Elab Command

/-! ## `import_canister` -/

/-- The interface of a canister, from the compiled file of its main module. -/
private def interfaceOfModule (module : Name) : IO String := do
  let missing {α} : IO α := throw <| .userError <| match module with
    | .str module "lean" => s!"this has to be the name of a module, and not that of its file: `{module}`"
    | _ => s!"`{module}` is not compiled. If it is a file of this project, the library with the tests needs the library that it belongs to, \
      and the lakefile has to say so, as in: needs = [\"{module}\"]. If it does, and Lake uses its artifact cache, the lakefile \
      also needs this at its beginning: restoreAllArtifacts = true"
  let some file ← try some <$> findOLean module catch _ => pure none | missing
  unless ← file.pathExists do missing
  let (data, _) ← readModuleData file
  let metadata? := (data.constNames.idxOf? `IC.Exported.metadata).bind (data.constants[·]?) |>.bind (·.value?)
  -- `export_canister` writes it as `String.toUTF8 "…"`.
  let text? := metadata?.bind (·.find? fun e => e.isAppOfArity ``String.toUTF8 1 && e.appArg! matches .lit (.strVal _))
  let some (.app _ (.lit (.strVal text))) := text? | throw <| .userError s!"`{module}` is not the main file of a canister: it has no `export_canister`"
  return text

/-- The programs that `import_canister` has declared: their names, and what they are. The runner builds those that a test refers to. -/
initialize programs : SimplePersistentEnvExtension (Name × Program) (NameMap Program) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun all (name, program) => all.insert name program
    addImportedFn := fun entries => entries.foldl (init := {}) fun all entries =>
      entries.foldl (init := all) fun all (name, program) => all.insert name program }

/-- `import_canister Name from Module` declares the interface of a canister of this project, as `import_candid`
does, and what tests need to install it. `Module` is the main file of the canister. `Name.wasm32` and `Name.wasm64`
are the canister with 32-bit and with 64-bit addresses, for tests that need a certain one:
`deploy Name (program := Name.wasm64)`.

Each canister has types of its own: `Shop.Account` is not `Ledger.Account`, even if both are the same in Candid. `{ account with }` makes one of the
other. With `(untyped := true)` at the end there are no Lean types and functions, which take long to compile if there are many. Then the tests call the
methods with `ask`, and `deploy` takes a message, such as `encodeCandid "Gold"`, if the canister has arguments. -/
syntax (name := importCanister) (docComment)? "import_canister " ident &" from " ident (" (" &"untyped" " := " &"true" ")")? : command

/-- `import_canister Name from "file.did" "file.wasm"` is for a canister that is not a part of this project, whatever it was written in. The
module can be compressed (`.wasm.gz`). Both files are found relative to this one. The rest is as for a canister of this project. -/
syntax (name := importForeign) (docComment)? "import_canister " ident &" from " str (ppSpace str)? (" (" &"untyped" " := " &"true" ")")? : command

/-- The name of something that these commands declare besides the interface `name`. It has two parts more, and that of a method only one. -/
private def ownName (name : Name) (word : String) : Name := name ++ `_test ++ .mkSimple word

private def ownPath : Import.Path := ["_test", "arguments"]

/-- Says in which answers there is an error: `Result` of Motoko is `variant { ok; err }`, and so no `Except`, and neither is one that refers to itself.
An error that nobody looks at is one too. -/
private def declareAnswers (name : Ident) (output : Import.Output) (root : Name) : CommandElabM Unit := do
  for (type, constructors) in output.variants do
    unless constructors.any (·.toLower == "ok") do continue
    let some error := constructors.find? (·.toLower == "err") | continue
    -- Lean would call all of them the same, and then files with two canisters could not be imported together.
    let id := mkIdentFrom name (ownName name.getId s!"answer {type}")
    let type := (type.splitOn ".").foldl .str root
    elabCommand (← `(instance $id:ident : IC.Test.Internal.Answer $(mkCIdent type) := ⟨fun answer => match answer with
      | $(mkCIdent (type.str error)) .. => some ((IC.Test.Internal.Shown.text? answer).getD $(quote error))
      | _ => none⟩))

/-- What a canister is installed with. `known` says whether that has a Lean type. If not, it is a message. -/
private def declareInstallation (name : Ident) (root : Name) (parameters : Nat) (known : Bool) : CommandElabM Unit := do
  let id := mkIdentFrom name (ownName name.getId "installation")
  let encode : Term ← if parameters == 0 then `(fun (_ : Unit) => IC.Test.Internal.noValues)
    else if known then pure (mkIdentFrom name (ownPath.foldl .str name.getId)) else `(fun (message : ByteArray) => message)
  -- Lean finds the type out, which is that of a tuple if there are several.
  elabCommand (← `(@[reducible, instance] def $id := IC.Test.Installation.mk (C := $(mkCIdent root)) $encode))

/-- How to install a canister. Its type is there already, with the full name `root`. -/
private def declareProgram (name : Ident) (root : Name) (program : Program) (widths : Bool) : CommandElabM Unit := do
  let define (rest : Name) (program : Program) : CommandElabM Ident := do
    let id := mkIdentFrom name (name.getId ++ rest)
    elabCommand (← `(def $id : IC.Test.Program :=
      { name := $(quote program.name), main? := $(quote program.main?), wasm64? := $(quote program.wasm64?), file := $(quote program.file),
        description? := $(quote program.description?), did := $(quote program.did), files := $(quote program.files) }))
    modifyEnv (programs.addEntry · (root ++ rest, program))
    return id
  let usual ← define (ownName .anonymous "program") program
  elabCommand (← `(@[reducible] instance $(mkIdentFrom name (ownName name.getId "canister")):ident : IC.Test.Canister $(mkCIdent root) where
    program := $usual
    ofId id := { canister := id }
    id c := c.canister))
  if widths then for (word, wasm64) in [(`wasm32, false), (`wasm64, true)] do
    -- A method can have this name.
    unless (← getEnv).contains (root ++ word) do discard <| define word { program with wasm64? := some wasm64 }

/-- A canister without Lean types. -/
private def declareUntyped (comment? : Option Syntax) (name : Ident) (source : Syntax) (program : Program) : CommandElabM Unit := do
  let comment? : Option (TSyntax ``Parser.Command.docComment) := comment?.map (⟨·⟩)
  elabCommand (← `($[$comment?]? structure $name where $(mkIdent `canister):ident : IC.Principal deriving Repr, BEq, Inhabited))
  let .ok { service := some service, .. } := _root_.Candid.Did.checkDescriptionIn program.files program.did | throwErrorAt source "{source} has no service"
  let root ← Import.fullName name.getId
  declareInstallation name root (service.1.getD []).length (known := false)
  declareProgram name root program (widths := program.main?.isSome)

@[command_elab importCanister] def elabImportCanister : CommandElab := fun stx => do
  let module := stx[4].getId
  let name : Ident := ⟨stx[2]⟩
  let text ← try interfaceOfModule module catch e => throwErrorAt stx[4] e.toMessageData
  let program : Program := { name := name.getId.toString, main? := some module.toString, did := text }
  unless stx[5].isNone do return ← declareUntyped stx[0].getOptional? name stx[4] program
  let (output, root) ← Import.declareInterface stx[0] stx[2] stx[4] s!"the interface of {module}" text [] (some ownPath)
  unless output.hasStructure do throwErrorAt stx[4] "`{module}` has no service"
  declareAnswers name output root
  declareInstallation name root output.parameters ((← getEnv).contains (ownPath.foldl .str root))
  declareProgram name root program (widths := true)

@[command_elab importForeign] def elabImportForeign : CommandElab := fun stx => do
  let name : Ident := ⟨stx[2]⟩
  let some did := stx[4].isStrLit? | throwUnsupportedSyntax
  if stx[5].isNone then throwErrorAt stx[4] "write the module of a canister of this project without quotes, as in `import_canister {name} from Main`. \
    Any other canister has two files here: its `.did` file, and its WebAssembly module"
  let some wasm := stx[5][0].isStrLit? | throwUnsupportedSyntax
  let directory := (System.FilePath.mk (← getFileName)).parent.getD "."
  let (text, files, hash) ← try describe (directory / did) catch e => throwErrorAt stx[4] e.toMessageData
  unless ← (directory / wasm).pathExists do throwErrorAt stx[5] "{directory / wasm} does not exist"
  let program : Program := { name := name.getId.toString, file := ((← getMainModule).toString, wasm), description? := some (did, hash), did := text, files }
  unless stx[6].isNone do return ← declareUntyped stx[0].getOptional? name stx[4] program
  let (output, root) ← Import.declareInterface stx[0] stx[2] stx[4] did text files (some ownPath)
  unless output.hasStructure do throwErrorAt stx[4] "{did} has no service, so there is no canister to install"
  declareAnswers name output root
  declareInstallation name root output.parameters ((← getEnv).contains (ownPath.foldl .str root))
  declareProgram name root program (widths := false)

/-! ## `check` -/

/-- Where a piece of code is. It takes a position and not the code itself: in a `do` block each `(← …)` in what a macro makes
is executed, so a macro that repeats the code repeats its messages. -/
syntax (name := placeAt) "place_at% " num : term
@[term_elab placeAt] def elabPlaceAt : Term.TermElab := fun stx type? => do
  let line := ((← getFileMap).toPosition ⟨stx[1].toNat⟩).line
  Term.elabTerm (← `(({ module := $(quote (← getMainModule).toString), line := $(quote line) } : IC.Test.Internal.Place))) type?

/-- A piece of the file, on one line. -/
def sourceOf (first last : String.Pos.Raw) : CoreM String := do
  return " ".intercalate ((((String.Pos.Raw.extract (← getFileMap).source first last).splitOn "\n").map (·.trimAscii.toString)).filter (!·.isEmpty))
/-- `source_at% first last` is the piece between these positions as a text. -/
syntax (name := sourceAt) "source_at% " num num : term
@[term_elab sourceAt] def elabSourceAt : Term.TermElab := fun stx _ => return toExpr (← sourceOf ⟨stx[1].toNat⟩ ⟨stx[2].toNat⟩)

/-- What this gives, or nothing if there is an error. (Lean notes some errors and goes on.) -/
private def tryTerm (act : TermElabM Expr) : TermElabM (Option Expr) := do
  let state ← saveState
  let messages ← Core.getAndEmptyMessageLog
  let e? ← try some <$> Term.withoutErrToSorry act catch _ => pure none
  let new ← Core.getMessageLog
  if e?.isSome && !new.hasErrors then Core.setMessageLog (messages ++ new); return e?
  state.restore
  Core.setMessageLog messages
  return none

private def hasDefault : Expr → Bool
  | .forallE _ type rest _ => type.isOptParam || type.isAutoParam || hasDefault rest
  | _ => false

/-- `values_of% [x, y.z]` are the names and values of those of these that are variables here and can be shown. Of `y.contains`, which is a
function, it shows `y`, and so of `y.extract`, which could do without its arguments, of `y.isEmpty`, since `false` says little, and of `y.back!`: a
check that has not come to this may have had a reason. -/
syntax (name := valuesOf) "values_of% " "[" ident,* "]" : term
@[term_elab valuesOf] def elabValuesOf : Term.TermElab := fun stx type? => do
  let mut seen : Array Name := #[]
  let mut values : Array Term := #[]
  for id in stx[2].getSepArgs do
    let some (_, fields) ← Lean.resolveLocalName id.getId | continue
    for i in [0:fields.length + 1] do
      let name := i.fold (init := id.getId) fun _ _ name => name.getPrefix
      if name.components.any (·.toString.endsWith "!") then continue
      let value? ← tryTerm do
        let e ← withEnableInfoTree false <| Term.withSynthesize <| Term.elabTerm (mkIdentFrom id name) none
        if ← Meta.isProof e then throwError "not this"
        let head? := e.getAppFn.constName?.bind (← getEnv).find?
        let type ← Meta.whnf (← Meta.inferType e)
        if head?.any (hasDefault ·.type) || type.isForall || (i < fields.length && type.isConstOf ``Bool) then throwError "not this"
        return e
      let some e := value? | continue
      unless seen.contains name do
        seen := seen.push name
        values := values.push (← `(IC.Test.Internal.Shown.value? $(quote (toString name)) $(← Term.exprToSyntax e)))
      break
  Term.elabTerm (← `((fun _ => #[$values,*].filterMap id : IC.Test.Internal.Values))) type?

/-- The names that a piece of code mentions, without those of its own `do` blocks and those that it introduces. -/
partial def mentioned (stx : Syntax) (top := true) : Array Ident := match stx with
  | .ident .. => #[⟨stx⟩]
  | .node _ kind parts =>
    if !top && (kind == ``Parser.Term.doSeqIndent || kind == ``Parser.Term.doSeqBracketed) then #[]
    else if kind == ``Parser.Term.doIdDecl || kind == ``Parser.Term.doPatDecl then (parts.extract 1).flatMap (mentioned · false)
    else parts.flatMap (mentioned · false)
  | _ => #[]

/-- The variables that a pattern declares. -/
private def newNames (pattern : Syntax) : TermElabM (Array Ident) := do
  try return (← Term.getPatternVars pattern).map (⟨·⟩) catch _ => return #[]

/-- `x matches p` gives only a truth value, so a new name in `p` is of no use: it matches anything. It is a variable of the test, with which this does not
compare, or a word with a mistake, such as `Closed` for `.Closed`. -/
def refuseNewNames (pattern : Syntax) : TermElabM Unit := do
  for name in (← newNames pattern).take 1 do
    throwErrorAt name "`{name}` is a new name in this pattern, and matches anything: write `_` if you mean that, and compare with `==` if not"

/-- `pattern_of% p in e` is `e`, and refuses new names in `p`. -/
syntax (name := patternOf) "pattern_of% " term:max " in " term : term
@[term_elab patternOf] def elabPatternOf : Term.TermElab := fun stx type? => do
  if let some type := type? then if let .forallE _ a _ _ ← Meta.whnfR (← instantiateMVars type) then if a.getAppFn.isMVar then
    Term.tryPostpone
    throwErrorAt stx[1] "Lean does not know what is compared with this pattern. A function with such a check needs a type for its result, such as \
      `: TestM Unit`"
  refuseNewNames stx[1]
  Term.elabTerm stx[3] type?

/-- `answers% [a, b] in e` is `e`. If `a` or `b` is a call or another action, its arrow is missing, and what Lean says would be about type classes.
The same holds for a call that is only submitted. -/
syntax (name := answers) "answers% " "[" term,* "]" " in " term : term
@[term_elab answers] def elabAnswers : Term.TermElab := fun stx type? => do
  for side in stx[2].getSepArgs do
    let state ← saveState
    let kind? ← try
        let e ← withEnableInfoTree false <| Term.withSynthesize <| Term.elabTerm side none
        pure (← Meta.whnfR (← instantiateMVars (← Meta.inferType e))).getAppFn.constName?
      catch _ => pure none
    state.restore
    if kind? == some ``Call || kind? == some ``TestM then throwErrorAt side "this is not done yet, so it has no answer: write `(← {side})`"
    if kind? == some ``Sent then throwErrorAt side "this is only submitted: write `(← {side}.result)`, which waits for the answer"
  -- What Lean leaves open for later, it tries again at each of the steps that follow, and then 100 checks take 5 seconds instead of one. So it has to
  -- settle this now, if it can. (It cannot if a type is only known from a later step.)
  match ← tryTerm (Term.withSynthesize (postpone := .partial) <| Term.elabTerm stx[5] type?) with
  | some e => return e
  | none => Term.elabTerm stx[5] type?

namespace Syntax
open Parser

/-- `check a == b` ends the test if that does not hold, and shows both sides. So do `!=`, `<`, `≤`, `>` and `≥`. `b` has to be of the type of `a`.
`check a matches p` shows what `a` is, and any other condition shows the answers in it, those with an arrow. As any step that fails, it also shows
the variables that are in it, and in a loop those that this round has declared before. This is a step of a `do` block, and `check` is no reserved
word. -/
@[doElem_parser high] def check := leading_parser nonReservedSymbol "check " true >> termParser

/-- The word `test` before a quote. Both together are a token, so `test` is a name everywhere else. As a word that is not reserved, it
would belong to what comes before: after `inductive T | a (n : Nat)` it would be one more parameter of `a`. -/
def testWord : Parser where
  info := { collectTokens := ("test \"" :: ·), firstTokens := .tokens ["test \""] }
  fn := fun c s =>
    let start := s.pos
    let stop := start + "test"
    if c.extract start (stop + " \"") != "test \"" then s.mkUnexpectedError "unexpected token" ["'test'"] else
    let s := whitespace c (s.setPos stop)
    s.pushSyntax (.atom (.original (c.mkEmptySubstringAt start) start (c.substring stop s.pos) stop) "test")

@[combinator_formatter testWord] def testWord.formatter : PrettyPrinter.Formatter := PrettyPrinter.Formatter.symbolNoAntiquot.formatter "test "
@[combinator_parenthesizer testWord] def testWord.parenthesizer : PrettyPrinter.Parenthesizer := PrettyPrinter.Parenthesizer.visitToken

/-- `test "name" do …` is a test: `lake test` runs it, on an Internet Computer of its own. With `(replica := { … })` after the name, this has more than
a subnet for applications: `PocketIC.Config` says what there is. -/
@[command_parser] def test := leading_parser
  optional Command.docComment >> testWord >> strLit >>
    optional (" (" >> nonReservedSymbol "replica" >> " := " >> termParser >> ")") >> " do" >> Term.doSeq

end Syntax

/-- The code with names in place of each `(← …)`, and what stands there, in the order in which Lean executes them. It does not look into functions and the
like, where Lean allows no arrow. -/
private partial def takeAnswers (stx : Syntax) : StateT (Array (Ident × Syntax)) MacroM Syntax := do
  match stx with
  | .node info kind parts =>
    if kind == ``Parser.Term.nestedAction then
      let answer := mkIdent (← Macro.addMacroScope (.mkSimple s!"answer{(← get).size}"))
      modify (·.push (answer, parts[1]!))
      return answer
    let calls := [nullKind, ``Parser.Term.app, ``Parser.Term.paren, ``Parser.Term.proj, ``Parser.Term.namedArgument, `«term!_», `«term¬_», `«term_&&_»,
      `«term_||_», `«term_∧_», `«term_∨_», `«term_==_», `«term_!=_», `«term_=_», `«term_≠_», `«term_<_», `«term_≤_», `«term_>_», `«term_≥_», `«term_∈_»,
      `«term_+_», `«term_-_», `«term_++_», `Lean.«term_Matches_|»]
    if calls.contains kind then return .node info kind (← parts.mapM takeAnswers) else return stx
  | _ => return stx

/-- What has only a meaning in a pattern: `_` as an argument of `.name`. This does not look into functions, or into other patterns. -/
private partial def placeholder? (value : Syntax) : Option Syntax :=
  let isPlaceholder (argument : Syntax) :=
    argument.isOfKind ``Parser.Term.hole || argument.isOfKind ``Parser.Term.namedArgument && argument[3].isOfKind ``Parser.Term.hole
  let own? := if value.isOfKind ``Parser.Term.app && value[0].isOfKind ``Parser.Term.dotIdent then value[1].getArgs.find? isPlaceholder else none
  let kinds := [nullKind, ``Parser.Term.app, ``Parser.Term.paren, ``Parser.Term.tuple, ``Parser.Term.namedArgument, `«term#[_,]», `«term[_]»]
  own? <|> if kinds.contains value.getKind then value.getArgs.findSome? placeholder? else none

/-- What a check compares. -/
private def sidesOf : Term → List Syntax
  | `($a == $b) | `($a != $b) | `($a = $b) | `($a < $b) | `($a ≤ $b) | `($a > $b) | `($a ≥ $b) => [a, b]
  | `($a matches $_|*) => [a]
  | _ => []

/-- These names without those that are a side of the check. -/
private def withoutSides (e : Term) (names : Array Ident) : Array Ident :=
  names.filter fun id => !(sidesOf e).any fun side => side.isIdent && side.getId == id.getId

@[macro Syntax.check] def expandCheck : Macro := fun stx => do
  let e : Term := ⟨stx[1]⟩
  let first := (e.raw.getPos?.getD 0).byteIdx
  let last := (e.raw.getTailPos?.getD 0).byteIdx
  let text ← `(source_at% $(quote first) $(quote last))
  let place ← `(place_at% $(quote first))
  let names := withoutSides e (mentioned e)
  let values ← `(values_of% [$names,*])
  for side in sidesOf e do
    if let `($_ matches $_|*) := e then break
    if let some part := placeholder? side then Macro.throwErrorAt part "`_` is for patterns: write `matches` in place of `==`"
  let binary (relation a b : Term) : MacroM Term := `(IC.Test.Internal.checkBinary $place $text $values $relation $a $b)
  let result : Term ← match e with
    | `($a == $b) => binary (← `(fun x y => x == y)) a b
    | `($a != $b) => binary (← `(fun x y => x != y)) a b
    -- The types of an interface have no `Decidable` for this, and it means the same.
    | `($a = $b) => binary (← `(fun x y => x == y)) a b
    | `($a < $b) => binary (← `(fun x y => decide (x < y))) a b
    | `($a ≤ $b) => binary (← `(fun x y => decide (x ≤ y))) a b
    | `($a > $b) => binary (← `(fun x y => decide (x > y))) a b
    | `($a ≥ $b) => binary (← `(fun x y => decide (x ≥ y))) a b
    | `($a matches $patterns|*) => do
      let holds ← patterns.getElems.foldlM (init := ← `(fun x => x matches $patterns|*)) fun holds p => `(pattern_of% ($p) in $holds)
      `(IC.Test.Internal.checkMatches $place $text $values $holds $a)
    | _ => do
      -- The answers in it are shown too.
      let (condition, answers) ← (takeAnswers e).run #[]
      -- (The arrows that stay are for Lean, which executes them first.)
      if (condition.find? (·.isOfKind ``Parser.Term.nestedAction)).isSome then return ← `(doElem| IC.Test.Internal.checkThat $place $text $values $e)
      let shown ← answers.mapM fun (answer, action) => do
        let (first, last) := ((action.getPos?.getD 0).byteIdx, (action.getTailPos?.getD 0).byteIdx)
        let name : Term ← if answers.size == 1 then `("the answer") else `(IC.Test.Internal.nameOfAnswer (source_at% $(quote first) $(quote last)))
        `(IC.Test.Internal.Shown.value? $name $answer)
      let values ← `(fun _ => #[$shown,*].filterMap id ++ $values ())
      answers.foldrM (init := ← `(IC.Test.Internal.checkThat $place $text $values $(⟨condition⟩))) fun (answer, action) rest =>
        `(do let $answer:ident ← $(⟨action⟩):doElem; $rest:term)
  -- Not those with an arrow, or their calls would be made twice.
  let sides : Array Term := ((sidesOf e).filter fun side => (side.find? (·.isOfKind ``Parser.Term.nestedAction)).isNone).toArray.map (⟨·⟩)
  `(doElem| (answers% [$sides,*] in $result))

/-! ## `test` -/

/-- What `let _ ← e` becomes in a test: the same as `e` on a line of its own, if it can be that. In canisters one writes this out of habit,
and a test should not lose an `.error` by it. -/
syntax (name := dropped) "dropped% " term : term
@[term_elab dropped] def elabDropped : Term.TermElab := fun stx type? => do
  let state ← saveState
  try
    let e ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTermEnsuringType stx[1] (mkApp (mkConst ``TestM) (mkConst ``Unit))
    if e.hasSyntheticSorry then throwError "" else return e
  catch _ => state.restore; Term.elabTerm stx[1] type?

/-- What `let _ := e` becomes in a test: the same, but `e` has to be a value. A call would not be made. -/
syntax (name := notAStep) "not_a_step% " term : term
@[term_elab notAStep] def elabNotAStep : Term.TermElab := fun stx type? => do
  let e ← Term.withSynthesize <| Term.elabTerm stx[1] type?
  let type ← Meta.whnfR (← instantiateMVars (← Meta.inferType e))
  if type.isAppOf ``Call || type.isAppOf ``TestM then
    logErrorAt stx[1] "this names something and does nothing with it: write `let _ ← …`, or leave it out"
  return e

/-- The tests. The runner reads these entries from the compiled files. -/
initialize testInfos : SimplePersistentEnvExtension TestInfo (Array TestInfo) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun entries => entries.foldl (· ++ ·) #[] }

private def withDropped (item : Syntax) : CommandElabM Syntax := match item[0] with
  | `(doElem| let _ ← $e:term) | `(doElem| _ ← $e:term) => return item.setArg 0 (← `(doElem| let _ ← dropped% $e))
  | `(doElem| let _ $[: $type]? := $e:term) => return item.setArg 0 (← `(doElem| let _ $[: $type]? := not_a_step% $e))
  | _ => return item

/-- A piece of code and all in it, from the outside in. -/
private partial def partsOf (stx : Syntax) (found : Array Syntax := #[]) : Array Syntax :=
  stx.getArgs.foldl (fun found part => partsOf part found) (found.push stx)

/-- The variables that a step declares or changes. -/
private def variablesOf (step : Syntax) : CommandElabM (Array Ident) := do
  let kinds := [``Parser.Term.letId, ``Parser.Term.letPatDecl, ``Parser.Term.doIdDecl, ``Parser.Term.doPatDecl]
  let pattern? := if step.isOfKind ``Parser.Term.doLetElse then some step[2] else ((partsOf step).find? fun part => kinds.contains part.getKind).map (·[0])
  let some pattern := pattern? | return #[]
  liftTermElabM <| newNames pattern

/-- The variables that a step declares, but not those of the steps inside of it. -/
private def declared (step : Syntax) : CommandElabM (Array Ident) := do
  if [``Parser.Term.doLet, ``Parser.Term.doLetArrow, ``Parser.Term.doLetElse].any step.isOfKind then variablesOf step else return #[]

/-- What has to be known about a test while it is translated. -/
private structure Context where
  map : FileMap
  /-- The checks up to now, by their lines. -/
  checks : IO.Ref (Array Nat)
  /-- The names of all variables in it. -/
  variables : Array Name

/-- Is this one of these functions, and not something else with the same name? -/
private def Context.isWord (context : Context) (stx : Syntax) (words : List Name) : CommandElabM Bool := do
  unless stx.isIdent && !context.variables.contains stx.getId do return false
  return (← resolveGlobalName stx.getId).any fun (name, fields) => fields.isEmpty && words.contains name

/-- The words that take steps of the test as their last argument. -/
private def blockWords : List Name := [``as, ``step, ``attempt, ``expectFailure, ``expectReject, ``expectOk]

private def isComparison (stx : Syntax) : Bool :=
  [`«term_==_», `«term_!=_», ``«term_=_», ``«term_<_», ``«term_≤_», ``«term_>_», ``«term_≥_»].contains stx.getKind

/-- Before each step of a test, also of those inside of `for`, `if` and `match`, one that says where it is, with the variables that the
step mentions. In a loop these are also the loop's own (`loops`), and those that this round of it has declared before (`round?`). A `do` block that is a
part of a term stays as it is, since it can be in another monad, but not those of functions of this library, such as `as alice do …`. -/
private partial def Context.withPlaces (context : Context) (stx : Syntax) (loops : Array Ident := #[]) (round? : Option (Array Ident) := none) :
    CommandElabM Syntax := do
  match stx with
  | .node info kind arguments =>
    -- (An arrow after `&&` would be executed in any case.)
    let isOurs ← if kind == ``Parser.Term.app then context.isWord stx[0] blockWords else pure false
    if isOurs then
      let last := arguments[1]!.getNumArgs - 1
      let block := arguments[1]![last]
      if block.isOfKind ``Parser.Term.do then
        return stx.setArg 1 (arguments[1]!.setArg last (block.setArg 1 (← context.withPlaces block[1] loops round?)))
    if kind == ``Parser.Term.do || kind == ``Parser.Term.paren then return stx
    let (loops, round?) := if kind != ``Parser.Term.doFor then (loops, round?) else
      (loops ++ arguments[1]!.getSepArgs.flatMap (fun loop => mentioned loop[1]), some (round?.getD #[]))
    if kind == nullKind && arguments.any (·.isOfKind ``Parser.Term.doSeqItem) then
      let mut items := #[]
      let mut round? := round?
      for item in arguments do
        if item[0].isOfKind ``Parser.Term.doExpr && isComparison item[0][0] then
          let left := item[0][0][0]
          if left[1][1].getId == `check then throwErrorAt item "`check` is a step: write `as {left[1][0]} do check …`"
          throwErrorAt item "this compares, and nothing happens with the result: write `check` before it"
        let item ← context.withPlaces item loops round?
        if item.isOfKind ``Parser.Term.doSeqItem then if let (some first, some last) := (item.getPos?, item.getTailPos?) then
          let line := (context.map.toPosition first).line
          let source ← liftCoreM (sourceOf first last)
          let text := if source.length ≤ 100 then source else s!"{source.take 100}…"
          -- What only calculates cannot fail, and should not find its variables in use elsewhere.
          let calculates := item[0].isOfKind ``Parser.Term.doLet || item[0].isOfKind ``Parser.Term.doReassign
          let around := loops ++ if calculates then #[] else round?.getD #[]
          -- A check shows by itself what it mentions.
          let names := if item[0].isOfKind ``Syntax.check then withoutSides ⟨item[0][1]⟩ around else if calculates then around else around ++ mentioned item
          let isCheck ← if item[0].isOfKind ``Parser.Term.doExpr then context.isWord item[0][0][0] [``expectFailure, ``expectReject]
            else pure (item[0].isOfKind ``Syntax.check)
          let number := (← context.checks.get).size
          if isCheck then context.checks.modify (·.push line)
          let mark ← `(Parser.Term.doSeqItem| IC.Test.Internal.atStep {
            place := { module := $(quote (← getMainModule).toString), line := $(quote line) }, text := $(quote text)
            values := values_of% [$names,*], check? := $(quote (if isCheck then some number else none)) })
          items := items.push mark.raw
        items := items.push (← withDropped item)
        if let some variables := round? then round? := some (variables ++ (← declared item[0]))
      return .node info kind items
    return .node info kind (← arguments.mapM (context.withPlaces · loops round?))
  | _ => return stx

/-- The programs that a definition uses, directly or through others outside of the library. -/
private partial def programsIn (env : Environment) (known : NameMap Program) (name : Name) : StateM (NameSet × Array Program) Unit := do
  if (← get).1.contains name then return
  modify fun (seen, found) => (seen.insert name, match known.find? name with | some program => found.push program | none => found)
  let some info := env.find? name | return
  if let some module := env.getModuleIdxFor? name then
    if ((env.header.moduleNames[module.toNat]?).getD .anonymous).getRoot ∈ [`IC, `Init, `Std, `Lean, `Candid] then return
  for used in (info.value? (allowOpaque := true)).elim #[] (·.getUsedConstants) do programsIn env known used
  -- The code of a `partial def` is in a definition of its own.
  programsIn env known (Compiler.mkUnsafeRecName name)

/-- The variables that a test names and never mentions again, such as a message whose answer it has forgotten. Lean's own check is silent
about definitions with a tactic, and `deploy` has a default that is one. -/
private def unused (body : Syntax) (variables : Array Ident) : Array Ident := Id.run do
  let mut mentions : NameMap Nat := {}
  for part in body.topDown do
    if part.isIdent then mentions := mentions.insert part.getId.getRoot ((mentions.find? part.getId.getRoot).getD 0 + 1)
  return variables.filter fun id => !id.getId.toString.startsWith "_" && mentions.find? id.getId.getRoot == some 1

/-- Some slips are found here, since it is hard to see from what Lean would say what is wrong. Nothing else depends on this. -/
private def Context.refuseSlips (context : Context) (body : Syntax) : CommandElabM Unit := do
  for part in body.topDown do
    -- `← a == b` is `← (a == b)`.
    if part.isOfKind ``Syntax.check && part[1].isOfKind ``Parser.Term.nestedAction && isComparison part[1][1][0] then
      throwErrorAt part[1] "the arrow is for the whole comparison here: write `(← {part[1][1][0][0]})`"
    if let `($_ matches $patterns|*) := part then liftTermElabM <| patterns.getElems.forM fun pattern => refuseNewNames pattern
    let submitted? := if part.isOfKind ``Parser.Term.app then some (part[0], part[1][0])
      else if part.isOfKind `«term_<|_» then some (part[0], part[2]) else none
    if let some (function, call) := submitted? then
      let call := if call.isOfKind ``Parser.Term.paren then call[1] else call
      if call.isOfKind ``Parser.Term.app then if ← context.isWord function [``submit] <&&> context.isWord call[0] [``as] then
        throwErrorAt part "somebody submits a call: write `as {call[1][0]} do submit (…)`"
    if part.isOfKind ``Parser.Term.app then
      let arguments := part[1].getArgs
      -- A block of its own cannot change a variable of the test, and Lean would say that it is not one with `mut`.
      let block := arguments.back!
      if block.isOfKind ``Parser.Term.do then if ← context.isWord part[0] blockWords then
        let parts := partsOf block
        let own := (← parts.flatMapM declared).map (·.getId)
        for change in parts do if change.isOfKind ``Parser.Term.doReassign || change.isOfKind ``Parser.Term.doReassignArrow then
          if let some name := ((← variablesOf change).map (·.getId)).find? (!own.contains ·) then
            throwErrorAt change "`{name}` is a variable of the test, and `{part[0]} …` cannot change it: let this block give a value, as in \
              `{name} := {name} + (← {part[0]} …)`"
      for argument in arguments do if ← context.isWord argument [``as] then
        let some first := argument.getPos? | continue
        let some last := part.getTailPos? | continue
        throwErrorAt argument "what somebody does is one argument: write `({← liftCoreM (sourceOf first last)})`"
      if ← context.isWord part[0] [``as] then
        let unnamed := arguments.filter (!·.isOfKind ``Parser.Term.namedArgument)
        if unnamed.size > 2 then
          let some first := unnamed[1]!.getPos? | continue
          let some last := part.getTailPos? | continue
          let act ← liftCoreM (sourceOf first last)
          throwErrorAt part "what {arguments[0]!} does is one argument: write `as {arguments[0]!} ({act})`"
      if part[0].getId == `await && !context.variables.contains `await then
        if (← resolveGlobalName `await).all (·.1 == `IC.await) then throwErrorAt part "a test waits for each answer by itself: leave out `await`"

@[command_elab Syntax.test] def elabTest : CommandElab := fun stx => do
  -- comment, `test`, name, options, `do`, body
  let comment? : Option (TSyntax ``Parser.Command.docComment) := stx[0].getOptional?.map (⟨·⟩)
  let name := stx[2].isStrLit?.getD ""
  let variables ← (partsOf stx[5]).flatMapM declared
  let context : Context := { map := ← getFileMap, checks := ← IO.mkRef #[], variables := variables.map (·.getId) }
  let body : TSyntax ``Parser.Term.doSeq := ⟨← context.withPlaces stx[5]⟩
  let id := mkIdentFrom stx[2] (.mkSimple s!"test: {name}")
  -- It is private, so that a file can import two others which have a test with the same name.
  let full := mkPrivateName (← getEnv) (← Import.fullName id.getId)
  if (← getEnv).contains full then throwErrorAt stx[2] "there is a test with this name already"
  let position := (← getFileMap).toPosition (stx[2].getPos?.getD 0)
  let config : Term ← if stx[3].isNone then `({}) else pure ⟨stx[3][3]⟩
  context.refuseSlips stx[5]
  for id in unused stx[5] variables do Linter.logLintIf Linter.linter.unusedVariables id m!"nothing uses `{id.getId}`"
  -- Lean has limits for the length of a block, which a test with 100 steps would reach.
  elabCommand (← `(set_option maxRecDepth 10000 in set_option maxHeartbeats 1000000 in set_option linter.unusedVariables false in
    $[$comment?]? private def $id : IC.Test.Internal.TestCase where
      config := $config
      checks := $(quote ((← context.checks.get).toList.zipIdx.map fun (line, number) => (number, line)))
      run := do $body))
  -- Then there is nothing to run. (The file is compiled all the same if `#guard_msgs` expects the error.)
  if (← get).messages.hasErrors then return
  let env ← getEnv
  unless (env.find? full).any (·.type.isConstOf ``TestCase) do throwErrorAt stx[2] "this test mentions a `variable` of its section, which has no value here"
  let (_, _, used) := (programsIn env (programs.getState env) full).run ({}, #[])
  modifyEnv fun env => testInfos.addEntry env { decl := full, name, line := position.line, programs := used }

/-! ## Answers that get lost -/

register_option linter.lostAnswers : Bool := {
  defValue := true
  descr := "warns if a function for tests loses an error with `let _ ← …`, or does not send a message with `let _ := …`" }

/-- Can there be an error in an answer of this type? If so, its instance of `Answer` has another one in it than these. -/
private def canBeError (type : Expr) : MetaM Bool := do
  let .some instance' ← Meta.trySynthInstance (← Meta.mkAppM ``Answer #[type]) | return false
  let env ← getEnv
  return (← instantiateMVars instance').getUsedConstants.any fun name =>
    ![``Answer.none, ``Answer.option, ``Answer.array, ``Answer.list, ``Answer.prod, ``Answer.args].contains name &&
      (env.find? name).any (·.type.getForallBody.getAppFn.isConstOf ``Answer)

/-- In a test, `let _ ← e` looks whether the answer is an error, and `let _ := e` is refused. In the functions that it uses, nothing does so but this. -/
def lostAnswers : Linter where run := withSetOptionIn fun stx => do
  unless Linter.getLinterValue linter.lostAnswers (← Linter.getLinterOptions) do return
  let steps := (partsOf stx).filterMap fun part => match part with
    | `(doElem| let _ $[: $_]? ← $e:term) | `(doElem| _ ← $e:term) => some (part, e.raw, true)
    | `(doElem| let _ $[: $_]? := $e:term) => some (part, e.raw, false)
    | _ => none
  if steps.isEmpty then return
  let terms := (← getInfoTrees).toList.flatMap fun tree => tree.foldInfo (init := []) fun context info found => match info with
    | .ofTermInfo info => (context, info) :: found
    | _ => found
  -- What `test` has seen to.
  let done := terms.filterMap fun (_, info) => if info.stx.isOfKind ``dropped || info.stx.isOfKind ``notAStep then info.stx[1].getRange? else none
  for (part, e, isSent) in steps do
    let some range := e.getRange? | continue
    if done.contains range then continue
    let some (context, info) := terms.find? fun (_, info) => info.stx.getRange? == some range && !info.expr.isSyntheticSorry | continue
    let (isAction, hasError) ← liftTermElabM <| try info.runMetaM context do
        let type ← Meta.whnfR (← instantiateMVars (← Meta.inferType info.expr))
        unless type.isAppOfArity ``Call 1 || type.isAppOfArity ``TestM 1 do return (false, false)
        return (true, ← canBeError type.appArg!)
      catch _ => pure (false, false)
    if isAction && !isSent then Linter.logLint linter.lostAnswers part m!"this names something and does not do it: leave out `let _ :=`"
    else if hasError then Linter.logLint linter.lostAnswers part m!"an error in this answer gets lost: without `let _ ←` the test fails if there is one"

initialize addLinter lostAnswers

end IC.Test.Internal

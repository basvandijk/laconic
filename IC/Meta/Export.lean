import Lean
import IC.Entry
import IC.Timer
import IC.Candid.Did
import IC.Candid.Derive
import IC.Import
import IC.Meta.StableState
import IC.Meta.State
import IC.Meta.Pages

/-!
A canister's methods, and what else the system calls it for.

    /-- Greets somebody. -/
    @[query] def greet (name : String) : String := s!"Hello, {name}!"

    @[update] def deposit : Update Nat := do …

    @[canister_init] def setup (owner : Principal) : Init Unit := do …

    export_canister

A method is a Lean function whose parameters and result have Candid types. It gives a value,
or code that computes one, whose type says what it may do (`IC.Execution`). An attribute
makes it a method, and `export_canister`, at the end of the canister's main file, exports all
methods and hooks of the file and of the modules that it imports.

| Attribute               | Called                                                   | Type                   |
|-------------------------|----------------------------------------------------------|------------------------|
| `@[query]`              | by users and canisters; does not change the state        | … → `Query α`          |
| `@[update]`             | by users and canisters                                   | … → `Update α`         |
| `@[composite_query]`    | by users; can call queries of other canisters            | … → `CompositeQuery α` |
| `@[canister_init]`      | when the canister is installed                           | … → `IC.Init Unit`     |
| `@[post_upgrade]`       | when it has been upgraded, and its state has been read   | … → `IC.Init Unit`     |
| `@[pre_upgrade]`        | before it is upgraded, and before its state is saved     | `PreUpgrade Unit`      |
| `@[every d]`            | every `d`, such as `minutes 5`, with a timer             | `Async Unit`           |
| `@[heartbeat]`          | one to three times a second                              | `Async Unit`           |
| `@[on_low_wasm_memory]` | when less heap is left than `wasm_memory_threshold`      | `Async Unit`           |
| `@[global_timer]`       | at the time that `IC.System.globalTimerSet` has set      | `Async Unit`           |
| `@[inspect_message]`    | before a user's update call: `false` refuses it          | `Inspect Bool`         |
| `@[get "/"]`            | by browsers, which get the page that it makes            | … → `View Response`    |
| `@[post "/"]`           | by browsers that send a form, and by scripts             | … → `Update Response`  |

`@[update "name"]` exports a method under another name than the last part of its Lean name.
`methodRef% greet` gives a reference to a method of this canister, to hand to others.
`@[update (guard := g)]` runs `g`, such as `requireController`, before the arguments are read. If
`g` throws an error, the method does not run.

An error that is thrown and not caught *traps*: the changes of the state are undone, and the
caller gets the message (`IC.Error`). An `Except ε α` is a value: `variant { Ok : α; Err : ε }`.
-/

namespace IC.Export

open IC.Candid

/-! ## Attributes -/

open Lean Elab Meta Command

inductive HookKind where
  | init
  | postUpgrade
  | preUpgrade
  | heartbeat
  | lowWasmMemory
  | globalTimer
  | inspect
  /-- Every so many nanoseconds, with a timer of `IC.Timer`. -/
  | every (interval : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The name of the module's export. -/
def HookKind.symbol : HookKind → String
  | .init => "canister_init"
  | .postUpgrade => "canister_post_upgrade"
  | .preUpgrade => "canister_pre_upgrade"
  | .heartbeat => "canister_heartbeat"
  | .lowWasmMemory => "canister_on_low_wasm_memory"
  | .globalTimer => "canister_global_timer"
  | .inspect => "canister_inspect_message"
  | .every _ => "@[every]"

/-- The context that the code runs in. -/
def HookKind.context : HookKind → Name
  | .init | .postUpgrade => ``Context.init
  | .preUpgrade => ``Context.preUpgrade
  | .heartbeat | .lowWasmMemory | .globalTimer | .every _ => ``Context.task
  | .inspect => ``Context.inspect

def methodContext : MethodKind → Name
  | .query => ``Context.query
  | .compositeQuery => ``Context.compositeQuery
  | .update | .oneway => ``Context.update

def methodPrefix : MethodKind → String
  | .query => "canister_query"
  | .compositeQuery => "canister_composite_query"
  | .update | .oneway => "canister_update"

/-- A function that `export_canister` exports. -/
structure Entry where
  function : Name
  what : MethodKind ⊕ HookKind
  /-- The name of the method. -/
  name : String := ""
  guard? : Option Name := none
  /-- Left out of the `.did` file. -/
  hidden : Bool := false

def Entry.isHook (e : Entry) (kind : HookKind) : Bool := match e.what with
  | .inl _ => false
  | .inr k => k == kind

initialize entries : SimplePersistentEnvExtension Entry (Array Entry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun entries => entries.foldl (· ++ ·) #[] }

/-- The names of the function's parameters. One that is `_`, or that another one has too, is none. -/
def parametersOf (function : Name) : MetaM (Array (Option String)) := do
  let names ← withReducible <| forallTelescopeReducing (← getConstInfo function).type fun xs _ => xs.mapM (·.fvarId!.getUserName)
  return names.map fun name => if name.hasMacroScopes || names.count name > 1 then none else some (Derive.lastPart name)

/-- The type of the value that code of the type `τ` computes in this context, if it can be there. -/
private def valueOf? (context : Name) (τ : Expr) : MetaM (Option Expr) := do
  unless ← isDefEq (← inferType τ) (mkSort 1) do return none
  let α ← mkFreshExprMVar (mkSort 1)
  let some inst ← synthInstance? (← mkAppM ``Result #[τ, mkConst context, α]) | return none
  return some (← instantiateMVars ((← whnf (← inferType inst)).getAppArgs.back?.getD α))

/-- What is wrong if this parameter is an implicit type. Lean also makes one of every type that it does not know. -/
private def implicitType? (x : Expr) : MetaM (Option MessageData) := do
  let decl ← x.fvarId!.getDecl
  let name := decl.userName
  unless decl.binderInfo.isImplicit && (← resolveGlobalName name (enableLog := false)).isEmpty do return none
  for library in [`IC, `IC.Management] do
    if let some info := (← getEnv).find? (library ++ name) then
      -- A type with parameters is meant only if the name has arguments, as in `Certified Nat`. Then `x` is not a type itself.
      if info.type.isSort == (← isType x) && (← isTypeFormerType info.type) then
        return m!"the type `{name}` is not known here. `open {library} ({name})` makes it known"
  unless ← isType x do return none
  match checkValidAutoBoundImplicitName name (allowed := true) (relaxed := false) with
  -- A single letter, such as `α`: the function is generic on purpose.
  | .ok true => return m!"the parameter `{name}` is a type, so a message cannot have it"
  -- Not a name from the file, but one that Lean has made up.
  | .ok false => return none
  | .error _ => return m!"the type `{name}` is not known here, so Lean takes it for an implicit parameter, which a message cannot have. Perhaps it is misspelled, or an `import` or `open` is missing"

/-- Checks that the function can be what its attribute says, and else explains why not. -/
def check (function : Name) (attr : String) (context : Name) (parameters : Bool) (result? : Option Expr) : MetaM Unit := do
  let info ← getConstInfo function
  withReducible <| forallTelescopeReducing info.type fun xs τ => do
    -- This comes first, since most implicit types have a universe parameter.
    if let some problem ← xs.findSomeM? implicitType? then throwError "`@[{attr}]`: {problem}"
    -- As this shows the type, Lean leaves it out if it has already found an error in there, such as an unknown `Token.Acount`.
    unless info.levelParams.isEmpty do
      throwError "`@[{attr}]`: the function has the type{indentExpr info.type}\nwhich has universe parameters, so it is not one function"
    for x in xs do
      let decl ← x.fvarId!.getDecl
      let shown := decl.userName.eraseMacroScopes
      if !parameters then throwError "`@[{attr}]`: the system calls this function without arguments, but it has a parameter `{shown}`"
      if !decl.binderInfo.isExplicit then
        throwError "`@[{attr}]`: the parameter `{shown}` is implicit, so a message cannot have it"
      if (← isProp decl.type) then
        throwError "`@[{attr}]`: the parameter `{shown}` is a proof, which a message cannot have. Check what it proves in the function, or use a type with a proof in it that derives `CandidType`"
      if (← isType x) then throwError "`@[{attr}]`: the parameter `{shown}` is a type, so a message cannot have it"
      if decl.type.hasFVar then throwError "`@[{attr}]`: the type of the parameter `{shown}` depends on another one"
      if (← synthInstance? (← mkAppM ``CandidType #[decl.type])).isNone then
        let remedy := if ← StateCommand.mentionsStructure decl.type then "Nobody can send what is in stable memory. The method can use the \
          `stable state` itself, by its name" else "`deriving CandidType` gives it one"
        throwError "`@[{attr}]`: the parameter `{shown}` has the type{indentExpr decl.type}\nwhich has no Candid type. {remedy}"
    if τ.hasFVar then throwError "`@[{attr}]`: the type of the result depends on a parameter"
    let some α ← valueOf? context τ | do
      let monads := match context with
        | ``Context.query => "`Query` or `Read`"
        | ``Context.compositeQuery => "`CompositeQuery`, `Query` or `Read`"
        | ``Context.update => "`Update`, `Async`, `Write`, `Query` or `Read`"
        | ``Context.init => "`Init`, `Write` or `Read`"
        | ``Context.preUpgrade => "`PreUpgrade`, `Write` or `Read`"
        | ``Context.task => "`Async`, `Write` or `Read`"
        | _ => "`Inspect` or `Read`"
      let value := if result?.isSome then "code of the type" else "a value of a Candid type, or code of the type"
      throwError "`@[{attr}]`: the function must give {value} {monads}, and not{indentExpr τ}"
    match result? with
    | some expected =>
      unless ← isDefEq α expected do throwError "`@[{attr}]`: the code must give `{expected}`, and not{indentExpr α}"
    | none =>
      if (← synthInstance? (← mkAppM ``CandidArgs #[α])).isNone then
        let remedy := if ← StateCommand.mentionsStructure α then "`toArray` gives what is in it"
          else "`deriving CandidType` gives it one"
        throwError "`@[{attr}]`: the result has the type{indentExpr α}\nwhich has no Candid type. {remedy}"

private def lastPart : Name → String
  | .str _ s => s
  | n => toString n

syntax guardOption := " (" &"guard" " := " ident ")"

private def registerMethod (attr : Name) (kind : MethodKind) (description : String) : IO Unit :=
  registerBuiltinAttribute {
    name := attr
    descr := description
    add := fun function stx scope => do
      unless scope == .global do throwError "a method is exported for everybody, so `@[{attr}]` cannot be local"
      -- `attr (str)? (guardOption)?`
      let name := (stx[1].getOptional?.bind (·.isStrLit?)).getD (lastPart (privateToUserName function))
      if name.any fun c => c.val < 32 || c.val == 127 then throwError "a method's name cannot have control characters"
      let guard? ← stx[2].getOptional?.mapM fun option => realizeGlobalConstNoOverloadWithInfo option[3]
      MetaM.run' do
        check function attr.toString (methodContext kind) true none
        -- It may give a reference to a query that gives one.
        let certified? := (← getConstInfo function).type.getForallBody.findExt? fun e =>
          if e.isConstOf ``Certified then .found else if e.isAppOf ``MethodRef then .done else .visit
        if kind == .update && certified?.isSome then
          throwError "`@[update]`: only a query has a certificate, so an update cannot give a `Certified`. Make `{function}` a `@[query]`"
        if let some g := guard? then
          try check g attr.toString (methodContext kind) false (some (mkConst ``Unit))
          catch e => throwErrorAt stx[2] "the guard `{g}` cannot be one: {e.toMessageData}"
      modifyEnv fun env => entries.addEntry env { function, what := .inl kind, name, guard? } }

private def registerHook (attr : Name) (kind : HookKind) (parameters : Bool) (result : Name) (description : String) : IO Unit :=
  registerBuiltinAttribute {
    name := attr
    descr := description
    add := fun function _ scope => do
      unless scope == .global do throwError "`@[{attr}]` cannot be local"
      MetaM.run' <| check function attr.toString kind.context parameters (some (mkConst result))
      modifyEnv fun env => entries.addEntry env { function, what := .inr kind } }

/-- An update method: `@[update]`, `@[update "name"]`, `@[update (guard := g)]`. -/
syntax (name := update) "update" (ppSpace str)? (guardOption)? : attr
/-- A query method: `@[query]`, `@[query "name"]`, `@[query (guard := g)]`. -/
syntax (name := query) "query" (ppSpace str)? (guardOption)? : attr
/-- A composite query method, which can call queries of other canisters on the same subnet. -/
syntax (name := composite_query) "composite_query" (ppSpace str)? (guardOption)? : attr
/-- Runs again and again: `@[every minutes 5]`. The time is counted from when the canister was
installed or last upgraded. A turn is left out if the one before it is not finished. -/
syntax (name := every) "every " term : attr
/-- Runs when the canister is installed: `… → IC.Init Unit`. -/
syntax (name := canister_init) "canister_init" : attr
/-- Runs when the canister has been upgraded, and its state has been read: `… → IC.Init Unit`. -/
syntax (name := post_upgrade) "post_upgrade" : attr
/-- Runs before the canister is upgraded, and before its state is saved: `PreUpgrade Unit`.
If it traps, the upgrade fails, also one to a version without the hook. -/
syntax (name := pre_upgrade) "pre_upgrade" : attr
/-- Runs one to three times a second: `Async Unit`. -/
syntax (name := heartbeat) "heartbeat" : attr
/-- Runs when less heap is left than the canister's setting `wasm_memory_threshold`: `Async Unit`.
Without this setting it never runs. -/
syntax (name := on_low_wasm_memory) "on_low_wasm_memory" : attr
/-- Runs at the time that `IC.System.globalTimerSet` has set: `Async Unit`. -/
syntax (name := global_timer) "global_timer" : attr
/-- Runs before a user's update call: `Inspect Bool`, where `false` refuses it. One node decides, so
this is no protection: the method has to check for itself. It is not asked about the requests of
browsers, which nobody has signed. -/
syntax (name := inspect_message) "inspect_message" : attr

private unsafe def evaluateDurationUnsafe (stx : Syntax) : TermElabM Nat := Term.evalTerm Nat (mkConst ``Duration) stx
@[implemented_by evaluateDurationUnsafe] private opaque evaluateDuration (stx : Syntax) : TermElabM Nat

initialize
  registerMethod `update .update "an update method of the canister"
  registerMethod `query .query "a query method of the canister"
  registerMethod `composite_query .compositeQuery "a composite query method of the canister"
  registerHook `canister_init .init true ``Unit "runs when the canister is installed"
  registerHook `post_upgrade .postUpgrade true ``Unit "runs when the canister has been upgraded"
  registerHook `pre_upgrade .preUpgrade false ``Unit "runs before the canister is upgraded"
  registerBuiltinAttribute {
    name := `every
    descr := "runs again and again"
    add := fun function stx scope => do
      unless scope == .global do throwError "`@[every]` cannot be local"
      let interval ← (evaluateDuration stx[1]).run'.run'
      if interval == 0 then throwErrorAt stx[1] "the interval is 0"
      let kind := HookKind.every interval
      MetaM.run' <| check function "every" kind.context false (some (mkConst ``Unit))
      modifyEnv fun env => entries.addEntry env { function, what := .inr kind } }
  registerHook `heartbeat .heartbeat false ``Unit "runs one to three times a second"
  registerHook `on_low_wasm_memory .lowWasmMemory false ``Unit "runs when less heap is left than the setting `wasm_memory_threshold`"
  registerHook `global_timer .globalTimer false ``Unit "runs at the time that `System.globalTimerSet` has set"
  registerHook `inspect_message .inspect false ``Bool "decides whether to accept a user's update call"

/-! ## References to methods -/

/-- `methodRef% f` is code that gives a reference to the method `f` of this canister, for another
canister to call: for `@[query] def f (n : Nat) : String` it is a `Read (MethodRef .query (Nat → String))`. -/
syntax (name := methodRef) "methodRef% " ident : term

@[term_elab methodRef] def elabMethodRef : Term.TermElab := fun stx _ => do
  let function ← realizeGlobalConstNoOverloadWithInfo stx[1]
  let some (name, kind) := (entries.getState (← getEnv)).findSome? fun e => match e.what with
      | .inl kind => if e.function == function then some (e.name, kind) else none
      | .inr _ => none
    | throwErrorAt stx[1] "`{function}` is not a method: it has none of the attributes `@[query]`, `@[update]` and `@[composite_query]`"
  let signature ← withReducible <| forallTelescopeReducing (← getConstInfo function).type fun xs τ => do
    let some α ← valueOf? (methodContext kind) τ | throwErrorAt stx[1] "unreachable: `{function}` gives no value"
    mkForallFVars xs α
  mkAppOptM ``ownMethod #[mkConst (match kind with
    | .update => ``MethodKind.update
    | .query => ``MethodKind.query
    | .compositeQuery => ``MethodKind.compositeQuery
    | .oneway => ``MethodKind.oneway), signature, toExpr name]

/-! ## The command -/

/-- `result_type% f n` is the type of `f` applied to `n` arguments. -/
syntax (name := resultType) "result_type% " term:max num : term

@[term_elab resultType] def elabResultType : Term.TermElab := fun stx _ => do
  let type ← inferType (← Term.elabTermAndSynthesize stx[1] none)
  forallBoundedTelescope type stx[2].isNatLit? fun _ τ => return τ

private structure Argument where
  name? : Option String
  index : Nat
  type : Term

private def argumentsOf (e : Entry) : CommandElabM (Array Argument) := do
  let parameters ← liftTermElabM (parametersOf e.function)
  parameters.mapIdxM fun index name? =>
    return { name?, index, type := ← `(argument_type% $(mkCIdent e.function) $(Syntax.mkNumLit (toString index))) }

private unsafe def evaluateUnsafe (interface : Term) : TermElabM Interface := do
  let type := mkConst ``Interface
  let e ← Term.elabTermEnsuringType interface type
  Term.synthesizeSyntheticMVarsNoPostponing
  evalExpr Interface type (← instantiateMVars e)
@[implemented_by evaluateUnsafe] private opaque evaluate (interface : Term) : TermElabM Interface

private def kindTerm : MethodKind → Term
  | .update => mkCIdent ``MethodKind.update
  | .query => mkCIdent ``MethodKind.query
  | .compositeQuery => mkCIdent ``MethodKind.compositeQuery
  | .oneway => mkCIdent ``MethodKind.oneway

/-- The methods, and the interface that they make up with the parameters of `canister_init`. -/
private def interfaceOf (all : Array Entry) : CommandElabM (Array (Entry × Candid.Method) × Interface) := do
  let types (e : Entry) : CommandElabM Term := do
    let parameters ← (← argumentsOf e).mapM fun a => `(($(quote a.name?), IC.CandidType.type (α := $(a.type))))
    `([$parameters,*])
  let methods := all.filterMap fun e => match e.what with
    | .inl kind => some (e, kind)
    | .inr _ => none
  let methodTerms ← methods.mapM fun (e, kind) => do
    let doc ← liftCoreM (findDocString? (← getEnv) e.function)
    let count := Syntax.mkNumLit (toString (← argumentsOf e).size)
    `(({ name := $(quote e.name), kind := $(kindTerm kind), parameters := $(← types e), doc? := $(quote doc)
         results := IC.Export.resultTypes $(mkCIdent (methodContext kind)) (result_type% $(mkCIdent e.function) $count) }
       : IC.Candid.Method))
  let inits ← all.filterMapM fun e => do
    unless e.isHook .init do return none
    if (← argumentsOf e).isEmpty then return none
    return some (← types e)
  let interface ← liftTermElabM (evaluate (← `({ init := $(inits[0]?.getD (← `([]))), methods := [$methodTerms,*] })))
  let withTypes := (methods.map (·.1)).zip interface.methods.toArray
  return (withTypes, { interface with methods := (withTypes.filter (!·.1.hidden)).toList.map (·.2) })

/-- The text of the canister's `.did` file. -/
private def didText (interface : Interface) : CommandElabM String := do
  let env ← getEnv
  -- The names whose documentation the text can have: types, and their fields and constructors.
  let docs ← IO.mkRef ({} : Std.HashMap String String)
  let rec visit (t : Ty) (fuel : Nat) : CommandElabM Unit := do
    match fuel, t with
    | 0, _ => return
    | fuel + 1, .where _ _ t | fuel + 1, .withDefault _ t | fuel + 1, .parent _ t => visit t fuel
    | fuel + 1, .named name _ _ body _ =>
      let type := name.toName
      if (← docs.get).contains name then return
      let find (n : Name) : CommandElabM String := return (← liftCoreM (findDocString? env n)).getD ""
      docs.modify (·.insert name "")
      docs.set ((← docs.get).insert name (← find type))
      if let some (.inductInfo info) := env.find? type then
        let members := if isStructure env type then (getStructureFields env type).toList.map (type ++ ·) else info.ctors
        for member in members do
          let doc ← find member
          let label := match Label.ofName (Derive.lastPart member) with
            | .name text => text
            | .id n => toString n
          docs.modify (·.insert s!"{name}.{label}" doc)
      visit (body ()) fuel
    | fuel + 1, .opt t | fuel + 1, .vec t => visit t fuel
    | fuel + 1, .record fs | fuel + 1, .variant fs => for (_, t) in fs do visit t fuel
    | fuel + 1, .func args rets _ => for t in args ++ rets do visit t fuel
    | fuel + 1, .service ms => for (_, t) in ms do visit t fuel
    | _, .prim _ => return
  for (_, t) in interface.init do visit t 100
  for m in interface.methods do
    for (_, t) in m.parameters do visit t 100
    for t in m.results do visit t 100
  let docs ← docs.get
  return interface.toDid fun name => docs[name]?.filter (!·.isEmpty)

/-- The C symbol under which Lasm exports a method. -/
private def methodSymbol (kind : MethodKind) (name : String) : String :=
  if !name.isEmpty && name.all fun c => c == '_' || (c.isAlphanum && c.val < 128) then s!"{methodPrefix kind}__{name}"
  else
    let digit (n : Nat) := Nat.digitChar n
    s!"{methodPrefix kind}_hex__" ++ name.toUTF8.foldl (init := "") fun s b => (s.push (digit (b.toNat / 16))).push (digit (b.toNat % 16))

private def bytesLiteral (bytes : ByteArray) : CommandElabM Term := do
  let bytes := bytes.toList.toArray.map fun b => Syntax.mkNumLit (toString b.toNat)
  `((⟨#[$bytes,*]⟩ : ByteArray))

/-- The name of a definition as its author knows it. Lean makes others from one, such as `loop._unary` and `loop._unsafe_rec`, and the
clause `from state` of a `stable state x` makes `x.«in the heap»`. -/
private def authorsName (env : Environment) : Name → Name
  | .str x "in the heap" => authorsName env x
  | name@(.str outer part) => if part.startsWith "_" && env.contains outer then authorsName env outer else privateToUserName name
  | name => privateToUserName name.eraseMacroScopes

/-- A web page of the canister, for messages. The library has a certified variable for the proofs of all pages. -/
private def page? (env : Environment) : Option Name := (Http.Internal.pageEntries.getState env)[0]?.map (·.function)

private def shown (e : Entry) : String := toString (privateToUserName e.function)

private def checkEntries (all : Array Entry) : CommandElabM Unit := do
  let mut names : Std.HashMap String Entry := {}
  for e in all do
    if e.what matches .inl _ then
      if let some e' := names[e.name]? then
        if let (some page, true) := (page? (← getEnv), e.function == ``Http.Internal.answerQuery || e.function == ``Http.Internal.answerUpdate) then
          throwError "`{shown e'}` cannot be the method `{e.name}`, which answers for the web pages, such as `{authorsName (← getEnv) page}`. `@[get \"/path\"]` makes a page of a function"
        throwError "`{shown e'}` and `{shown e}` are both exported as the method `{e.name}`. `@[update \"other\"]` gives one another name"
      names := names.insert e.name e
  for kind in [HookKind.init, .postUpgrade] do
    let withParameters ← all.filterM fun e => do return e.isHook kind && !(← argumentsOf e).isEmpty
    if let #[a, b] := withParameters.take 2 then
      throwError "`{shown a}` and `{shown b}` both read the argument of `{kind.symbol}`, of which there is one"
  if (all.filter (·.isHook .inspect)).size > 1 then throwError "a canister can have one `@[inspect_message]` function"

/-- The code of an entry, in its context. -/
private def body (e : Entry) (context : Name) : CommandElabM Term := do
  let arguments ← argumentsOf e
  let function := mkCIdent e.function
  let c := mkCIdent context
  let run ← if arguments.isEmpty then `(IC.Export.Result.run (c := $c) $function) else do
    let vars ← arguments.mapIdxM fun i _ => return mkIdent (← liftCoreM (mkFreshUserName (.mkSimple s!"a{i}")))
    let decoder ← (arguments.zip vars).foldrM (init := ← `(pure (IC.Export.Result.run (c := $c) ($function $vars*))))
      fun (a, var) rest => do
        let label := quote (a.name?.getD s!"argument {a.index + 1}")
        `(IC.Export.argument $(a.type) $label $(Syntax.mkNumLit (toString a.index)) >>= fun $var => $rest)
    `(IC.Export.withArguments $decoder)
  match e.guard? with
  | none => return run
  | some g => `(IC.Export.Result.run (c := $c) $(mkCIdent g) >>= fun _ => $run)

/-- The definitions outside the library that can refer to it: first those of this file. -/
private def definitions (env : Environment) : Array ConstantInfo := Id.run do
  let mut all := env.constants.map₂.foldl (init := #[]) fun all _ info => all.push info
  let mut importers := ({} : NameSet).insert `IC.System
  -- Modules come after those that they import.
  for name in env.header.moduleNames, data in env.header.moduleData do
    if data.imports.any (importers.contains ·.module) then
      importers := importers.insert name
      unless (`IC).isPrefixOf name do all := all ++ data.constants
  return all

/-- A definition outside the library that refers to one of these functions of the library. -/
private def userOf? (functions : List Name) (env : Environment) : Option Name :=
  let refers (info : ConstantInfo) : Bool := !info.isTheorem && (info.value? (allowOpaque := true)).any fun value =>
    (value.find? fun e => functions.any e.isConstOf).isSome
  ((definitions env).find? refers).map (·.name)

/-- Two variables that have the same name for an upgrade or for clients. If their names in the program are the same too, they are private, and
in different modules, or a macro has declared both. -/
private def shownBoth (env : Environment) (a b : Name) : MessageData :=
  let shown (x : Name) : MessageData :=
    let module := (env.getModuleIdxFor? x).elim env.mainModule (env.header.moduleNames[·.toNat]!)
    if authorsName env a == authorsName env b then m!"`{authorsName env x}` of the module `{module}`" else m!"`{authorsName env x}`"
  m!"{shown a} and {shown b}"

/-- What sets the certified data of a canister. -/
private inductive Certifier where
  | nothing
  /-- The canister itself, with `setCertifiedData`. -/
  | code
  /-- Its certified variables. The certified data belongs to them alone. -/
  | variables
  deriving BEq

private def certifier (env : Environment) : CommandElabM Certifier := do
  let variables := StateCommand.certifiedStates.getState env
  let mut names : Std.HashMap String Name := {}
  for (label, name) in variables do
    if let some other := names[label]? then
      throwError "the certified variables {shownBoth env other name} have the same label, \"{label}\". `certified \"other\" state` gives one of them another"
    names := names.insert label name
  let code? := userOf? [``setCertifiedData, ``System.certifiedDataSet] env
  if let some page := page? env then
    for label in ["http_expr", "http_assets"] do if let some name := names[label]? then
      throwError "the certified variable `{authorsName env name}` has the label \"{label}\", under which gateways look for the proofs of web pages, such as `{authorsName env page}`. `certified \"other\" state` gives it another"
    if let some name := code? then
      throwError "`{authorsName env name}` sets the certified data, which has the proofs of the web pages, such as `{authorsName env page}`: one would undo what the other does. Use `certified state` instead"
  if let (some (_, x), some name) := (variables[0]?, code?) then
    throwError "`{authorsName env name}` sets the certified data, which belongs to the certified variables, such as `{authorsName env x}`: one would undo what the other does"
  if let (some name, some other) := (userOf? [``System.certifiedDataSet] env, userOf? [``setCertifiedData] env) then
    throwError "`{authorsName env name}` calls `System.certifiedDataSet`, and `{authorsName env other}` calls `setCertifiedData`. In a `finally` after a trap, `setCertifiedData` takes effect a moment later, and would then undo what `System.certifiedDataSet` has set since. Use `setCertifiedData` for both"
  return if !variables.isEmpty || (page? env).isSome then .variables else if code?.isSome then .code else .nothing

/-- Checks that who knows the interface in the file can call the canister. -/
private def checkImplements (interface : Interface) (path : TSyntax `str) : CommandElabM Unit := do
  let file := ((System.FilePath.mk (← getFileName)).parent.getD ".") / path.getString
  let (text, files) ← try Import.readFiles file catch e => throwErrorAt path e.toMessageData
  let .ok description := _root_.Candid.Did.checkDescriptionIn files text
    | throwErrorAt path "{path.getString} is not a correct description: {match _root_.Candid.Did.checkDescriptionIn files text with | .error e => toString e | .ok _ => ""}"
  let table : Table := description.table.raw.entries.map .ofComposite
  let methods := match description.service with
    | some (_, .ref i) => match table[i]! with
      | .service methods => methods
      | _ => #[]
    | _ => #[]
  if methods.isEmpty then throwErrorAt path "{path.getString} describes no service, or one without methods"
  let problems := methods.filterMap fun (name, slot) => match interface.methods.find? (·.name == name) with
    | none => some s!"There is no method `{name}`"
    | some m =>
      let type := Ty.func (m.parameters.map (·.2)) m.results m.kind.annotations
      if isSubtype type.closed ⟨table, slot⟩ then none else some s!"The method `{name}` has another type here: {type.toDid}"
  unless problems.isEmpty do
    throwErrorAt path "the canister does not have the interface in {path.getString}:\n{"\n".intercalate problems.toList}"

/-- The methods and hooks so far, with the two methods that answer browsers, if there are pages. -/
private def allEntries (env : Environment) : Array Entry := entries.getState env ++
  if (Http.Internal.pageEntries.getState env).isEmpty then #[] else #[
    { function := ``Http.Internal.answerQuery, what := .inl .query, name := "http_request" },
    { function := ``Http.Internal.answerUpdate, what := .inl .update, name := "http_request_update" }]

/-- Exports the methods and hooks of this file and of the modules that it imports, which makes
them a canister. It comes at the end of the canister's main file. `#candid` shows the interface.

`export_canister implements "standard.did"` checks that the canister has all the methods in the file, and
that those who know them from there can call them: its interface has to be a subtype of the one in the file. -/
syntax (name := export_canister) "export_canister" (&" implements " str,+)? : command

@[command_elab «export_canister»] def elabExportCanister : CommandElab := fun stx => do
  let env ← getEnv
  if env.contains `main then
    throwError "`export_canister` defines `main`, which exists already. The entry points of a canister are its methods"
  let pages := Http.Internal.pageEntries.getState env
  let all := allEntries env
  Http.Internal.checkPages pages
  unless pages.isEmpty do Http.Internal.checkLinks pages ((definitions env).map fun info => (authorsName env info.name, info))
  let certifier ← certifier env
  -- What needs the library's timers, if anything does. What is certified in a `finally` after a trap needs one too.
  let user? := (StateCommand.certifiedStates.getState env)[0]?.map (·.2) <|> page? env <|> (all.find? (·.what matches .inr (.every _))).map (·.function) <|>
    userOf? [``setTimer, ``setInterval, ``setCertifiedData] env
  if let some user := user? then
    let needed := s!"the system has one timer for a canister, and here `setTimer`, `setInterval`, `@[every]`, certified data or a web page needs it (see `{authorsName env user}`). Use `setTimer` instead, which takes a delay, not a time"
    if let some e := all.find? (·.isHook .globalTimer) then throwError "`{shown e}` cannot be the canister's `@[global_timer]`: {needed}"
    if let some name := userOf? [``System.globalTimerSet] env then throwError "`{authorsName env name}` cannot call `System.globalTimerSet`: {needed}"
  checkEntries all
  let (methods, interface) ← interfaceOf all
  unless stx[1].isNone do for path in stx[1][1].getSepArgs do checkImplements interface ⟨path⟩
  let define (name : Name) (symbol : String) (value : Term) : CommandElabM Unit := do
    let id := mkIdent (`_root_.IC.Exported ++ name)
    elabCommand (← `(@[export $(mkIdent (.mkSimple symbol))] def $id : BaseIO Unit := $value))
  for (e, m) in methods do
    let header ← bytesLiteral (header m.results)
    define (`method ++ .mkSimple e.name) (methodSymbol m.kind e.name) (← `(IC.Export.method $header $(← body e (methodContext m.kind))))
  let hooks (kind : HookKind) := all.filter (·.isHook kind)
  let sequence (kind : HookKind) (before after : Array Term) : CommandElabM Unit := do
    let atomic (x : Term) : CommandElabM Term := `((IC.AsyncM.ofAtomic $x : IC.AsyncM $(mkCIdent kind.context) Unit))
    let steps := (← before.mapM atomic) ++ (← (hooks kind).mapM (body · kind.context)) ++ (← after.mapM atomic)
    if h : 0 < steps.size then
      let value ← steps.pop.foldrM (init := steps[steps.size - 1]) fun x rest => `($x >>= fun _ => $rest)
      define (.mkSimple kind.symbol) kind.symbol (← `(IC.AsyncM.runAlone (c := $(mkCIdent kind.context)) $value))
  let variables := StateCommand.persistentStates.getState env
  let structures := StateCommand.stableStates.getState env
  for (all, kind, remedy) in [(variables, "variables", "Give one of them another name"),
      (structures, "maps, sets or arrays", "`stable \"other\" state` gives one of them another")] do
    let mut names : Std.HashMap String Name := {}
    for (saved, declaration) in all do
      if let some other := names[saved]? then
        -- `x` for `x.persistent`. If a macro declares it, that ends with Lean's marks.
        let owner (name : Name) : Name := name.modifyBase .getPrefix
        throwError "the {kind} {shownBoth env (owner other) (owner declaration)} have the same name, \"{saved}\", under which an upgrade finds one of \
          them. {remedy}"
      names := names.insert saved declaration
  let persistent : Array Term := variables.map (mkCIdent ·.2) ++
    (← (structures.filter fun (name, _) => !variables.any (·.1 == name)).mapM fun (_, declared) => `(IC.Stable.wasInHeap ($(mkCIdent declared) ())))
  let stable : Term ← `([$(← structures.mapM fun (_, declared) => `($(mkCIdent declared) ())),*])
  let start ← if structures.isEmpty then pure #[] else pure #[← `(IC.Stable.start $stable)]
  let finish ← if structures.isEmpty then pure #[] else pure #[← `(IC.Stable.finish $stable)]
  let intervals ← all.filterMapM fun e => do
    let .inr (.every interval) := e.what | return none
    let code ← body e ``Context.task
    return some (← `(Functor.mapConst () (IC.setInterval $(quote interval) $code)))
  let certify : Array Term ← if certifier == .variables then pure #[← `((CertifiedState.certify : Init Unit))] else pure #[]
  let certify : Array Term ← if pages.isEmpty then pure certify else do
    let routes ← pages.mapM (·.route)
    pure (#[← `((IC.Http.Internal.start [$routes,*] : Init Unit))] ++ certify)
  -- What an earlier version has certified would stay, and one could go on to prove it.
  let forget : Array Term ← if certifier == .nothing then pure #[← `((System.certifiedDataSet .empty : Init Unit))] else pure #[]
  let startAgain : Array Term := if structures.isEmpty then #[mkCIdent ``Stable.startWithout] else start
  let note ← if persistent.isEmpty then pure #[] else pure #[← `(IC.SavedState.note [$persistent,*])]
  sequence .init (note ++ start ++ certify) intervals
  sequence .preUpgrade (if pages.isEmpty then #[] else #[mkCIdent ``Http.Internal.stop]) #[← `(IC.SavedState.save [$persistent,*])]
  sequence .postUpgrade (#[← `(IC.SavedState.restore [$persistent,*])] ++ startAgain ++ certify ++ forget)
    (finish ++ intervals ++ #[mkCIdent ``Upgrade.printRemarks])
  sequence .heartbeat #[] #[]
  sequence .lowWasmMemory #[] #[]
  sequence .globalTimer (if user?.isSome then #[mkCIdent ``Timer.runDue] else #[]) #[]
  for e in hooks .inspect do
    define (.mkSimple HookKind.inspect.symbol) HookKind.inspect.symbol (← do
      let code ← body e ``Context.inspect
      if pages.isEmpty then `(IC.Export.inspection $code) else `(IC.Export.inspection (IC.Http.Internal.orOfBrowser $code)))
  let did ← didText interface
  elabCommand (← `(/-- The canister's metadata. -/
    @[export $(mkIdent `lasm_ic_metadata)] def $(mkIdent `_root_.IC.Exported.metadata) : BaseIO (Array (String × ByteArray)) :=
      return #[("icp:public candid:service", String.toUTF8 $(quote did))] ++
        -- Gateways take no proofs of an older kind for this canister.
        if $(quote (!pages.isEmpty)) then #[("icp:public supported_certificate_versions", String.toUTF8 "2")] else #[]))
  elabCommand (← `(/-- What a canister does at its start is in `@[canister_init]`. -/
    def $(mkIdent `_root_.main) : IO Unit := pure ()))

/-- Shows the interface of the canister so far, as the text of a `.did` file. -/
syntax (name := candid) "#candid" : command

@[command_elab candid] def elabCandid : CommandElab := fun _ => do
  let (_, interface) ← interfaceOf (allEntries (← getEnv))
  logInfo (← didText interface)

end IC.Export

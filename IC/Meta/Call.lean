import Lean
import IC.Call

/-!
What the compiler has to know of the functions of `IC.Call` that wait for other canisters.
-/

namespace IC

open Lean Elab Term Meta

/-- These wait for a call. -/
private def waits : List Name := [``await, ``tryAwait, ``awaitAll, ``tryAwaitAll]
/-- These take code for the context that they are used in. -/
private def takesCode : List Name := [``start, ``both, ``detach]

/-- The name in the documentation of a monad that cannot wait. -/
private def shown (m : Expr) : MessageData := match m with
  | .app (.const ``AtomicM _) (.const context _) => match context with
    | ``Context.any => "Read"
    | ``Context.replicated => "Write"
    | ``Context.query => "Query"
    | ``Context.init => "Init"
    | ``Context.preUpgrade => "PreUpgrade"
    | ``Context.inspect => "Inspect"
    | _ => m!"{m}"
  | _ => m!"{m}"

/-- Lean reads the arguments of a function first, and looks for the instances that it needs then. So
it would not know, when it reads the block in `start do …`, what the code can do there, and would
take it for code of the kind that its last line is. This tells it beforehand. And where nothing can
wait for another canister, this says so. -/
@[term_elab Lean.Parser.Term.app] def elabWaiting : TermElab := fun stx expectedType? => do
  let `($f:ident $args*) := stx | throwUnsupportedSyntax
  let .str _ last := f.getId.eraseMacroScopes | throwUnsupportedSyntax
  unless (waits ++ takesCode).any (·.getString! == last) do throwUnsupportedSyntax
  let [(name, [])] ← resolveGlobalName f.getId | throwUnsupportedSyntax
  if !(waits ++ takesCode).contains name || ((← getLCtx).findFromUserName? f.getId).isSome then throwUnsupportedSyntax
  let some expected := expectedType? | throwUnsupportedSyntax
  let some (m, _) ← isTypeApp? (← instantiateMVars expected) | throwUnsupportedSyntax
  if m.hasExprMVar then throwUnsupportedSyntax
  let c ← mkFreshExprMVar (mkConst ``Context)
  let some _ ← synthInstance? (← mkAppM ``MonadAsync #[m, c])
    | throwErrorAt f "`{f.getId.eraseMacroScopes}` is for code that waits for other canisters, and this is `{shown m}`, which cannot. `Async`, `Update` and `CompositeQuery` can"
  if waits.contains name || args.any (·.raw.isOfKind ``Parser.Term.namedArgument) then throwUnsupportedSyntax
  let function ← mkConstWithFreshMVarLevels name
  elabAppArgs function #[{ name := `m, val := .expr m }, { name := `c, val := .expr (← instantiateMVars c) }] (args.map (.stx ·)) expectedType?
    (explicit := false) (ellipsis := false)

end IC

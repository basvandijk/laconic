/-
The list of reserved words that `lake exe ic import` has, against the words that Lean reserves.
-/
import Lean
import IC.Import.Keywords

namespace Tests.Import

open Lean Elab Command

run_cmd do
  let words := (Parser.getTokenTable (← getEnv)).values.filter fun token => match token.toList with
    | c :: rest => isIdFirst c && rest.all isIdRest
    | [] => false
  let missing := words.filter (!IC.Import.keywords.contains ·)
  unless missing.isEmpty do throwError "IC/Import/Keywords.lean does not have {missing}"
  let extra := IC.Import.keywords.filter (!words.contains ·)
  unless extra.isEmpty do throwError "IC/Import/Keywords.lean has {extra}, which Lean does not reserve"

end Tests.Import

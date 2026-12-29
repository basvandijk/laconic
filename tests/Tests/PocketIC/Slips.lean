/-
What Lean says of slips in tests. For these, the library has words of its own, because what Lean would say without them is hard to understand, or
nothing at all.
-/
import IC.Test
open IC IC.Test

import_canister Calls from Calls
import_canister Sys from System
/-- Its module does nothing, and is only there to be installed. -/
import_canister Token from "did/token.did" "did/empty.wasm"

def alice := user "alice"

/-! ## Answers -/

/-- error: this is not done yet, so it has no answer: write `(← c.getCounter)` -/
#guard_msgs in
test "no arrow" do
  let c ← deploy Calls
  check c.getCounter == 0

/-- error: this is not done yet, so it has no answer: write `(← as alice c.getCounter)` -/
#guard_msgs in
test "no arrow before `as`" do
  let c ← deploy Calls
  check 0 < as alice c.getCounter

/-- error: this is not done yet, so it has no answer: write `(← counter)` -/
#guard_msgs in
test "a call with a name" do
  let c ← deploy Calls
  let counter := c.getCounter
  check counter == 0

/-- error: this is only submitted: write `(← sent.result)`, which waits for the answer -/
#guard_msgs in
test "a call that is only submitted" do
  let c ← deploy Calls
  let sent ← submit (c.add 5)
  check sent == 5

/-- error: the arrow is for the whole comparison here: write `(← c.getCounter)` -/
#guard_msgs in
test "an arrow without parentheses" do
  let c ← deploy Calls
  check ← c.getCounter == 0

/-- error: a test waits for each answer by itself: leave out `await` -/
#guard_msgs in
test "await" do
  let c ← deploy Calls
  check (← await c.getCounter) == 0

/-! ## Steps that do nothing -/

/-- error: this compares, and nothing happens with the result: write `check` before it -/
#guard_msgs in
test "no `check`" do
  let c ← deploy Calls
  (← c.getCounter) == 0

/-- error: this names something and does nothing with it: write `let _ ← …`, or leave it out -/
#guard_msgs in
test "a call that is not made" do
  let c ← deploy Calls
  let _ := c.add 5

/-- error: this names something and does nothing with it: write `let _ ← …`, or leave it out -/
#guard_msgs in
test "a check that nobody makes" do
  let c ← deploy Calls
  let _ : TestM Unit := do check (← c.getCounter) == 77

/--
warning: nothing uses `sent`

Note: This linter can be disabled with `set_option linter.unusedVariables false`
-/
#guard_msgs in
test "an answer that nobody asks for" do
  let c ← deploy Calls
  let sent ← submit (c.add 5)
  check (← c.getCounter) == 0

/--
warning: nothing uses `right`

Note: This linter can be disabled with `set_option linter.unusedVariables false`
-/
#guard_msgs in
test "one of two answers that nobody asks for" do
  let (left, right) := (1, 2)
  check left == 1

/--
warning: an error in this answer gets lost: without `let _ ←` the test fails if there is one

Note: This linter can be disabled with `set_option linter.lostAnswers false`
-/
#guard_msgs in
test "an answer that is thrown away, with its type" do
  let c ← deploy Calls
  let _ : Except Calls.Refusal Nat ← c.excepting 3
  check (← c.getCounter) == 8

/-! ## Patterns -/

/-- error: `n` is a new name in this pattern, and matches anything: write `_` if you mean that, and compare with `==` if not -/
#guard_msgs in
test "a name in a pattern" do
  let c ← deploy Calls
  let n ← c.add 5
  check (← c.add 5) matches n

/-- error: `tooMany` is a new name in this pattern, and matches anything: write `_` if you mean that, and compare with `==` if not -/
#guard_msgs in
test "a dot that is missing in a pattern" do
  let c ← deploy Calls
  check (← c.excepting 0) matches .error tooMany

/-- error: `n` is a new name in this pattern, and matches anything: write `_` if you mean that, and compare with `==` if not -/
#guard_msgs in
test "a name in a pattern that is only a part of the condition" do
  let c ← deploy Calls
  let n := 5
  check !((← c.excepting 3) matches .ok n) && true

/-- error: `n` is a new name in this pattern, and matches anything: write `_` if you mean that, and compare with `==` if not -/
#guard_msgs in
def withName (c : Calls) (n : Nat) : TestM Unit := do
  check (← c.excepting 3) matches .ok n

/-- error: `_` is for patterns: write `matches` in place of `==` -/
#guard_msgs in
test "a pattern after `==`" do
  let c ← deploy Calls
  check (← c.excepting 11) == .error (.tooMany (limit := _))

test "a pattern in another place" do
  let answers : Array (Except String Nat) := #[.ok 1, .error "no"]
  check (answers.filter (· matches .error _)).size == 1
  check (answers.map fun | .ok _ => 1 | .error _ => 2) == #[1, 2]

/--
error: Lean does not know what is compared with this pattern. A function with such a check needs a type for its result, such as `: TestM Unit`
-/
#guard_msgs (substring := true) in
def withoutType (c : Calls) := do
  check (← c.excepting 3) matches .ok _

/-! ## Users -/

/-- error: what alice does is one argument: write `as alice (c.add 5)` -/
#guard_msgs in
test "`as` without parentheses" do
  let c ← deploy Calls
  as alice c.add 5

/-- error: what somebody does is one argument: write `(as alice (c.add 5))` -/
#guard_msgs in
test "`as` without parentheses, in another word" do
  let c ← deploy Calls
  expectReject "only" as alice (c.add 5)

/-- error: `check` is a step: write `as alice do check …` -/
#guard_msgs in
test "`as` before a check" do
  let c ← deploy Calls
  as alice check (← c.getCounter) == 0

/-- error: somebody submits a call: write `as alice do submit (…)` -/
#guard_msgs in
test "`as` in a call that is submitted" do
  let c ← deploy Calls
  let sent ← submit (as alice (c.add 5))
  check (← sent.result) == 5

/--
error: `total` is a variable of the test, and `as …` cannot change it: let this block give a value, as in `total := total + (← as …)`
-/
#guard_msgs in
test "a variable that is changed inside of `as`" do
  let c ← deploy Calls
  let mut total := 0
  as alice do total := total + (← c.add 5)
  check total == 5

/-! ## Canisters -/

/--
error: could not synthesize default value for parameter 'arguments' using tactics
---
error: this canister is installed with a value of the type `String × Option Nat`, which comes after its name
-/
#guard_msgs in
test "no arguments for the installation" do
  let _ ← deploy Sys

/--
error: could not synthesize default value for parameter 'arguments' using tactics
---
error: this canister is installed with a value of the type `Token.Settings`, which comes after its name
-/
#guard_msgs in
test "no arguments for the installation of a canister that is no part of this project" do
  let _ ← deploy Token

/--
error: `Nowhere` is not compiled. If it is a file of this project, the library with the tests needs the library that it belongs to, and the lakefile has to say so, as in: needs = ["Nowhere"]. If it does, and Lake uses its artifact cache, the lakefile also needs this at its beginning: restoreAllArtifacts = true
-/
#guard_msgs in
import_canister Nowhere from Nowhere

/-- error: this has to be the name of a module, and not that of its file: `Calls` -/
#guard_msgs in
import_canister Nowhere from Calls.lean

/--
error: write the module of a canister of this project without quotes, as in `import_canister Nowhere from Main`. Any other canister has two files here: its `.did` file, and its WebAssembly module
-/
#guard_msgs in
import_canister Nowhere from "Calls.lean"

/-- error: `IC.Import` is not the main file of a canister: it has no `export_canister` -/
#guard_msgs in
import_canister Nowhere from IC.Import

/-- error: did/types.did has no service, so there is no canister to install -/
#guard_msgs in
import_canister Nowhere from "did/types.did" "did/empty.wasm"

/-- did/nothing.wasm does not exist -/
#guard_msgs (substring := true) in
import_canister Nowhere from "did/token.did" "did/nothing.wasm"

/-! ## Names of tests -/

test "a name" do check 1 == 1

/-- error: there is a test with this name already -/
#guard_msgs in
test "a name" do check 1 == 1

section
variable (n : Nat)
/-- error: this test mentions a `variable` of its section, which has no value here -/
#guard_msgs in
test "a variable of the section" do check n == 0
end

/-! ## Functions for tests

In a test, `let _ ← …` looks whether the answer is an error. In a function that it uses, nothing does. -/

/--
warning: an error in this answer gets lost: without `let _ ←` the test fails if there is one

Note: This linter can be disabled with `set_option linter.lostAnswers false`
-/
#guard_msgs in
def losesAnError (c : Calls) : TestM Unit := do
  let _ ← c.excepting 0

/--
warning: this names something and does not do it: leave out `let _ :=`

Note: This linter can be disabled with `set_option linter.lostAnswers false`
-/
#guard_msgs in
def doesNothing (c : Calls) : TestM Unit := do
  let _ := c.add 5

/--
warning: this names something and does not do it: leave out `let _ :=`

Note: This linter can be disabled with `set_option linter.lostAnswers false`
-/
#guard_msgs in
def checksNothing (c : Calls) : TestM Unit := do
  let _ : TestM Unit := do check (← c.getCounter) == 77

/--
warning: an error in this answer gets lost: without `let _ ←` the test fails if there is one

Note: This linter can be disabled with `set_option linter.lostAnswers false`
-/
#guard_msgs in
def losesAnErrorAsInMotoko (token : Token) : TestM Unit := do
  let _ ← token.mint alice 5

-- An answer of this type is no error.
#guard_msgs in
def losesNothing (c : Calls) : TestM Unit := do
  let _ ← c.add 5

/-! ## Words that are names elsewhere -/

inductive Kind where
  | small (size : Nat)

test "words of the library that are names of something else here" do
  let attempt (act : Id Nat) : Nat := act.run + 1
  let await (n : Nat) := n + 1
  let six := attempt do
    let four := 4
    return await four
  check six == 6

test "`test` ends an `inductive` before it, and is a name like others" do
  let test (check : Nat) := check + 1
  let check := test 1
  check check == 2

/-! ## The canisters that a test needs

They are compiled before it runs, so the test has to know them, also those that only a function of it installs. -/

partial def deployed (tries : Nat) : TestM Calls := do if tries == 0 then deploy Calls else deployed (tries - 1)

test "a canister that a function installs, which calls itself" do
  check (← (← deployed 2).getCounter) == 0

/-- info: Calls -/
#guard_msgs in
run_cmd do
  for info in Internal.testInfos.getState (← Lean.getEnv) do
    if info.name == "a canister that a function installs, which calls itself" then
      for program in info.programs do Lean.logInfo program.name

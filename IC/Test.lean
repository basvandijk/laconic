import IC
import IC.Test.Commands

/-!
Tests of canisters: `import IC.Test`.

    import IC.Test
    open IC.Test (deploy)

    import_canister Counter from Main

    test "it counts" do
      let counter ← deploy Counter
      check (← counter.add 5) == 5
      check (← counter.get) == 5

They are in `Tests.lean`, or in files in the folder `Tests`, and `lake test` runs them, on the Internet Computer that PocketIC simulates. For that the
lakefile needs two things:

    testDriver = "laconic/testRunner"

    [[lean_lib]]
    name = "Tests"
    needs = ["Main"]

`IC.Test.Basic` has the words that tests are written with, and `IC.Test.Commands` the commands `import_canister`, `test` and `check`.
`IC.Test.Interface` is for calls whose values have no Lean types. `IC.Test.Certified`, which a test has to import besides this module, checks answers with
a proof. `IC.Test.Run` is the program that runs the tests, and `lake test -- --help` says what it can do.
-/

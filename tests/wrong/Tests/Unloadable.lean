/-
A file that cannot be loaded.
-/
import IC.Test
open IC.Test

initialize nothing : Unit ← throw (IO.userError "this file needs something that is not there")

/-- Never runs. -/
test "a test in a file that cannot be loaded" do check 1 == 1

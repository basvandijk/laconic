/-
A test that ends its process by itself. That can hang, since other threads still work there, and then the runner ends it.
-/
import IC.Test
open IC.Test

/-- ✗ -/
test "a test that ends its process" do
  (IO.Process.exit 0 : IO Unit)

/-- ✗ check 1 == 2 -/
test "a mistake beside a process that ends" do
  IO.sleep 1500
  check 1 == 2

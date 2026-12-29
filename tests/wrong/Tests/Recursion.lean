/-
A test that ends its process, since it needs too much of the stack.
-/
import IC.Test
open IC.Test

partial def deeper (n : Nat) : Nat := if n == 0 then 0 else 1 + deeper (n + 1)

/-- ✗ the program that ran this test has ended, with the status 134 -/
test "a function that calls itself without an end" do
  check deeper 1 == 5

/-- ✗ check 1 == 2 -/
test "a mistake beside a crash" do
  IO.sleep 100
  check 1 == 2

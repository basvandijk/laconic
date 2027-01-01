/-
Panics of Lean, which only print something and go on. Each of these tests should fail.
-/
import IC.Test
open IC.Test

import_canister Till from Till

def numbers : Array Nat := #[1, 2]

/-- A constant that panics when somebody needs it first. -/
def expected : Nat := numbers[7]!

/-- ✗ in line 17 or before, a panic: Error: index out of bounds -/
test "a panic" do
  let x := numbers[numbers.size + 5]!
  check x == 0

/-- ✗ a panic: Error: index out of bounds -/
test "a panic after the last step" do
  check 1 == 1
  if numbers[numbers.size + 8]! == 1 then return

/-- The last one, which has to be there. -/
def Array.final (xs : Array Nat) : Nat := xs[xs.size - 1]!

/-- ✗ check !none.isEmpty && none.final == 3
none: #[] -/
test "a value that a failure cannot show" do
  let none : Array Nat := #[]
  check !none.isEmpty && none.final == 3

/-- ✗ a panic: Error: index out of bounds -/
test "a panic in a task" do
  let task ← (IO.asTask (do return numbers[numbers.size + 7]! : IO Nat) : IO _)
  check (← (IO.ofExcept task.get : IO _)) == 0

/-- ✗ a panic: Error: index out of bounds -/
test "a panic in one of several steps" do
  let found ← concurrently #[do IO.sleep 1; return numbers[numbers.size + 6]!, return 0]
  check found == #[0, 0]

/-- ✗ a panic: Error: index out of bounds -/
test "a panic after something that the test has printed" do
  IO.print "progress: ."
  check numbers[numbers.size + 9]! == 0

/-- ✗ a panic: PANIC at Option.get! -/
test "an option without a value" do check (none : Option Nat).get! == 0

/-- ✗ a panic: Error: index out of bounds -/
test "a constant" do check expected == 0

/-- ✗ a panic: Error: index out of bounds -/
test "the same constant again" do check expected == 0

/-- ✗ a panic: PANIC at ic0.time: this is a system call, which only a canister can make -/
test "a system call" do check (← (IC.System.time : IO UInt64)) == 0

stable state scores : IC.StableMap String Nat

/-- ✗ this `stable state` is not there, so nothing can be written to it…outside of a canister, as in a test that calls this function itself, there is none -/
test "a `stable state` that the test writes to itself" do
  check (← (scores.size : IC.Read Nat).toBaseIO) matches .ok 0
  if let .error e ← (scores.insert "ann" 5).toBaseIO then fail (toString e)

/-- ✓ | [TRAP]: …Error: index out of bounds -/
test "a panic of a canister, whose logs the test prints" do
  let till ← deploy Till
  expectReject "index out of bounds" (till.digit 5)
  for line in ← logs till do IO.println line

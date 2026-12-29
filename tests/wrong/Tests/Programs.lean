/-
Tests that start programs, or print something themselves. These are fine.
-/
import IC.Test
open IC.Test

/-- ✓ -/
test "a program that prints without an end of the line" do
  let child ← IO.Process.spawn { cmd := "printf", args := #["%s", "no end"] }
  check (← child.wait) == 0

/-- ✓ -/
test "a program that reads its input" do
  let child ← IO.Process.spawn { cmd := "cat", stdout := .null }
  check (← child.wait) == 0

/-- ✓ -/
test "a program that goes on in a session of its own" do
  let child ← IO.Process.spawn { cmd := "sh", args := #["-c", "sleep 60 &"], setsid := true }
  check (← child.wait) == 0

/-- ✓ -/
test "a program that nobody waits for" do
  let _ ← IO.Process.spawn { cmd := "sleep", args := #["60"] }
  check true

/-- ✓ | one, from Lean
| two, from Lean -/
test "lines that the test prints" do
  IO.println "one, from Lean"
  IO.print "two, "
  IO.eprintln "from Lean"
  check true

/-- ✓ | ÿ -/
test "bytes that are no text" do
  (← IO.getStdout).write ⟨#[0xff, 0x0a]⟩
  let child ← IO.Process.spawn { cmd := "printf", args := #["\\377\\n"] }
  check (← child.wait) == 0

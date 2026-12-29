/-
A test with programs that do not end by themselves. Its runs are killed in several ways, and nothing may be left of them.
-/
import IC.Test
open IC.Test

test "programs that do not end" do
  let _ ← IO.Process.spawn { cmd := "sleep", args := #["7777"], stdout := .null }
  discard <| IO.Process.output { cmd := "sh", args := #["-c", "sleep 7777 & sleep 7777"] }

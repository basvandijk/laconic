import IC.Test.Run

/-!
The program that `lake test` starts. It is a file of its own, since `lake exe ic` has a `main` too, and nothing can import both.
-/

/-- Ends also if a program that a test has started still has the output of this one, whether all went well or not. -/
unsafe def main (args : List String) : IO UInt32 := do
  let status ← try IC.Test.Run.main args catch e => do
    discard <| (IO.eprintln s!"uncaught exception: {e}" : IO Unit).toBaseIO
    pure 1
  IO.Process.forceExit status.toUInt8

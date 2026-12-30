/-
Scripts in JavaScript that a test asks something, for what only Node.js can do.
-/
import Lean.Data.Json
open Lean (Json)

/-- A script that runs. It answers each line of its input, which is JSON, with a line of JSON, and ends with its input. -/
structure Script where
  file : String
  process : IO.Process.Child { stdin := .piped, stdout := .piped, stderr := .piped }
  /-- All that it writes to its standard error. -/
  errors : Task (Except IO.Error String)

/-- Starts a script. The file is relative to the folder of the tests. -/
def Script.start (file : String) (arguments : Array String := #[]) : IO Script := do
  let process ← IO.Process.spawn { cmd := "node", args := #[file] ++ arguments, stdin := .piped, stdout := .piped, stderr := .piped }
  return { file, process, errors := ← IO.asTask (prio := .dedicated) process.stderr.readToEnd }

def Script.ask (script : Script) (question : Json) : IO Json := do
  let answer ← try
      script.process.stdin.putStrLn question.compress
      script.process.stdin.flush
      script.process.stdout.getLine
    catch _ => pure ""
  if answer.isEmpty then
    throw <| .userError s!"{script.file} has ended with status {← script.process.wait}:\n{← IO.ofExcept script.errors.get}"
  match Json.parse answer with
  | .ok answer => return answer
  | .error _ => throw <| .userError s!"{script.file} has written this, which is not JSON: {answer}"

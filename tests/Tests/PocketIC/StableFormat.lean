/-
What is in stable memory has to be readable for all later versions of this library. The files in `tests/formats` have the stable memory of canisters that
earlier ones have written. They stay as they are. If the format changes, such that the old one can still be read, there has to be a new file as well:
`FORMAT=name lake test -- "what several versions write"` writes `tests/formats/name.gz`.
-/
import IC.Test
import Tests.Upgrading
open IC IC.Test

import_canister Format from StableFormat

/-- Upgrades a canister with this stable memory, and looks whether everything is there. -/
def upgradeWith (c : Format) (memory : ByteArray) : TestM Unit := do
  -- The old version has written its `state` already. Its hook would do it once more, with the library as it is now.
  upgrade c (arguments := some false) (options := skipping)
  check (← c.check) == #[]
  -- All types are the same to this version, so there is nothing to write, except for the names in the region of the `state`. This has the first 128 pages
  -- behind page 0.
  check memory[40 + 8 * 255]? == some 254
  let after ← stableMemory c
  let isAsBefore (start stop : Nat) : Bool := memory.extract start stop == after.extract start stop
  check isAsBefore 0 pageSize
  check isAsBefore (129 * pageSize) (max memory.size after.size)

/-! ## The files -/

def formats : System.FilePath := "formats"

/-- The contents of a file that `gzip` has made. -/
def unpack (file : System.FilePath) : IO ByteArray := do
  let gzip ← IO.Process.spawn { cmd := "gzip", args := #["--decompress", "--stdout", file.toString], stdout := .piped }
  let bytes ← gzip.stdout.readBinToEnd
  unless (← gzip.wait) == 0 do throw <| .userError s!"{file} cannot be read"
  return bytes

test "what several versions write" do
  let c ← deploy Format true
  check (← c.check) == #[]
  let args(pages, first) ← c.free
  check pages > 0
  check first > 0
  c.save
  let memory ← stableMemory c
  if let some name ← IO.getEnv "FORMAT" then
    if ← (formats / s!"{name}.gz").pathExists then fail s!"there is a file {name}.gz already, which has to stay as it is"
    IO.FS.createDirAll formats
    IO.FS.writeBinFile (formats / name) memory
    discard <| IO.Process.run { cmd := "gzip", args := #["-9", "--no-name", (formats / name).toString] }
  upgradeWith c memory

test "what earlier versions of the library have written" do
  let files ← formats.readDir
  -- There is one from the first version that had a `stable state`.
  check files.any (·.fileName == "1.gz")
  for file in files do step file.fileName do
    let c ← deploy Format false
    let memory ← unpack file.path
    setStableMemory c memory
    upgradeWith c memory
    -- And it can go on with it.
    c.change
    check (← c.check) == #[]
    upgrade c (arguments := some false)
    check (← c.check) == #[]

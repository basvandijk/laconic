import IC
import Shared.StableTrees

/-! The store of a canister that runs. -/

namespace Shared

open IC IC.Stable

/-- What is wrong with the pages of the store, or nothing. Each has to be a part of one structure, or free. And if the directory says that a type has no
values, there must be none. -/
def storeErrors : Read (Array String) := do
  let mut trees := #[StableTree.directory]
  let mut errors := #[]
  let directory : StableTree.Range := { root := StableTree.directory }
  let mut cursor ← treeBegin directory
  repeat
    cursor ← treeNext directory cursor
    if !cursor.isEntry then break
    let .ok entry := decodeCandid Entry cursor.value | fail "the directory cannot be read"
    trees := trees.push entry.root
    let values : StableTree.Range := { root := entry.root, valueLimit := some IC.Candid.Stored.maxNumberSize }
    let mut value ← treeBegin values
    repeat
      value ← treeNext values value
      if !value.isEntry then break
      let i := (IC.Candid.Stored.generationOf value.value).getD entry.generations.size
      if entry.generations[i]?.all (·.empty) then
        errors := errors.push s!"the tree with the root {entry.root} has a value with the number {i}, and the directory has none"
        break
  let (_, found) ← (StableTrees.checkStore (m := BaseIO) trees).run {}
  return errors ++ found.errors

end Shared

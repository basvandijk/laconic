import IC
open IC

/-! Large values where the compiler makes no code for their types. Then the code for all types runs, and that has to be a loop
too. -/

/-! ## The compiler does not see into the instance -/

structure Unseen (α : Type) where
  value : α

/-- There is a case distinction in this, in `default?`. That is enough. -/
instance [CandidType α] : CandidType (Unseen α) where
  type := CandidType.type α
  encode x := CandidType.encode x.value
  decode := (CandidType.decode (α := α)).map (⟨·⟩)
  default? := (CandidType.default? (α := α)).map (⟨·⟩)

structure Page where
  items : Array String
  next : Option Nat
  deriving CandidType

state array : Unseen (Array String) := ⟨#[]⟩
state list : Unseen (List String) := ⟨[]⟩
state hashMap : Unseen (Std.HashMap String Nat) := ⟨{}⟩
state hashSet : Unseen (Std.HashSet String) := ⟨{}⟩
state treeMap : Unseen (Std.TreeMap String Nat) := ⟨{}⟩
state treeSet : Unseen (Std.TreeSet String) := ⟨{}⟩
state page : Unseen Page := ⟨{ items := #[], next := none }⟩

@[update] def setArray (x : Unseen (Array String)) : Update Unit := array.set x
@[update] def setList (x : Unseen (List String)) : Update Unit := list.set x
@[update] def setHashMap (x : Unseen (Std.HashMap String Nat)) : Update Unit := hashMap.set x
@[update] def setHashSet (x : Unseen (Std.HashSet String)) : Update Unit := hashSet.set x
@[update] def setTreeMap (x : Unseen (Std.TreeMap String Nat)) : Update Unit := treeMap.set x
@[update] def setTreeSet (x : Unseen (Std.TreeSet String)) : Update Unit := treeSet.set x
@[update] def setPage (x : Unseen Page) : Update Unit := page.set x

@[query] def getArray : Query (Unseen (Array String)) := array.get
@[query] def getList : Query (Unseen (List String)) := list.get
@[query] def getHashMap : Query (Unseen (Std.HashMap String Nat)) := hashMap.get
@[query] def getHashSet : Query (Unseen (Std.HashSet String)) := hashSet.get
@[query] def getTreeMap : Query (Unseen (Std.TreeMap String Nat)) := treeMap.get
@[query] def getTreeSet : Query (Unseen (Std.TreeSet String)) := treeSet.get
@[query] def getPage : Query (Unseen Page) := page.get

/-! ## The instance is an argument

These functions get it when they run. The methods give `n`. -/

@[noinline, nospecialize] def again {α : Type} [CandidType α] (a : α) : Query α := do
  match decodeCandid α (encodeCandid a) with
  | .ok a => return a
  | .error e => fail (toString e)

@[query] def numbers (n : Nat) : Query Nat := do
  let numbers ← again (Array.range n)
  return if numbers == Array.range n then numbers.size else 0
@[query] def hashed (n : Nat) : Query Nat := do
  let numbers ← again (Std.HashSet.ofArray (Array.range n))
  return if (Array.range n).all numbers.contains then numbers.size else 0

@[noinline, nospecialize] def show' {α : Type} [Repr α] (a : α) : String := toString (repr a)

@[query] def bytes (n : Nat) : Query Nat := return ((show' (ByteArray.mk (Array.replicate n 0xab))).splitOn "ab").length - 1

export_canister

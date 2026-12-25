import IC
open IC

/-! Large values in types that `CandidType.via` represents. The compiler does not see what is in such an instance, and makes no
code for the type. So the code for all types runs, and that has to be a loop too. -/

structure Represented (α : Type) where
  value : α
instance [CandidType α] : CandidType (Represented α) := .via (·.value) (.ok ⟨·⟩)

structure Page where
  items : Array String
  next : Option Nat
  deriving CandidType

state array : Represented (Array String) := ⟨#[]⟩
state list : Represented (List String) := ⟨[]⟩
state hashMap : Represented (Std.HashMap String Nat) := ⟨{}⟩
state hashSet : Represented (Std.HashSet String) := ⟨{}⟩
state treeMap : Represented (Std.TreeMap String Nat) := ⟨{}⟩
state treeSet : Represented (Std.TreeSet String) := ⟨{}⟩
state page : Represented Page := ⟨{ items := #[], next := none }⟩

@[update] def setArray (x : Represented (Array String)) : Update Unit := array.set x
@[update] def setList (x : Represented (List String)) : Update Unit := list.set x
@[update] def setHashMap (x : Represented (Std.HashMap String Nat)) : Update Unit := hashMap.set x
@[update] def setHashSet (x : Represented (Std.HashSet String)) : Update Unit := hashSet.set x
@[update] def setTreeMap (x : Represented (Std.TreeMap String Nat)) : Update Unit := treeMap.set x
@[update] def setTreeSet (x : Represented (Std.TreeSet String)) : Update Unit := treeSet.set x
@[update] def setPage (x : Represented Page) : Update Unit := page.set x

@[query] def getArray : Query (Represented (Array String)) := array.get
@[query] def getList : Query (Represented (List String)) := list.get
@[query] def getHashMap : Query (Represented (Std.HashMap String Nat)) := hashMap.get
@[query] def getHashSet : Query (Represented (Std.HashSet String)) := hashSet.get
@[query] def getTreeMap : Query (Represented (Std.TreeMap String Nat)) := treeMap.get
@[query] def getTreeSet : Query (Represented (Std.TreeSet String)) := treeSet.get
@[query] def getPage : Query (Represented Page) := page.get

/-! ## Whatever the compiler sees

These functions get an instance as an argument when they run. The methods give `n`. -/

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

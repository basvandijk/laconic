import IC.StableKey.Instances

/-!
The keys of a type with several constructors: the number of the constructor, then its arguments.
-/

namespace IC.StableKey

/-- One of the constructors of `α`. -/
structure Constructor (α : Type) : Type 1 where
  name : String
  /-- The types of its arguments, as a tuple. -/
  {Args : Type}
  [key : StableKey Args]
  /-- Applies it, unless the arguments do not satisfy what it demands of them. -/
  make : Args → Option α
  /-- What it demands of them. -/
  conditions : List Candid.Condition := []
  /-- Their format with their names, so that two of them cannot change places unnoticed. -/
  format : StableKey.Format := key.format

attribute [instance] Constructor.key

/-- A value as its constructor's number and arguments. -/
abbrev Parts (cs : Array (Constructor α)) := (i : Fin cs.size) × cs[i].Args

def readConstructor (cs : Array (Constructor α)) (bytes : ByteArray) (pos : Nat) : Step α :=
  readCount bytes pos .error fun i pos =>
    if h : i < cs.size then match cs[i].key.read bytes pos with
      | .ok x pos => match cs[i].make x with
        | some a => .ok a pos
        | none => .error
      | .error => .error
    else .error

def readLastConstructor (cs : Array (Constructor α)) (bytes : ByteArray) (pos : Nat) : Option α :=
  readCount bytes pos none fun i pos => if h : i < cs.size then (cs[i].key.readLast bytes pos).bind cs[i].make else none

/-- The number of the constructor, which is one byte if it is less than 255, and the arguments. `type` is the name of the type. -/
@[reducible] def ofConstructors (type : StableKey.Format.TypeName) (cs : Array (Constructor α)) (parts : α → Parts cs)
    (h : ∀ a, cs[(parts a).1].make (parts a).2 = some a) : StableKey α := .ofLists
  (fun a bs => let ⟨i, x⟩ := parts a; cs[i].key.push x (pushCount i bs))
  (fun a bs => let ⟨i, x⟩ := parts a; cs[i].key.pushLast x (pushCount i bs))
  (readConstructor cs) (readLastConstructor cs)
  (.named type (.constructors (cs.toList.map fun c => (c.name, c.conditions.foldr .where c.format))))
  (fun a => count (parts a).1 ++ bytes (parts a).2)
  (fun a => count (parts a).1 ++ last (parts a).2)
  (fun a bs => by simp [list_push_key, list_pushCount])
  (fun a bs => by simp [list_pushLast_key, list_pushCount])
  (fun a {bs before after} hb => by
    have value := read_bytes (parts a).2 (before := before ++ count (parts a).1) (after := after) (by simpa using hb)
    rw [List.length_append] at value
    have := h a
    simp only [Fin.getElem_fin] at value this
    rw [readConstructor, readCount_count (parts a).1 (after := bytes (parts a).2 ++ after) _ _ (by simpa using hb)]
    simp [value, this, Nat.add_assoc])
  (fun a {bs before} hb => by
    have value := read_last (parts a).2 (before := before ++ count (parts a).1) (by simpa using hb)
    rw [List.length_append] at value
    have := h a
    simp only [Fin.getElem_fin] at value this
    rw [readLastConstructor, readCount_count (parts a).1 (after := last (parts a).2) _ _ (by simpa using hb)]
    simp [value, this])

/-- The keys of a type whose constructors have no arguments. They have the same bytes, but this does without a case for each constructor, of which
there can be hundreds. -/
@[reducible] def ofEnumeration (type : StableKey.Format.TypeName) (names : List String) (index : α → Nat) (make : Nat → Option α)
    (h : ∀ a, make (index a) = some a) : StableKey α := .ofList
  (fun a bs => pushCount (index a) bs)
  (fun bytes pos => readCount bytes pos .error fun i pos => match make i with
    | some a => .ok a pos
    | none => .error)
  (.named type (.constructors (names.map (·, .fields []))))
  (fun a => count (index a))
  (fun a bs => list_pushCount (index a) bs)
  (fun a {bs before after} hb => by rw [readCount_count (index a) _ _ hb, h])

/-! ## Their order

What follows is used by `deriving OrderedKey`. -/

theorem _root_.IC.OrderedKey.ofEnumeration [Ord α] {type : StableKey.Format.TypeName} {names : List String} {index : α → Nat} {make : Nat → Option α}
    {h : ∀ a, make (index a) = some a} (order : ∀ a b, compare a b = compare (index a) (index b)) :
    letI := StableKey.ofEnumeration type names index make h; OrderedKey α :=
  letI := StableKey.ofEnumeration type names index make h
  .ofList (fun a => count (index a))
    (fun a => by show list (pushCount (index a) .empty) = _; simp [list_pushCount])
    (fun a => by show list (pushCount (index a) .empty) = _; simp [list_pushCount])
    (fun a b r s => by rw [compare_count, order])

/-- Two keys, each a number and other bytes. -/
theorem compare_numbered {i j : Nat} {a b r s : List UInt8} {o : Ordering} (h : (compare i j).then (compare (a ++ r) (b ++ s)) = o) :
    compare ((count i ++ a) ++ r) ((count j ++ b) ++ s) = o := by
  rw [List.append_assoc, List.append_assoc, compare_count, h]

theorem compare_numbered_last {i j : Nat} {a b : List UInt8} {o : Ordering} (h : (compare i j).then (compare a b) = o) :
    compare (count i ++ a) (count j ++ b) = o := by
  rw [compare_count, h]

/-- What comes behind the numbers of two constructors counts if they are the same, and otherwise it does not. -/
theorem then_same (i : Nat) (o : Ordering) : (compare i i).then o = o := by rw [Nat.compare_eq_eq.mpr rfl]; rfl

theorem then_other {i j : Nat} (h : Nat.beq i j = false) (o p : Ordering) : (compare i j).then o = (compare i j).then p := by
  cases e : compare i j <;> simp_all

/-- The order of tuples, in the form that `deriving Ord` gives the order of their components: `x.then (y.then (z.then .eq))`. -/
theorem compare_pair [Ord α] [Ord β] (s t : α × β) {o : Ordering} (h : compare s.2 t.2 = o) :
    (letI := lexOrd (α := α) (β := β); compare s t) = (compare s.1 t.1).then o := by subst h; rfl

theorem compare_end [Ord α] (a b : α) : compare a b = (compare a b).then .eq := Ordering.then_eq.symm

theorem _root_.IC.OrderedKey.ofBytes [Ord α] [StableKey α]
    (h : ∀ (a b : α) (r s : List UInt8), compare (bytes a ++ r) (bytes b ++ s) = (compare a b).then (compare r s))
    (h' : ∀ a b : α, compare (last a) (last b) = compare a b) : OrderedKey α :=
  .ofLists bytes last (fun _ => rfl) (fun _ => rfl) h h'

end IC.StableKey

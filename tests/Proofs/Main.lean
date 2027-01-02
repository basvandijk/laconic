/-
What is proved about the search trees of `stable state` (IC/StableTree), in one theorem: `every_program_is_right`.

A program begins with empty memory and opens the store. Then it does what it likes: it makes trees and drops them, inserts, erases and looks up,
has loops in which it does all of that, too, and is upgraded. What it does next can depend on the answers. The theorem says that every operation has
a result, and that each answer is the one that sorted maps would give. If the answer is that there is not enough memory, there is not enough
(`Op.Meets`).

`Maps` are the sorted maps, `Op.Meets` says what the right answers are, and the rest is about programs. The entries of a map are a list here, and
`put`, `without`, `look` (Proofs/Defs.lean) and `Range.ahead` (Proofs/Loops.lean) do with lists what the operations do with trees. At the end of
this file is why they are what one expects of a map.

The code is the one that runs in canisters. The memory is a model (Proofs/Model.lean): an access outside of a page, or of the pages that there are,
has no result there. So the theorem also says that nothing of the kind happens. What the proofs do not cover:

- how many pages a tree takes, and how many a change writes, which is tested (tests/StableTreeTest.lean)
- the memory of a canister: the instance `Memory BaseIO` and its functions in C (IC/StableMap/Memory.lean), and the regions of stable memory
- what makes keys and values of bytes, which has proofs and tests of its own (IC/StableKey, IC/Candid)
- Lean's compiler, Lasm, and the Internet Computer
- a program that writes to the store's region by other means
-/
import Proofs.Insert
import Proofs.Erase
import Proofs.Loops

namespace IC.StableTree

/-! ## What the trees should be -/

/-- What a program knows of the store. -/
structure Maps where
  /-- The entries of each tree, by the number of its first page. `none` if there is no such tree. -/
  of : Nat → Option (List (Bytes × Bytes))
  /-- The places that loops have come to. -/
  places : List (Range × Cursor)

namespace Maps

/-- A new store has one tree, the directory. -/
def new : Maps := { of := fun root => if root = directory then some [] else none, places := [] }

/-- The tree has these entries now. -/
def set (maps : Maps) (root : Nat) (entries : List (Bytes × Bytes)) : Maps := { maps with of := fun r => if r = root then some entries else maps.of r }

/-- The tree is not there any more, and no loop over it goes on. -/
def drop (maps : Maps) (root : Nat) : Maps :=
  { of := fun r => if r = root then none else maps.of r, places := maps.places.filter fun x => x.1.root ≠ root }

/-- A loop has come to this place. -/
def at_ (maps : Maps) (range : Range) (cursor : Cursor) : Maps := { maps with places := (range, cursor) :: maps.places }

end Maps

/-- The key that a loop came to last, if it has come to one. -/
def Cursor.lastKey (cursor : Cursor) : Option Bytes := if cursor.hasBegun then some cursor.key.list else none

/-- The operations on a store, with the types of their answers. -/
inductive Op : Type → Type where
  | create : Op (Option Nat)
  | drop (root : Nat) : Op Unit
  | insert (root : Nat) (key value : ByteArray) : Op Inserted
  | erase (root : Nat) (key : ByteArray) : Op Bool
  | clear (root : Nat) : Op Unit
  | get? (root : Nat) (key : ByteArray) : Op (Option ByteArray)
  | contains (root : Nat) (key : ByteArray) : Op Bool
  | size (root : Nat) : Op Nat
  | begin (range : Range) : Op Cursor
  | next (range : Range) (cursor : Cursor) : Op Cursor

namespace Op

/-- The code of the operation. -/
def run [Monad m] [Memory m] : Op α → m α
  | create => StableTree.create
  | drop root => StableTree.drop root
  | insert root key value => StableTree.insert root key value
  | erase root key => StableTree.erase root key
  | clear root => StableTree.clear root
  | get? root key => StableTree.get? root key
  | contains root key => StableTree.contains root key
  | size root => StableTree.size root
  | begin range => range.begin
  | next range cursor => range.next cursor

/-- The tree has to be there, and a loop goes on from a place that it has come to. -/
def IsAllowed (now : Maps) : Op α → Prop
  | create => True
  | drop root | insert root _ _ | erase root _ | clear root | get? root _ | contains root _ | size root => (now.of root).isSome
  | begin range => (now.of range.root).isSome
  | next range cursor => (range, cursor) ∈ now.places

/-- The memory cannot have so many pages more, also after what was in dropped trees has been used again. -/
def _root_.IC.StableTree.Mem.IsShortOf (s : Mem) (pages : Nat) : Prop := s.limit < s.size + (pages - freePages s) ∧ (s.page 0).word 32 = 0

/-- Is this answer right, and are these the maps afterwards? The memory is `s` before the operation and `s'` after it. -/
def Meets (S : Nat) (s s' : Mem) (now : Maps) : (op : Op α) → (answer : α) → (after : Maps) → Prop
  | create, some root, after => now.of root = none ∧ after = now.set root []
  | create, none, after => s'.IsShortOf 2 ∧ after = now
  | drop root, _, after => after = now.drop root
  | insert root key value, answer, after => ∃ es, now.of root = some es ∧ match answer with
    | .new => look key.list es = none ∧ after = now.set root (put key.list value.list es)
    | .replaced => look key.list es ≠ none ∧ after = now.set root (put key.list value.list es)
    | .keyTooLarge => S / 8 < key.size ∧ after = now
    -- It may need a page for each level, three more, and those of a value that is outside of the tree. A tree with 1000 levels gets no more of them. Usually
    -- three or four are enough for all the memory that there can be.
    | .noMemory => (maxLevel ≤ levelOf (s.page root) ∨ s'.IsShortOf (levelOf (s.page root) + 3 + piecesOf (Model S) value.size)) ∧ after = now
  | erase root key, answer, after => ∃ es, now.of root = some es ∧ answer = (look key.list es).isSome ∧ after = now.set root (without key.list es)
  | clear root, _, after => after = now.set root []
  | get? root key, answer, after => ∃ es, now.of root = some es ∧ answer.map ByteArray.list = look key.list es ∧ after = now
  | contains root key, answer, after => ∃ es, now.of root = some es ∧ answer = (look key.list es).isSome ∧ after = now
  | size root, answer, after => ∃ es, now.of root = some es ∧ answer = es.length ∧ after = now
  | begin range, answer, after => answer.lastKey = none ∧ after = now.at_ range answer
  | next range cursor, answer, after => ∃ es, now.of range.root = some es ∧ after = now.at_ range answer ∧
    match range.ahead cursor.lastKey es with
    | (key, value) :: _ => answer.isEntry = true ∧ answer.key.list = key ∧ answer.value.list = firstOf range.valueLimit value ∧ answer.lastKey = some key
    | [] => answer.isEntry = false ∧ answer.lastKey = cursor.lastKey

end Op

/-- What a canister does with the store, in all of its versions. What it does next can depend on the answers. -/
inductive Program (α : Type) : Type 1 where
  | done (a : α)
  | ask {β : Type} (op : Op β) (next : β → Program α)
  /-- The next version opens the store. What was in the heap is gone, so no loop goes on. -/
  | upgrade (next : Program α)

namespace Program

/-- The program only uses trees that are there, and places that loops have come to, whichever right answers it gets. -/
def IsAllowed (S : Nat) : Program α → Maps → Prop
  | done _, _ => True
  | ask op next, now => op.IsAllowed now ∧ ∀ s s' answer after, op.Meets S s s' now answer after → (next answer).IsAllowed S after
  | upgrade next, now => next.IsAllowed S { now with places := [] }

/-- If the program begins with the memory `s`, in which there should be these maps, all of its operations have a result, one after the other, and all
answers are right. An operation leaves the limit of the memory as it is, but between two of them it can change, since there are other regions. An
upgrade finds the memory as it was, and only `moves`, which is in the heap, has other numbers. -/
def IsRight (S : Nat) : Program α → (s : Mem) → (now : Maps) → Prop
  | done _, _, _ => True
  | ask op next, s, now => ∃ answer s' after, op.run (m := Model S) s = some (answer, s') ∧ s'.limit = s.limit ∧ op.Meets S s s' now answer after ∧
      ∀ limit limit_le, (next answer).IsRight S { s' with limit, limit_le } after
  | upgrade next, s, now => ∀ moves, openStore (m := Model S) { s with moves } = some (.ok (), { s with moves }) ∧
      next.IsRight S { s with moves } { now with places := [] }

end Program

/-! ## The proofs -/

section
variable {S : Nat} [PageSize S] {s s' : Mem} {now : Maps} {roots : List Nat}

/-- The store in this memory has these trees, and the places of loops are what they should be. -/
structure Represents (S : Nat) (s : Mem) (roots : List Nat) (maps : Maps) : Prop where
  store : StoreOk S s roots
  of : ∀ root, maps.of root = if root ∈ roots then some (entries S s root) else none
  places : ∀ x ∈ maps.places, x.1.root ∈ roots ∧ x.1.CursorOk s x.2.lastKey x.2

omit [PageSize S] in
/-- The order of the trees does not matter. -/
private theorem StoreOk.perm {roots' : List Nat} (h : StoreOk S s roots) (hp : roots.Perm roots') : StoreOk S s roots' :=
  ⟨h.accounts.perm (hp.flatMap_right _), fun root hr => h.root root (hp.mem_iff.2 hr), h.room⟩

omit [PageSize S] in
/-- The same pages have the same trees. -/
private theorem StoreOk.of_same (h : StoreOk S s roots) (hp : s'.page = s.page) (hs : s'.size = s.size) :
    StoreOk S s' roots ∧ ∀ root, entries S s' root = entries S s root := by
  have page (q : Nat) : s'.page q = s.page q := congrFun hp q
  have pages (root : Nat) : treePages S s' root = treePages S s root := by simp only [treePages, page]; exact pagesOf_congr fun q _ => page q
  have same (root : Nat) : entries S s' root = entries S s root := by simp only [entries, page]; exact entriesOf_congr fun q _ => page q
  refine ⟨⟨?_, fun root hr => ?_, ?_⟩, same⟩
  · rw [funext pages]
    exact h.accounts.change (fun q _ => page q) (hs ▸ Nat.le_refl _) (hs ▸ h.accounts.size_le)
  · have ok := h.root root hr
    refine ⟨?_, ?_, ?_⟩
    · rw [page]; exact ok.tree.congr fun q _ => page q
    · rw [page]; exact ok.level
    · rw [page, same]; exact ok.size
  · simp only [freePages, page, hs]; exact h.room

omit [PageSize S] in
/-- A tree is there once. -/
private theorem StoreOk.notMem {root : Nat} (h : StoreOk S s (root :: roots)) : root ∉ roots := fun hr => by
  have := h.accounts.nodup
  rw [List.flatMap_cons, List.nodup_append] at this
  exact this.2.2 _ mem_pagesOf _ (List.mem_flatMap.2 ⟨root, hr, mem_pagesOf⟩) rfl

namespace Represents

omit [PageSize S] in
private theorem isThere (h : Represents S s roots now) {root : Nat} (hr : (now.of root).isSome) : root ∈ roots ∧ now.of root = some (entries S s root) := by
  rw [h.of] at hr ⊢
  split at hr
  · next hm => exact ⟨hm, ite_eq_left hm⟩
  · simp at hr

omit [PageSize S] in
private theorem lastKey_eq {r : Range} {last : Option Bytes} {c : Cursor} (h : r.CursorOk s last c) : c.lastKey = last := by
  rw [Cursor.lastKey, h.begun]
  cases last with
  | none => rfl
  | some k => simp [h.key k rfl]

omit [PageSize S] in
/-- An operation on one tree. -/
private theorem change (h : Represents S s roots now) {root : Nat} {es : List (Bytes × Bytes)} (hr : root ∈ roots) (hc : Changes S s s' roots root)
    (he : entries S s' root = es) : Represents S s' roots (now.set root es) where
  store := hc.store
  of r := by
    simp only [Maps.set, h.of]
    split
    · next e => subst e; rw [ite_eq_left hr, he]
    · next e =>
      split
      · next hm => rw [hc.others r hm e]
      · rfl
  places x hx := ⟨(h.places x hx).1, (h.places x hx).2.change (hc.stays _ (h.places x hx).1)⟩

omit [PageSize S] in
/-- An operation on one tree that has left it as it was. -/
private theorem same (h : Represents S s roots now) {root : Nat} (hc : Changes S s s' roots root) (he : entries S s' root = entries S s root) :
    Represents S s' roots now where
  store := hc.store
  of r := by
    rw [h.of]
    split
    · next hm => by_cases e : r = root
                 · rw [e, he]
                 · rw [hc.others r hm e]
    · rfl
  places x hx := ⟨(h.places x hx).1, (h.places x hx).2.change (hc.stays _ (h.places x hx).1)⟩

omit [PageSize S] in
private theorem at_ (h : Represents S s roots now) {r : Range} {c : Cursor} {last : Option Bytes} (hr : r.root ∈ roots) (hc : r.CursorOk s last c) :
    Represents S s roots (now.at_ r c) where
  store := h.store
  of := h.of
  places x hx := by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hr, by rw [lastKey_eq hc]; exact hc⟩
    · exact h.places x hx

end Represents

namespace Represents

omit [PageSize S] in
/-- The memory may have another limit. -/
private theorem limited (h : Represents S s roots now) (limit : Nat) (limit_le : limit ≤ 2 ^ 32) : Represents S { s with limit, limit_le } roots now :=
  have ⟨store, same⟩ := h.store.of_same (s' := { s with limit, limit_le }) rfl rfl
  ⟨store, fun root => by rw [same]; exact h.of root, fun x hx =>
    ⟨(h.places x hx).1, (h.places x hx).2.change (Stays.of_pages (S := S) (s := s) (fun _ _ => rfl) rfl (Nat.le_refl _))⟩⟩

omit [PageSize S] in
/-- The trees do not depend on `moves`, which is for loops. -/
private theorem forgetful (h : Represents S s roots now) (moves : Nat → Nat) : Represents S { s with moves } roots { now with places := [] } :=
  have ⟨store, same⟩ := h.store.of_same (s' := { s with moves }) rfl rfl
  ⟨store, fun root => by rw [same]; exact h.of root, nofun⟩

end Represents

/-- Every operation has a result, its answer is right, and the store has the right trees afterwards. -/
theorem every_operation_is_right (op : Op α) (h : Represents S s roots now) (ha : op.IsAllowed now) :
    Post (op.run (m := Model S)) s fun answer s' => ∃ after roots', s'.limit = s.limit ∧ op.Meets S s s' now answer after ∧ Represents S s' roots' after := by
  cases op with
  | create =>
    refine (create_ok h.store).mono fun answer s' ⟨others, limit, result⟩ => ?_
    have places {roots' : List Nat} (hsub : ∀ r ∈ roots, r ∈ roots') : ∀ x ∈ now.places, x.1.root ∈ roots' ∧ x.1.CursorOk s' x.2.lastKey x.2 := fun x hx =>
      ⟨hsub _ (h.places x hx).1, (h.places x hx).2.change (others _ (h.places x hx).1).2⟩
    cases answer with
    | none =>
      refine ⟨now, roots, limit, ⟨result.2, rfl⟩, result.1, fun r => ?_, places fun _ => id⟩
      rw [h.of]
      split
      · next hm => rw [(others r hm).1]
      · rfl
    | some root =>
      have new := result.1.notMem
      refine ⟨now.set root [], root :: roots, limit, ⟨by rw [h.of, ite_eq_right new], rfl⟩, result.1, fun r => ?_, places fun _ => List.mem_cons_of_mem _⟩
      simp only [Maps.set, h.of, List.mem_cons]
      by_cases e : r = root
      · subst e; simp [result.2]
      · by_cases hm : r ∈ roots
        · simp [e, hm, (others r hm).1]
        · simp [e, hm]
  | drop root =>
    have ⟨hr, _⟩ := h.isThere ha
    have hp := List.perm_cons_erase hr
    have hs := h.store.perm hp
    have hmem {r : Nat} : r ∈ roots.erase root ↔ r ≠ root ∧ r ∈ roots := by
      rw [hp.mem_iff, List.mem_cons]
      exact ⟨fun hr => ⟨fun e => hs.notMem (e ▸ hr), .inr hr⟩, fun ⟨hne, hr⟩ => hr.resolve_left hne⟩
    refine (drop_ok hs).mono fun _ s' ⟨store, others, limit⟩ => ⟨now.drop root, roots.erase root, limit, rfl, store, fun r => ?_, fun x hx => ?_⟩
    · simp only [Maps.drop, h.of, hmem]
      by_cases e : r = root
      · simp [e]
      · by_cases hm : r ∈ roots
        · simp [e, hm, (others r (hmem.2 ⟨e, hm⟩)).1]
        · simp [e, hm]
    · have ⟨hx, hne⟩ := List.mem_filter.1 hx
      have hm := hmem.2 ⟨by simpa using hne, (h.places x hx).1⟩
      exact ⟨hm, (h.places x hx).2.change (others _ hm).2⟩
  | insert root key value =>
    have ⟨hr, he⟩ := h.isThere ha
    refine (insert_ok h.store hr).mono fun answer s' ⟨changes, result⟩ => ?_
    cases answer with
    | new => exact ⟨_, roots, changes.limit, ⟨_, he, result.1, rfl⟩, h.change hr changes result.2⟩
    | replaced => exact ⟨_, roots, changes.limit, ⟨_, he, result.1, rfl⟩, h.change hr changes result.2⟩
    | keyTooLarge => exact ⟨_, roots, changes.limit, ⟨_, he, result.1, rfl⟩, h.same changes (by rw [result.2])⟩
    | noMemory => exact ⟨_, roots, changes.limit, ⟨_, he, result.2, rfl⟩, h.same changes result.1⟩
  | erase root key =>
    have ⟨hr, he⟩ := h.isThere ha
    exact (erase_ok h.store hr).mono fun answer s' ⟨changes, _, result, after⟩ => ⟨_, roots, changes.limit, ⟨_, he, result, rfl⟩, h.change hr changes after⟩
  | clear root =>
    have ⟨hr, he⟩ := h.isThere ha
    exact (clear_ok h.store hr).mono fun answer s' ⟨changes, after⟩ => ⟨_, roots, changes.limit, rfl, h.change hr changes after⟩
  | get? root key =>
    have ⟨hr, he⟩ := h.isThere ha
    exact (get?_ok h.store hr).mono fun answer s' ⟨same, result⟩ => ⟨_, roots, same ▸ rfl, ⟨_, he, result, rfl⟩, same ▸ h⟩
  | contains root key =>
    have ⟨hr, he⟩ := h.isThere ha
    exact .of_eq (contains_ok h.store hr) ⟨_, roots, rfl, ⟨_, he, rfl, rfl⟩, h⟩
  | size root =>
    have ⟨hr, he⟩ := h.isThere ha
    exact .of_eq (size_ok h.store hr) ⟨_, roots, rfl, ⟨_, he, rfl, rfl⟩, h⟩
  | begin range =>
    have ⟨hr, he⟩ := h.isThere ha
    exact (begin_ok h.store hr).mono fun c s' ⟨same, hc⟩ => ⟨_, roots, same ▸ rfl, ⟨Represents.lastKey_eq hc, rfl⟩, same ▸ h.at_ hr hc⟩
  | next range cursor =>
    have ⟨hr, hc⟩ := h.places _ ha
    refine (next_ok h.store hr hc).mono fun c s' ⟨same, result⟩ => ?_
    subst same
    have he : now.of range.root = some (entries S s' range.root) := by rw [h.of, ite_eq_left hr]
    split at result
    · next e => exact ⟨_, roots, rfl, ⟨_, he, rfl, by simp only [e]; exact ⟨result.1, Represents.lastKey_eq result.2⟩⟩, h.at_ hr result.2⟩
    · next e =>
      have ⟨isEntry, key, value, hc⟩ := result
      exact ⟨_, roots, rfl, ⟨_, he, rfl, by simp only [e]; exact ⟨isEntry, key, value, Represents.lastKey_eq hc⟩⟩, h.at_ hr hc⟩

/-- The same for a program that finds a store with some trees. -/
theorem every_program_is_right_from (p : Program α) (h : Represents S s roots now) (ha : p.IsAllowed S now) : p.IsRight S s now := by
  induction p generalizing s now roots with
  | done a => trivial
  | ask op next ih =>
    have ⟨answer, s', e, after, roots', limit, right, h'⟩ := every_operation_is_right op h ha.1
    exact ⟨answer, s', after, e, limit, right, fun limit limit_le => ih answer (h'.limited limit limit_le) (ha.2 _ _ _ _ right)⟩
  | upgrade next ih => exact fun moves => ⟨openStore_again (h.forgetful moves).store, ih (h.forgetful moves) ha⟩

/-- **The trees are sorted maps.** Whatever a canister does with a new store, in all of its versions, all answers are those that sorted maps would give. The
memory has to have room for the first pages, and the program may only use trees that are there. -/
theorem every_program_is_right (p : Program α) (hs : s.size = 0) (hl : growth ≤ s.limit) (ha : p.IsAllowed S .new) :
    ∃ s', openStore (m := Model S) s = some (.ok (), s') ∧ p.IsRight S s' .new := by
  have ⟨answer, s', e, h⟩ := openStore_new (S := S) hs
  cases answer with
  | error message => exact absurd hl (Nat.not_le.2 h.2)
  | ok _ =>
    refine ⟨s', e, every_program_is_right_from (roots := [directory]) p ⟨h.1, fun root => ?_, nofun⟩ ha⟩
    simp only [Maps.new, List.mem_singleton]
    split
    · next e => rw [e, h.2]
    · rfl

/-- The size of a page in a canister. -/
instance : PageSize 65536 := ⟨by decide, by decide⟩

-- The proofs need no other axioms than these three, which are Lean's own.
/-- info: 'IC.StableTree.every_program_is_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms every_program_is_right

/-! ## Lists as maps -/

omit [PageSize S] in
/-- The entries of each tree are in the order of their keys, and no key comes twice. -/
theorem Represents.sorted (h : Represents S s roots now) {root : Nat} {es : List (Bytes × Bytes)} (he : now.of root = some es) : Sorted es := by
  have ⟨hr, e⟩ := h.isThere (root := root) (by rw [he]; rfl)
  cases he.symm.trans e
  exact h.store.sorted hr

end

/-- A key that is inserted has its new value then, and all others have the ones they had. -/
theorem look_put (k key value : Bytes) (es : List (Bytes × Bytes)) : look k (put key value es) = if k = key then some value else look k es := by
  have before : k < key → es.find? (fun a => decide (decide (a.1 < key) = true ∧ decide (a.1 = k) = true)) = es.find? fun e => decide (e.1 = k) := fun h =>
    congrArg (es.find? ·) (funext fun e => by by_cases he : e.1 = k <;> simp [he, h])
  have behind : key < k → es.find? (fun a => decide (decide (key < a.1) = true ∧ decide (a.1 = k) = true)) = es.find? fun e => decide (e.1 = k) := fun h =>
    congrArg (es.find? ·) (funext fun e => by by_cases he : e.1 = k <;> simp [he, h])
  have notBefore : ¬ k < key → es.find? (fun a => decide (decide (a.1 < key) = true ∧ decide (a.1 = k) = true)) = none := fun h =>
    List.find?_eq_none.2 fun e _ he => by simp only [decide_eq_true_eq] at he; exact h (he.2 ▸ he.1)
  have notBehind : ¬ key < k → es.find? (fun a => decide (decide (key < a.1) = true ∧ decide (a.1 = k) = true)) = none := fun h =>
    List.find?_eq_none.2 fun e _ he => by simp only [decide_eq_true_eq] at he; exact h (he.2 ▸ he.1)
  simp only [look, put, List.find?_append, List.find?_filter, List.find?_cons]
  by_cases h : k = key
  · subst h
    rw [notBefore (List.lt_irrefl _), Option.none_or]
    simp
  · have h' : ¬ key = k := fun e => h e.symm
    simp only [h, h', decide_false, ite_false]
    rcases Std.lt_trichotomy k key with hlt | he | hlt
    · rw [before hlt, notBehind (List.lt_asymm hlt), Option.or_none]
    · exact absurd he h
    · rw [behind hlt, notBefore (List.lt_asymm hlt), Option.none_or]

/-- A key that is erased has no value then, and all others have the ones they had. -/
theorem look_without (k key : Bytes) (es : List (Bytes × Bytes)) : look k (without key es) = if k = key then none else look k es := by
  simp only [look, without, List.find?_filter]
  split
  · next h =>
    have : es.find? (fun a => decide (decide (a.1 ≠ key) = true ∧ decide (a.1 = k) = true)) = none := List.find?_eq_none.2 fun e _ he => by
      simp only [decide_eq_true_eq] at he
      exact he.1 (he.2.trans h)
    rw [this]; rfl
  · next h =>
    have : (fun a : Bytes × Bytes => decide (decide (a.1 ≠ key) = true ∧ decide (a.1 = k) = true)) = fun e => decide (e.1 = k) := funext fun e => by
      by_cases he : e.1 = k
      · simp [he, h]
      · simp [he]
    rw [this]

private theorem look_cons (k : Bytes) (e : Bytes × Bytes) (es : List (Bytes × Bytes)) : look k (e :: es) = if e.1 = k then some e.2 else look k es := by
  simp only [look, List.find?_cons]
  by_cases h : e.1 = k <;> simp [h]

private theorem look_below {k : Bytes} {es : List (Bytes × Bytes)} (h : ∀ e ∈ es, k < e.1) : look k es = none := by
  have : es.find? (fun e => decide (e.1 = k)) = none := List.find?_eq_none.2 fun e he hk => List.lt_irrefl _ (of_decide_eq_true hk ▸ h e he)
  rw [look, this]; rfl

/-- The values of all keys say what the entries are. So no other list would be right. -/
theorem Sorted.ext {es es' : List (Bytes × Bytes)} (h : Sorted es) (h' : Sorted es') (he : ∀ k, look k es = look k es') : es = es' := by
  induction es generalizing es' with
  | nil =>
    cases es' with
    | nil => rfl
    | cons e es' => have := he e.1; simp [look] at this
  | cons e es ih =>
    cases es' with
    | nil => have := he e.1; simp [look] at this
    | cons e' es' =>
      have ⟨least, sorted⟩ := List.pairwise_cons.1 h
      have ⟨least', sorted'⟩ := List.pairwise_cons.1 h'
      have key : e.1 = e'.1 := by
        rcases Std.lt_trichotomy e.1 e'.1 with hlt | heq | hlt
        · have := he e.1
          rw [look_cons, ite_eq_left rfl, look_below (List.forall_mem_cons.2 ⟨hlt, fun x hx => List.lt_trans hlt (least' x hx)⟩)] at this
          exact nomatch this
        · exact heq
        · have := he e'.1
          rw [look_cons (e := e'), ite_eq_left rfl, look_below (List.forall_mem_cons.2 ⟨hlt, fun x hx => List.lt_trans hlt (least x hx)⟩)] at this
          exact nomatch this
      have value : e.2 = e'.2 := by have := he e.1; simpa [look_cons, key] using this
      rw [Prod.ext key value, ih sorted sorted' fun k => ?_]
      by_cases hk : e.1 = k
      · rw [look_below (hk ▸ least), look_below (hk ▸ key ▸ least')]
      · have := he k
        rwa [look_cons, look_cons, ite_eq_right hk, ite_eq_right (key ▸ hk)] at this

end IC.StableTree

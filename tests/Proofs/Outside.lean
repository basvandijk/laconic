/-
Values that are too large for a tree are in pages of their own (IC/StableTree/Store.lean), and entries are removed with them.
-/
import Proofs.Store
import Proofs.Heap

namespace IC.StableTree

variable {S : Nat} [PageSize S] {s : Mem} {used : List Nat}

private theorem pieceSize_model {S : Nat} : pieceSize (Model S) = S - 8 := rfl

omit [PageSize S] in
/-- A page in use gets another content. The accounts stay right, and the other pages stay as they are. -/
private theorem Accounts.changeOne {n : Nat} {v : View} (h : Accounts S s (n :: used)) :
    Accounts S (s.set n v) (n :: used) ∧ Keeps s (s.set n v) used ∧ freePages (s.set n v) = freePages s := by
  have hn := List.mem_cons_self (a := n) (l := used)
  have hne := (List.nodup_cons.1 h.nodup).1
  refine ⟨h.change (fun q hq => Mem.set_page_of_ne fun e => hq (e ▸ hn)) (Nat.le_refl _) h.size_le,
    ⟨fun q hq => Mem.set_page_of_ne fun e => hne (e ▸ hq), rfl, Nat.le_refl _, rfl⟩, ?_⟩
  simp only [freePages, Mem.set_page_of_ne (h.lt hn).1.symm, Mem.set_size]

/-- A chain stays the same as long as its pages do. -/
private theorem Keeps.chain_eq {s' : Mem} {rest : List Nat} (h : Keeps s s' rest) (n : Nat) {page : Nat} (hc : ∀ q ∈ chain s n page, q ∈ rest) :
    chain s' n page = chain s n page := by
  induction n generalizing page with
  | zero => rfl
  | succ n ih =>
    simp only [chain, List.mem_cons] at hc ⊢
    rw [h.page page (hc _ (.inl rfl)), ih fun q hq => hc q (.inr hq)]

/-! ## What a cell says of a value outside of the tree -/

/-- These bytes are what `writeOutside` answers: the first page, the last one, and the size. -/
private theorem words_of_answer {bs : Bytes} {first last size : Nat} (h : bs = wordBytes first ++ wordBytes last ++ wordBytes size)
    (hf : first < 2 ^ 64) (hl : last < 2 ^ 64) (hs : size < 2 ^ 64) :
    (View.of bs).word 0 = first ∧ (View.of bs).word 8 = last ∧ (View.of bs).word 16 = size := by
  have : View.of bs = View.patch (fun _ => 0) 0 bs := by funext i; simp [View.of, View.patch]
  rw [this, h]
  simp only [View.patch_append, List.length_append, length_wordBytes]
  refine ⟨?_, ?_, ?_⟩ <;> read_patches

/-- Where the code reads these numbers in a page. -/
private theorem words_of_cell {v : View} {o : Nat} (h : v.short (o + 2) = 65535) :
    v.word (o + 4 + v.short o) = (cellAt v o).child ∧ v.word (o + 4 + v.short o + 8) = (cellAt v o).last ∧
      v.word (o + 4 + v.short o + 16) = (cellAt v o).outsideSize := by
  simp only [cellAt, Cell.child, Cell.last, Cell.outsideSize, h, valueBytes, ite_true]
  rw [View.word_of_extract (by omega), View.word_of_extract (by omega), View.word_of_extract (by omega)]
  exact ⟨rfl, rfl, rfl⟩

/-! ## Values are written -/

/-- Since the memory was `s₀`, `pages` were taken. They are a chain from `first` on, in which these bytes are. -/
private structure Written (S : Nat) (s₀ s : Mem) (used : List Nat) (bs : Bytes) (first : Nat) (pages : List Nat) : Prop where
  keeps : Keeps s₀ s used
  size : s.size = s₀.size
  free : freePages s + pages.length = freePages s₀
  accounts : Accounts S s (pages ++ used)
  lt : first < 2 ^ 64
  links : chain s pages.length first = pages
  bytes : (pages.flatMap fun q => (s.page q).extract 8 (S - 8)).take bs.length = bs

/-- `k` bytes of a value go to a new page in front of a chain. They fill it, or the chain has no bytes yet. `f` is what the program does then. -/
private theorem writePiece_ok {α : Type} {f : Nat → Model S α} {Q : α → Mem → Prop} {s₀ : Mem} {value : ByteArray} {bs : Bytes} {pages : List Nat}
    {next start k : Nat} (h : Written S s₀ s used bs next pages) (hf : 1 ≤ freePages s) (hk : k ≤ S - 8) (hv : start + k ≤ value.size)
    (hb : k = S - 8 ∨ bs = [])
    (hQ : ∀ page s', Written S s₀ s' used ((value.list.drop start).take k ++ bs) page (page :: pages) → Post (f page) s' Q) :
    Post (do
      let page ← allocate
      let p ← Memory.locate page
      Memory.setWord p 0 next
      Memory.write p 8 value start k
      f page) s Q := by
  have hS := PageSize.ge (S := S)
  refine .seq (allocate_ok h.accounts hf) fun page s₁ ⟨ha, hs, hf₁, hs₁⟩ => ?_
  have hlt := (ha.lt (List.mem_cons_self ..)).2
  have hle := ha.size_le
  have ⟨p, e, hp, _⟩ := locate_ok (S := S) hlt hle
  refine .step e ?_
  refine .step (setWord_eq hp (by omega) h.lt) ?_
  refine .step (write_eq (hp.set ..) (by omega) hv) (hQ _ _ ?_)
  have hl : ((value.list.drop start).take k).length = k := by simp; omega
  simp only [Mem.set_set, Mem.set_page]
  generalize (value.list.drop start).take k = piece at *
  generalize hw : View.patch _ 8 _ = v
  have ⟨ha, hs', hf'⟩ := ha.changeOne (v := v)
  have hs := hs.trans hs'
  exact {
    keeps := h.keeps.trans (hs.mono fun q hq => List.mem_append_right _ hq)
    size := hs₁.trans h.size
    free := by have := h.free; rw [List.length_cons]; omega
    accounts := ha
    lt := by omega
    links := by
      have : v.word 0 = next := by subst hw; rw [View.word_patch_apart (.inl (by omega)), View.word_patch_wordBytes h.lt]
      rw [List.length_cons, chain, Mem.set_page, this, hs.chain_eq _ (by rw [h.links]; exact fun q hq => List.mem_append_left _ hq), h.links]
    bytes := by
      have hv : v.extract 8 (S - 8) = piece ++ v.extract (8 + k) (S - 8 - k) := by
        rw [show S - 8 = k + (S - 8 - k) by omega, View.extract_add, Nat.add_sub_cancel_left]; subst hw hl; rw [View.extract_patch]
      have : (pages.flatMap fun q => ((s₁.set page v).page q).extract 8 (S - 8)) = pages.flatMap fun q => (s.page q).extract 8 (S - 8) := by
        simp only [List.flatMap_def]; rw [List.map_congr_left fun q hq => by rw [hs.page q (List.mem_append_left _ hq)]]
      rw [List.flatMap_cons, Mem.set_page, hv, this, List.append_assoc, List.length_append, List.take_length_add_append]
      rcases hb with rfl | rfl
      · simpa [View.extract] using h.bytes
      · simp
  }

/-- The first `n` pieces of a value go to pages in front of a chain that has the rest of it. -/
private theorem writePieces_ok {s₀ : Mem} {value : ByteArray} {last : Nat} (n : Nat) {s : Mem} {next : Nat} {pages : List Nat}
    (h : Written S s₀ s used (value.list.drop (n * (S - 8))) next pages) (hl : pages.getLast? = some last) (hf : n ≤ freePages s)
    (hv : n * (S - 8) ≤ value.size) :
    Post (writePieces (m := Model S) value n next) s fun first s' =>
      ∃ pages', Written S s₀ s' used value.list first pages' ∧ pages'.getLast? = some last ∧ pages'.length = pages.length + n := by
  induction n generalizing s next pages with
  | zero => exact .pure ⟨pages, by simpa using h, hl, rfl⟩
  | succ n ih =>
    rw [Nat.succ_mul] at h hv
    have hk : min (S - 8) (value.size - n * (S - 8)) = S - 8 := by omega
    refine writePiece_ok h (by omega) (Nat.min_le_left ..) (by rw [pieceSize_model, hk]; exact hv) (.inl hk) fun page s' h' => ?_
    rw [pieceSize_model, hk, ← List.drop_drop, List.take_append_drop] at h'
    have := h.free; have := h'.free
    rw [List.length_cons] at this
    refine (ih h' (by simp [List.getLast?_cons, hl]) (by omega) (by omega)).mono fun first s'' ⟨pages', h, hl, hn⟩ => ⟨pages', h, hl, ?_⟩
    rw [hn, List.length_cons]; omega

/-- The value is written to pages of its own. A cell with what this answers has it. -/
theorem writeOutside_ok {value : ByteArray} (key : Bytes) (h : Accounts S s used) (hv : 0 < value.size) (hf : piecesOf (Model S) value.size ≤ freePages s) :
    Post (writeOutside (m := Model S) value) s fun outside s' => outside.size = 24 ∧ Keeps s s' used ∧ s'.size = s.size ∧
      freePages s' + piecesOf (Model S) value.size = freePages s ∧
      (⟨key, outside.list, true⟩ : Cell).outsideSize = value.size ∧ ((⟨key, outside.list, true⟩ : Cell).pages S s').length = piecesOf (Model S) value.size ∧
      (⟨key, outside.list, true⟩ : Cell).OutsideOk S s' ∧ (⟨key, outside.list, true⟩ : Cell).content S s' = value.list ∧
      Accounts S s' ((⟨key, outside.list, true⟩ : Cell).pages S s' ++ used) := by
  have hS := PageSize.ge (S := S); have hS' := PageSize.le (S := S)
  -- All pieces but the last one are full, and this one is not empty.
  obtain ⟨n, hn, hlt, hle⟩ : ∃ n, piecesOf (Model S) value.size = n + 1 ∧ n * (S - 8) < value.size ∧ value.size ≤ n * (S - 8) + (S - 8) := by
    refine ⟨(value.size - 1) / (S - 8), ?_, ?_, ?_⟩
    · rw [piecesOf, pieceSize_model, show value.size + (S - 8) - 1 = value.size - 1 + (S - 8) by omega, Nat.add_div_right _ (by omega)]
    · have := Nat.div_mul_le_self (value.size - 1) (S - 8); omega
    · have := Nat.lt_div_mul_add (a := value.size - 1) (b := S - 8) (by omega); omega
  rw [hn] at hf
  have hsize : value.size < 2 ^ 64 := by
    have := h.length_le; have := h.size_le
    have : n * (S - 8) ≤ 2 ^ 32 * 65536 := Nat.mul_le_mul (by omega) (by omega)
    omega
  unfold writeOutside
  simp only [hn, Nat.add_sub_cancel, pieceSize_model]
  have h₀ : Written S s s used [] 0 [] := ⟨.refl .., rfl, rfl, h, by omega, rfl, rfl⟩
  refine writePiece_ok h₀ (by omega) (by omega) (by omega) (.inr rfl) fun last s₁ h₁ => ?_
  rw [List.append_nil, List.take_of_length_le (by simp)] at h₁
  have hf₁ := h₁.free
  rw [List.length_singleton] at hf₁
  refine .seq (writePieces_ok (last := last) n h₁ rfl (by omega) (by omega)) fun first s' ⟨pages, h', hl, hlen⟩ => .pure ?_
  rw [List.length_singleton, Nat.add_comm] at hlen
  have := (h'.accounts.lt (List.mem_append_left _ (List.mem_of_getLast? hl))).2
  have := h'.accounts.size_le
  generalize ho : pushWord _ value.size = outside
  have ho : outside.list = wordBytes first ++ wordBytes last ++ wordBytes value.size := by simp [← ho]
  have ⟨e₁, e₂, e₃⟩ := words_of_answer ho h'.lt (by omega) hsize
  have hp : (⟨key, outside.list, true⟩ : Cell).pages S s' = pages := by
    simp only [Cell.pages, Cell.outsideSize, Cell.child, e₁, e₃, hn, ← hlen, h'.links, ite_true]
  have hc : (⟨key, outside.list, true⟩ : Cell).content S s' = value.list := by
    simp only [Cell.content, hp, Cell.outsideSize, e₃, ite_true]
    simpa using h'.bytes
  rw [hp, hc, ← hlen]
  refine ⟨by rw [← length_list, ho]; rfl, h'.keeps, h'.size, h'.free, e₃, rfl, fun _ => ⟨?_, ?_⟩, rfl, h'.accounts⟩
  · exact Nat.lt_of_lt_of_eq hv e₃.symm
  · rw [hp, hl]; exact congrArg some e₂.symm

/-! ## Values are read -/

/-- The rest of a value, which has `size` bytes, is read from the next `n` pages. -/
private theorem readPieces_ok (n : Nat) {page size : Nat} {value : ByteArray} (hs : s.size ≤ 2 ^ 32) (hq : ∀ q ∈ chain s n page, q < s.size) :
    Post (readPieces (m := Model S) n page size value) s fun value' s' =>
      s' = s ∧ value'.list = value.list ++ ((chain s n page).flatMap fun q => (s.page q).extract 8 (S - 8)).take size := by
  have hS := PageSize.ge (S := S)
  induction n generalizing page size value with
  | zero => exact .pure ⟨rfl, by simp [chain]⟩
  | succ n ih =>
    simp only [chain, List.mem_cons, forall_eq_or_imp] at hq
    have ⟨p, e, hp, _⟩ := locate_ok (S := S) hq.1 hs
    refine .step e ?_
    refine .step (read_eq hp (by rw [pieceSize_model]; omega)) ?_
    refine .step (word_eq hp (by omega)) ?_
    refine (ih hq.2).mono fun value' s' ⟨h, hv⟩ => ⟨h, ?_⟩
    have : ((s.page page).extract 8 (S - 8)).take size = (s.page page).extract 8 (min (S - 8) size) := by
      simp [View.extract, ← List.map_take, List.take_range, Nat.min_comm]
    rw [hv, chain, List.flatMap_cons, List.take_append, this, View.length_extract, list_append, list_array, List.append_assoc, pieceSize_model]

private theorem firstOf_eq (limit : Option Nat) (bs : Bytes) : firstOf limit bs = bs.take (atMost limit bs.length) := by
  cases limit <;> simp [firstOf, atMost, List.take_eq_take_iff]

private theorem atMost_le (limit : Option Nat) (n : Nat) : atMost limit n ≤ n := by
  cases limit <;> simp [atMost, Nat.min_le_right]

omit [PageSize S] in
/-- Fewer pages of a chain are its first ones. -/
private theorem chain_prefix {n m page : Nat} (h : n ≤ m) : chain s n page <+: chain s m page := by
  induction n generalizing m page with
  | zero => exact List.nil_prefix
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simpa [chain] using ih (by omega)

/-- The first bytes of a value are in the first pages of its chain. -/
private theorem firstOf_chain {size page : Nat} (limit : Option Nat) (f : Nat → Bytes) (hf : ∀ q, (f q).length = S - 8) :
    ((chain s (piecesOf (Model S) (atMost limit size)) page).flatMap f).take (atMost limit size) =
      firstOf limit (((chain s (piecesOf (Model S) size) page).flatMap f).take size) := by
  have hS := PageSize.ge (S := S)
  have enough (n : Nat) : n ≤ ((chain s (piecesOf (Model S) n) page).flatMap f).length := by
    have length (n page : Nat) : ((chain s n page).flatMap f).length = n * (S - 8) := by
      induction n generalizing page with
      | zero => simp [chain]
      | succ n ih => simp [chain, hf, ih, Nat.succ_mul, Nat.add_comm]
    rw [length, piecesOf, pieceSize_model]
    have := Nat.lt_div_mul_add (a := n + (S - 8) - 1) (b := S - 8) (by omega)
    omega
  have hle := atMost_le limit size
  rw [firstOf_eq, List.length_take, Nat.min_eq_left (enough size), List.take_take, Nat.min_eq_left hle]
  obtain ⟨rest, h⟩ := chain_prefix (s := s) (page := page) (n := piecesOf (Model S) (atMost limit size)) (m := piecesOf (Model S) size)
    (Nat.div_le_div_right (by omega))
  rw [← h, List.flatMap_append, List.take_append_of_le_length (enough _)]

/-- The value of an entry is read, wherever it is, or the first bytes of it. -/
theorem valueAt_ok {p : Page} {n i : Nat} (limit : Option Nat) (hp : At s p n) (hs : s.size ≤ 2 ^ 32) (hv : NodeOk S (s.page n))
    (hi : i < (cellsOf (s.page n)).length) (ho : (cellsOf (s.page n))[i].OutsideOk S s) (hq : ∀ q ∈ (cellsOf (s.page n))[i].pages S s, q < s.size) :
    Post (valueAt (m := Model S) p (slotOf (s.page n) i) limit) s fun value s' =>
      s' = s ∧ value.list = firstOf limit ((cellsOf (s.page n))[i].content S s) := by
  have _ := ho -- This is not needed: the last page only matters when the pages are given back.
  have hin := (hv.layout.inside i hi).2
  rw [← hv.layout.isAt i hi] at hq hin ⊢
  generalize slotOf (s.page n) i = o at *
  rw [size_cellAt] at hin
  unfold valueAt
  refine .step (short_eq hp (by omega)) ?_
  refine .step (short_eq hp (by omega)) ?_
  split
  · next h =>
    have ⟨e₁, _, e₃⟩ := words_of_cell h
    have ho : (cellAt (s.page n) o).isOutside = true := by simp [cellAt, h]
    simp only [h, valueBytes, ite_true] at hin
    simp only [Cell.content, Cell.pages, ho, ite_true] at hq ⊢
    unfold readOutside
    refine .step (word_eq hp (by omega)) ?_
    refine .step (word_eq hp (by omega)) ?_
    rw [e₁, e₃]
    have first := chain_prefix (s := s) (page := (cellAt (s.page n) o).child) (n := piecesOf (Model S) (atMost limit (cellAt (s.page n) o).outsideSize))
      (m := piecesOf (Model S) (cellAt (s.page n) o).outsideSize) (Nat.div_le_div_right (by have := atMost_le limit (cellAt (s.page n) o).outsideSize; omega))
    refine (readPieces_ok _ hs fun q h => hq q (first.subset h)).mono fun value s' ⟨h, hv⟩ => ⟨h, ?_⟩
    rw [hv, list_emptyWithCapacity, List.nil_append, firstOf_chain limit _ fun _ => View.length_extract ..]
  · next h =>
    simp only [h, valueBytes, ite_false] at hin
    have := atMost_le limit ((s.page n).short (o + 2))
    refine .of_eq (read_eq hp (by omega)) ⟨rfl, ?_⟩
    have : ((cellAt (s.page n) o).content S s) = (s.page n).extract (o + 4 + (s.page n).short o) ((s.page n).short (o + 2)) := by
      simp [Cell.content, cellAt, h, valueBytes]
    rw [this, firstOf_eq, View.length_extract, list_array]
    simp [View.extract, ← List.map_take, List.take_range, Nat.min_eq_left (atMost_le ..)]

/-! ## Entries are removed -/

/-- An entry is removed from a leaf, and the pages of its value are given back. -/
theorem removeEntry_ok {p : Page} {n : Nat} {as bs : List Cell} {c : Cell} (hp : At s p n) (hv : NodeOk S (s.page n)) (hcs : cellsOf (s.page n) = as ++ c :: bs)
    (ho : c.OutsideOk S s) (h : Accounts S s (c.pages S s ++ n :: used)) :
    Post (removeEntry (m := Model S) p as.length) s fun _ s' => Accounts S s' (n :: used) ∧ Keeps s s' used ∧ s'.size = s.size ∧ freePages s ≤ freePages s' ∧
      NodeOk S (s'.page n) ∧ cellsOf (s'.page n) = as ++ bs ∧ levelOf (s'.page n) = levelOf (s.page n) ∧ (s'.page n).word 8 = (s.page n).word 8 := by
  have hle := PageSize.le (S := S)
  have hi : as.length < (cellsOf (s.page n)).length := by simp [hcs]
  have hc : cellAt (s.page n) (slotOf (s.page n) as.length) = c := by rw [hv.layout.isAt _ hi]; simp [hcs]
  have hin := (hv.layout.inside _ hi).2
  rw [← hv.layout.isAt _ hi, size_cellAt] at hin
  -- The second half: the pages of the value have been given back, if it had any.
  have remove (s₁ : Mem) (h : Accounts S s₁ (n :: used)) (hk : Keeps s s₁ (n :: used)) (hs : s₁.size = s.size) (hf : freePages s ≤ freePages s₁) :
      Post (removeCell (m := Model S) p as.length) s₁ fun _ s' => Accounts S s' (n :: used) ∧ Keeps s s' used ∧ s'.size = s.size ∧ freePages s ≤ freePages s' ∧
        NodeOk S (s'.page n) ∧ cellsOf (s'.page n) = as ++ bs ∧ levelOf (s'.page n) = levelOf (s.page n) ∧ (s'.page n).word 8 = (s.page n).word 8 := by
    have e := hk.page n (List.mem_cons_self ..)
    refine (removeCell_ok ⟨hp.toNat, hs ▸ hp.lt⟩ hle (e ▸ hv) (e ▸ hcs)).mono fun _ s' ⟨v, hs', hv', hcs', hl, hw⟩ => ?_
    subst hs'
    have ⟨h', hk', hf'⟩ := h.changeOne (v := v)
    rw [Mem.set_page, hf', ← e]
    exact ⟨h', (hk.mono fun q hq => List.mem_cons_of_mem _ hq).trans hk', hs, hf, hv', hcs', hl, hw⟩
  unfold removeEntry
  refine .step (slot_eq hp hv hi) ?_
  generalize slotOf (s.page n) as.length = o at *
  refine .step (short_eq hp (by omega)) ?_
  refine .step (short_eq hp (by omega)) ?_
  dsimp only
  split
  · next h' =>
    have ⟨e₁, e₂, e₃⟩ := words_of_cell h'
    have ho' : c.isOutside = true := by simp [← hc, cellAt, h']
    simp only [h', valueBytes, ite_true] at hin
    have hl := (ho ho').2
    simp only [Cell.pages, ho', ite_true] at h hl
    have released : Post (releaseOutside (m := Model S) p (o + 4 + (s.page n).short o)) s fun _ s₁ =>
        Accounts S s₁ (n :: used) ∧ Keeps s s₁ (n :: used) ∧ freePages s₁ = freePages s + piecesOf (Model S) c.outsideSize ∧ s₁.size = s.size := by
      unfold releaseOutside
      refine .step (word_eq hp (by omega)) ?_
      refine .step (word_eq hp (by omega)) ?_
      refine .step (word_eq hp (by omega)) ?_
      rw [e₁, e₂, e₃, hc]
      exact release_ok h hl
    exact released.seq fun _ s₁ ⟨h, hk, hf, hs⟩ => remove s₁ h hk hs (by omega)
  · next h' =>
    have ho' : c.isOutside = false := by simp [← hc, cellAt, h']
    simp only [Cell.pages, ho'] at h
    exact remove s (by simpa using h) (.refl ..) rfl (Nat.le_refl _)

end IC.StableTree

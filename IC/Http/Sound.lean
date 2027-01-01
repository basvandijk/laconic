import IC.Http.Tree.Laws
import IC.CertifiedMap.Sound

/-!
What gateways accept.

Three theorems say that the hash tree of web pages is right. Gateways accept each proof that the library makes (`Site.accepted`). They accept nothing else:
who shows them a page has the one that the canister has put there for this path and request (`Site.accepted_only`). And nobody can pass off a proof that
covers less than the library's (`Site.expression_only`).
-/

namespace IC.Http.Internal

open HashTree (Prunes)

private abbrev bytes (labels : List String) : List ByteArray := labels.map (·.toUTF8)

/-! ## The check of gateways -/

/-- Whether what is at `labels` answers a request, if there is something. `places` are those where a gateway looks, the nearest first. In all that
come before, there may be nothing, and the tree has to show that. -/
def nearest (tree : HashTree) (labels : List String) : List (List String) → Bool
  | [] => false
  | place :: rest => place = labels || tree.lookup (bytes place) = .absent && nearest tree labels rest

/-- The check that a gateway makes with a tree whose root hash is certified, before it hands on a response: is this the response for a request with
this path? `labels` stands in the header, and `expression`, `request` and `response` are the hashes of what the gateway has. -/
def accepts (tree : HashTree) (path : Path) (labels : List String) (expression request response : Digest) : Bool :=
  nearest tree labels (places path) && tree.lookup (bytes labels ++ [expression.bytes, request.bytes, response.bytes]) = .found .empty

/-! ## What a witness shows -/

namespace Folder
variable {reveal : Entry → HashTree}

theorem lookup_witness_entry : {n : Nat} → (t : Folder n) → {labels : List String} → {e : Entry} → t.look labels = .entry e → (rest : List ByteArray) →
    (t.witness reveal labels).lookup (bytes labels ++ rest) = (reveal e).lookup rest
  | 0, _, labels, _, h, _ => by cases labels <;> cases h
  | n + 1, (t : Map n), [], _, h, _ => by cases h
  | n + 1, (t : Map n), label :: labels, e, h, rest => by
    show (CertifiedMap.witness t label _).lookup (toLabel label :: (bytes labels ++ rest)) = _
    rw [CertifiedMap.lookup_witness]
    simp only [look] at h
    generalize t[label]? = at? at h ⊢
    match at?, labels, h with
    | some (.entry e'), [], h => cases h; rfl
    | some (.folder below), label' :: labels, h => exact lookup_witness_entry below h rest

theorem lookup_witness_nothing : {n : Nat} → (t : Folder n) → {labels : List String} → t.look labels = .nothing →
    (t.witness reveal labels).lookup (bytes labels) = .absent
  | 0, _, labels, h => by cases labels <;> cases h
  | n + 1, (t : Map n), [], h => by cases h
  | n + 1, (t : Map n), label :: labels, h => by
    show (CertifiedMap.witness t label _).lookup (toLabel label :: bytes labels) = _
    rw [CertifiedMap.lookup_witness]
    simp only [look] at h
    generalize t[label]? = at? at h ⊢
    match at?, labels, h with
    | none, _, _ => rfl
    | some (.folder below), label' :: labels, h => exact lookup_witness_nothing below h
    | some (.folder _), [], h => cases h
    | some (.entry _), [], h => cases h
    | some (.entry _), _ :: _, h => cases h

theorem prunes_witness (hr : ∀ e, Prunes (reveal e) (toHashTree e)) : {n : Nat} → (t : Folder n) → (labels : List String) →
    Prunes (t.witness reveal labels) (toHashTree t)
  | 0, _, _ => .refl _
  | n + 1, (t : Map n), [] => by
    show Prunes (.pruned (CertifiedMap.digest t)) (CertifiedMap.toHashTree t)
    rw [← CertifiedMap.digest_toHashTree]
    exact .pruned _
  | n + 1, (t : Map n), label :: labels => by
    refine CertifiedMap.prunes_witnessRange t label label fun x => ?_
    cases x with
    | entry e => exact hr e
    | folder below => exact prunes_witness hr below labels

theorem ordered : {n : Nat} → (t : Folder n) → (toHashTree t).Ordered
  | 0, _ => trivial
  | _ + 1, (t : Map _) => CertifiedMap.ordered_toHashTree (m := t) fun (_, x) _ => match x with
    | .folder below => ordered below
    | .entry .byUpdate => trivial
    | .entry (.page _ answers) => CertifiedMap.ordered_toHashTree (m := answers) fun _ _ => trivial

theorem complete : {n : Nat} → (t : Folder n) → (toHashTree t).Complete
  | 0, _ => trivial
  | _ + 1, (t : Map _) => CertifiedMap.complete_toHashTree (m := t) fun (_, x) _ => match x with
    | .folder below => complete below
    | .entry .byUpdate => trivial
    | .entry (.page _ answers) => CertifiedMap.complete_toHashTree (m := answers) fun _ _ => trivial

end Folder

/-! ## Every proof is accepted -/

/-- What a smaller part of a tree shows, a larger part shows as well. -/
theorem nearest_mono {w w' : HashTree} (p : Prunes w w') (ordered : w'.Ordered) {labels : List String} :
    {places : List (List String)} → nearest w labels places = true → nearest w' labels places = true
  | place :: rest, h => by
    have known := p.lookup ordered (bytes place)
    simp only [nearest, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    refine h.imp_right fun h => ⟨?_, nearest_mono p ordered h.2⟩
    rcases known with known | known <;> simp_all

namespace Site
variable {reveal : Entry → HashTree} {n : Nat} {t : Folder n}

theorem prunes_witnessAt (hr : ∀ e, Prunes (reveal e) (toHashTree e)) : (places : List (List String)) → Prunes (witnessAt reveal t places) (toHashTree t)
  | [] => by unfold witnessAt; rw [(ToHashTree.digest t).2]; exact .pruned _
  | labels :: rest => by
    unfold witnessAt
    split
    · exact (Folder.prunes_witness hr t labels).merge (prunes_witnessAt hr rest)
    · exact Folder.prunes_witness hr t labels

theorem look_of_findAt {labels : List String} {e : Entry} : {places : List (List String)} → findAt t places = some (labels, e) → t.look labels = .entry e
  | place :: rest, h => by
    unfold findAt at h
    split at h
    · exact look_of_findAt h
    · next eq => cases h; exact eq
    · cases h

/-- The witness shows that there is nothing nearer, -/
theorem nearest_witnessAt (hr : ∀ e, Prunes (reveal e) (toHashTree e)) {labels : List String} {e : Entry} : {places : List (List String)} →
    findAt t places = some (labels, e) → nearest (witnessAt reveal t places) labels places = true
  | place :: rest, h => by
    have look := look_of_findAt h
    unfold findAt at h
    unfold nearest witnessAt
    split at h
    · next nothing =>
      have p := Folder.prunes_witness hr t place
      have p' := prunes_witnessAt (t := t) hr rest
      have ne : place ≠ labels := fun eq => by rw [eq, look] at nothing; cases nothing
      have absent := Folder.lookup_witness_nothing (reveal := reveal) t nothing
      simp only [nothing]
      rw [p.lookup_merge p' t.ordered (by simp [absent]), absent]
      simp only [ne, decide_false, decide_true, Bool.false_or, Bool.true_and]
      exact nearest_mono (p.right_merge p') ((p.merge p').ordered t.ordered) (nearest_witnessAt hr h)
    · cases h; simp
    · cases h

/-- and it shows what the entry has. -/
theorem lookup_witnessAt (hr : ∀ e, Prunes (reveal e) (toHashTree e)) {labels : List String} {e : Entry} {path : List ByteArray}
    (known : (reveal e).lookup path ≠ .unknown) : {places : List (List String)} → findAt t places = some (labels, e) →
    (witnessAt reveal t places).lookup (bytes labels ++ path) = (reveal e).lookup path
  | place :: rest, h => by
    unfold findAt at h
    unfold witnessAt
    split at h
    · next nothing =>
      have ih := lookup_witnessAt hr known h
      simp only [nothing]
      rw [(Folder.prunes_witness hr t place).lookup_merge' (prunes_witnessAt hr rest) t.ordered (by rwa [ih]), ih]
    · next entry => cases h; simp only [entry]; exact Folder.lookup_witness_entry t entry path
    · cases h

end Site

/-! ## The theorems -/

theorem Entry.prunes_witness (e : Entry) (request : Digest) : Prunes (e.witness request) (toHashTree e) := match e with
  | .page _ answers => .labeled _ (CertifiedMap.prunes_witnessRange answers request request fun _ => .refl _)
  | .byUpdate => .leaf _

theorem Entry.lookup_witness {expression request : Digest} {answers : CertifiedMap Digest Answer} {a : Answer} (h : answers[request]? = some a) :
    (Entry.witness (.page expression answers) request).lookup [expression.bytes, request.bytes, a.response.bytes] = .found .empty := by
  have : (HashTree.labeled expression.bytes (answers.witness request)).lookup (expression.bytes :: [toLabel request, a.response.bytes]) =
      (answers.witness request).lookup [toLabel request, a.response.bytes] := by
    simp [HashTree.lookup, HashTree.parts, HashTree.find, HashTree.find.go, Std.ReflOrd.compare_self]
  show (HashTree.labeled expression.bytes (answers.witness request)).lookup [expression.bytes, toLabel request, a.response.bytes] = _
  rw [this, CertifiedMap.lookup_witness, h]
  show (HashTree.labeled a.response.bytes (.leaf .empty)).lookup [a.response.bytes] = _
  simp [HashTree.lookup, HashTree.parts, HashTree.find, HashTree.find.go, Std.ReflOrd.compare_self]

/-- **Every proof is accepted.** If a site has an answer for a path and a request, the witness has the root hash of the site, and passes the check. -/
theorem Site.accepted (site : Site) {path : Path} {labels : List String} {expression request : Digest} {answers : CertifiedMap Digest Answer} {a : Answer}
    (found : site.find path = some (labels, .page expression answers)) (answer : answers[request]? = some a) :
    (site.witness path request).digest = (toHashTree site).digest ∧ accepts (site.witness path request) path labels expression request a.response := by
  have prunes (e : Entry) := e.prunes_witness request
  have shows := Entry.lookup_witness (expression := expression) answer
  refine ⟨(prunes_witnessAt prunes _).digest_eq, ?_⟩
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨nearest_witnessAt prunes found, ?_⟩
  rw [← shows]
  exact lookup_witnessAt (reveal := (·.witness request)) prunes (by simp [shows]) found

/-! ## Nothing else is accepted -/

namespace Folder

/-- What the whole tree has at a place. -/
theorem lookup_place : {n : Nat} → (t : Folder n) → t.Sane → {labels : List String} → IsPlace labels → (rest : List ByteArray) →
    (t.look labels = .nothing ∧ (toHashTree t).lookup (bytes labels ++ rest) = .absent) ∨
      ∃ e, t.look labels = .entry e ∧ (toHashTree t).lookup (bytes labels ++ rest) = (toHashTree e).lookup rest
  | _ + 1, _, _, [], place, _ => absurd rfl place.ne_nil
  | n + 1, (t : Map n), sane, label :: labels, place, rest => by
    have here := sane label
    show (_ ∧ (CertifiedMap.toHashTree t).lookup (toLabel label :: (bytes labels ++ rest)) = _) ∨
      ∃ e, _ ∧ (CertifiedMap.toHashTree t).lookup (toLabel label :: (bytes labels ++ rest)) = _
    rw [CertifiedMap.lookup_toHashTree]
    simp only [look]
    generalize t[label]? = at? at here ⊢
    match at?, labels, here with
    | none, _, _ => exact .inl ⟨rfl, rfl⟩
    | some (.entry e), [], _ => exact .inr ⟨e, rfl, rfl⟩
    | some (.entry e), _ :: _, h => obtain ⟨⟨h₁, h₂⟩, _⟩ := place.tail; rcases h with h | h <;> contradiction
    | some (.folder below), [], h => exact (place.single.elim h.1 h.2.1).elim
    | some (.folder below), label' :: labels, h => exact lookup_place below h.2.2 place.tail.2 rest

end Folder

theorem places_are (path : Path) (plain : path.Plain) : ∀ p ∈ places path, Folder.IsPlace p := by
  have one {last : String} (h : last = "<$>" ∨ last = "<*>") : Folder.IsPlace [last] := ⟨[], last, rfl, by simp, h⟩
  induction path with
  | nil => intro p hp; simp only [places, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> exact one (by simp)
  | cons s path ih =>
    intro p hp
    simp only [places, List.mem_append, List.mem_map, List.mem_singleton] at hp
    rcases hp with (⟨q, hq, rfl⟩ | hp) | rfl
    · have ⟨start, last, eq, inner, hlast⟩ := ih (fun s hs => plain s (by simp [hs])) q hq
      refine ⟨s :: start, last, by simp [eq], fun x hx => ?_, hlast⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact plain x (by simp)
      · exact inner x hx
    · split at hp
      · simp at hp
      · simp only [List.mem_singleton] at hp
        subst hp
        exact ⟨[""], "<*>", rfl, by simp, .inr rfl⟩
    · exact one (by simp)

/-- If the whole tree of a site shows that `labels` answers a request, and something is there, then the site finds it. -/
theorem Site.findAt_of_nearest {n : Nat} {t : Folder n} (sane : t.Sane) {labels : List String} {e : Entry} (entry : t.look labels = .entry e) :
    {places : List (List String)} → (∀ p ∈ places, Folder.IsPlace p) → nearest (toHashTree t) labels places = true →
    findAt t places = some (labels, e)
  | place :: rest, are, h => by
    have here := t.lookup_place sane (are place (by simp)) []
    rw [List.append_nil] at here
    unfold findAt
    simp only [nearest, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with eq | h
    · subst eq; simp [entry]
    · rcases here with ⟨nothing, _⟩ | ⟨e', _, lookup⟩
      · simp only [nothing]
        exact findAt_of_nearest sane entry (fun p hp => are p (by simp [hp])) h.2
      · have := lookup.symm.trans h.1
        cases e' <;> cases this

theorem mem_of_nearest {tree : HashTree} {labels : List String} : {places : List (List String)} → nearest tree labels places = true → labels ∈ places
  | place :: rest, h => by
    simp only [nearest, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.elim (fun eq => by simp [eq]) fun h => List.mem_cons_of_mem _ (mem_of_nearest h.2)

private theorem lookup_labeled {l x : ByteArray} {t : HashTree} {rest : List ByteArray} {v : ByteArray} (h : (HashTree.labeled l t).lookup (x :: rest) = .found v) :
    l = x ∧ t.lookup rest = .found v := by
  simp only [HashTree.lookup, HashTree.parts, HashTree.find, HashTree.find.go] at h
  cases c : compare l x <;> simp [c] at h
  exact ⟨Std.LawfulEqOrd.eq_of_compare c, h⟩

theorem Entry.answer_of_lookup {e : Entry} {expression request response : Digest} {v : ByteArray}
    (h : (toHashTree e).lookup [expression.bytes, request.bytes, response.bytes] = .found v) :
    ∃ answers, e = .page expression answers ∧ answers[request]? = some ⟨response⟩ := by
  cases e with
  | byUpdate => cases h
  | page x answers =>
    have ⟨h₁, h₂⟩ := lookup_labeled (h : (HashTree.labeled x.bytes answers.toHashTree).lookup _ = _)
    obtain rfl := Digest.bytes_inj.1 h₁
    have h₃ : answers.toHashTree.lookup (toLabel request :: [response.bytes]) = .found v := h₂
    rw [CertifiedMap.lookup_toHashTree] at h₃
    refine ⟨answers, rfl, ?_⟩
    cases at' : answers[request]? with
    | none => simp [at'] at h₃
    | some a =>
      simp only [at'] at h₃
      have ⟨h₄, _⟩ := lookup_labeled (h₃ : (HashTree.labeled a.response.bytes (.leaf .empty)).lookup _ = _)
      rw [← Digest.bytes_inj.1 h₄]

/-- **Nothing else is accepted.** Whoever has a tree with the root hash of a site, and a response that passes the check with it, has the response
that the site itself has for this path and request. The only way out is a collision of SHA-256. -/
theorem Site.accepted_only {site : Site} (made : site.Made) {path : Path} (plain : path.Plain)
    {tree : HashTree} (root : tree.digest = (toHashTree site).digest) {labels : List String} {expression request response : Digest}
    (accepted : accepts tree path labels expression request response) :
    (∃ answers, site.find path = some (labels, .page expression answers) ∧ answers[request]? = some ⟨response⟩) ∨ HashTree.Collision tree (toHashTree site) := by
  have sane := made.sane
  have are := places_are path plain
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at accepted
  obtain ⟨near, found⟩ := accepted
  rcases HashTree.prunes_or_collision (Folder.complete site) root with prunes | c
  · have ordered := Folder.ordered site
    have all := (prunes.lookup ordered (bytes labels ++ [expression.bytes, request.bytes, response.bytes])).resolve_left (by rw [found]; simp)
    rw [found] at all
    have mem := mem_of_nearest near
    rcases Folder.lookup_place site sane (are _ mem) [expression.bytes, request.bytes, response.bytes] with ⟨_, absent⟩ | ⟨e, entry, lookup⟩
    · rw [absent] at all; cases all
    · have ⟨answers, eq, h⟩ := Entry.answer_of_lookup (all.trans lookup).symm
      exact .inl ⟨answers, by rw [← eq]; exact findAt_of_nearest sane entry are (nearest_mono prunes ordered near), h⟩
  · exact .inr c

/-! ## Nor proofs of another kind

Gateways know two weaker kinds of proofs: one covers the response and not the request, and one covers nothing at all. Each kind has an expression of
its own, and counts only if the tree has the hash of that expression. -/

/-- Whether a tree has something under a path of labels, even if it does not show what. -/
def has : List ByteArray → HashTree → Bool
  | [], _ => true
  | l :: ls, t => match HashTree.find l t.parts with
    | some (some t) => has ls t
    | _ => false

theorem has_of_prunes {w t : HashTree} (p : Prunes w t) (ordered : t.Ordered) {path : List ByteArray} (h : has path w) : has path t := by
  induction path generalizing w t with
  | nil => rfl
  | cons l path ih =>
    have agrees := HashTree.find_agrees (x := l) p ordered
    rw [has] at h ⊢
    generalize HashTree.find l w.parts = a, HashTree.find l t.parts = b at agrees h
    cases agrees with
    | unknown | absent => cases h
    | found p ordered => exact ih p ordered h

private theorem has_toHashTree [ToLabel κ] [ToHashTree α] (m : CertifiedMap κ α) (k : κ) (path : List ByteArray) :
    has (toLabel k :: path) m.toHashTree = match m[k]? with
      | some x => has path (toHashTree x)
      | none => false := by
  have found (x : α) := CertifiedMap.getElem?_eq_some (m := m) (k := k) (a := x)
  have none_iff := CertifiedMap.getElem?_eq_none (m := m) (k := k)
  generalize m[k]? = value at found none_iff ⊢
  obtain ⟨_ | t, d, n, h⟩ := m
  · obtain rfl : value = none := none_iff.2 (by simp [CertifiedMap.toList])
    rfl
  · rw [CertifiedMap.toList_some] at found none_iff
    have ⟨h₁, h₂⟩ := h.1.find_between (x := toLabel k) (shown := fun _ => true) (reveal := toHashTree) (lo := none) (hi := none) (by simp) (by simp)
    rw [t.between_none] at h₁ h₂
    show has (_ :: _) t.toHashTree = _
    rw [has]
    cases value with
    | some x => obtain ⟨k', he, eq⟩ := (found x).1 rfl; rw [h₁ _ he eq]; rfl
    | none => rw [h₂ (none_iff.1 rfl)]

/-- What the whole tree has at a place, it has from an entry. -/
theorem Folder.has_place : {n : Nat} → (t : Folder n) → t.Sane → {labels : List String} → IsPlace labels → {rest : List ByteArray} →
    has (bytes labels ++ rest) (toHashTree t) → ∃ e, t.look labels = .entry e ∧ has rest (toHashTree e)
  | _ + 1, _, _, [], place, _, _ => absurd rfl place.ne_nil
  | n + 1, (t : Map n), sane, label :: labels, place, rest, h => by
    have here := sane label
    have h : has (toLabel label :: (bytes labels ++ rest)) (CertifiedMap.toHashTree t) := h
    rw [has_toHashTree] at h
    simp only [look]
    generalize t[label]? = at? at here h ⊢
    match at?, labels, here, h with
    | some (.entry e), [], _, h => exact ⟨e, rfl, h⟩
    | some (.entry e), _ :: _, here, _ => obtain ⟨⟨h₁, h₂⟩, _⟩ := place.tail; rcases here with here | here <;> contradiction
    | some (.folder below), [], here, _ => exact (place.single.elim here.1 here.2.1).elim
    | some (.folder below), label' :: labels, here, h => exact has_place below here.2.2 place.tail.2 h

/-- **Nor proofs of another kind.** Whoever has a tree with the root hash of a site, and shows the hash of an expression where a gateway takes an answer
for this path, shows the expression of the site's own page. So a proof that covers less would need another text with the same hash. -/
theorem Site.expression_only {site : Site} (made : site.Made) {path : Path} (plain : path.Plain)
    {tree : HashTree} (root : tree.digest = (toHashTree site).digest) {labels : List String} {expression : Digest}
    (near : nearest tree labels (places path)) (shown : has (bytes labels ++ [expression.bytes]) tree) :
    (∃ answers, site.find path = some (labels, .page expression answers)) ∨ HashTree.Collision tree (toHashTree site) := by
  have sane := made.sane
  have are := places_are path plain
  rcases HashTree.prunes_or_collision (Folder.complete site) root with prunes | c
  · have ordered := Folder.ordered site
    have mem := mem_of_nearest near
    have ⟨e, entry, h⟩ := Folder.has_place site sane (are _ mem) (has_of_prunes prunes ordered shown)
    have found := findAt_of_nearest sane entry are (nearest_mono prunes ordered near)
    cases e with
    | byUpdate => cases h
    | page x answers =>
      have h : has [expression.bytes] (.labeled x.bytes answers.toHashTree) := h
      simp only [has, HashTree.parts, HashTree.find, HashTree.find.go] at h
      cases c : compare x.bytes expression.bytes <;> simp [c] at h
      obtain rfl := Digest.bytes_inj.1 (Std.LawfulEqOrd.eq_of_compare c)
      exact .inl ⟨answers, found⟩
  · exact .inr c

end IC.Http.Internal

import IC.Http.Pages

/-!
Where gateways take a page.

One entry of the tree can be the page of many addresses, such as all below `/docs`, or all with something behind the `?` that the page has no parameter for.
This proves that a gateway never takes it where another function answers, or the same one with other arguments.
-/

namespace IC.Http.Internal

namespace Route

/-- A path that fits begins with the text at the start of the pattern. -/
theorem start_go {path : Path} : {pieces : List Piece} → {args : List (String × String)} → fits.go pieces path = some args → start.go pieces <+: path
  | [], _, _ => List.nil_prefix
  | .rest :: _, _, _ => List.nil_prefix
  | .parameter _ :: _, _, _ => List.nil_prefix
  | .text s :: pieces, args, h => by
    cases path with
    | nil => simp [fits.go] at h
    | cons s' path =>
      simp only [fits.go] at h
      split at h
      · next eq =>
        simp only [beq_iff_eq] at eq
        subst eq
        exact List.cons_prefix_cons.2 ⟨rfl, start_go h⟩
      · cases h

theorem start_prefix {r : Route} {path : Path} {args : List (String × String)} (h : r.fits path = some args) : r.start <+: path := start_go h

/-- A pattern without parameters is for one path. -/
theorem isOne_go {path : Path} : {pieces : List Piece} → {args : List (String × String)} → pieces.all (· matches .text _) = true →
    fits.go pieces path = some args → path = start.go pieces
  | [], _, _, h => by cases path <;> simp [fits.go, start.go] at h ⊢
  | .rest :: _, _, one, _ => by simp at one
  | .parameter _ :: _, _, one, _ => by simp at one
  | .text s :: pieces, args, one, h => by
    cases path with
    | nil => simp [fits.go] at h
    | cons s' path =>
      simp only [fits.go] at h
      split at h
      · next eq =>
        simp only [beq_iff_eq] at eq
        subst eq
        simp only [List.all_cons, Bool.and_eq_true] at one
        rw [start.go, ← isOne_go one.2 h]
      · cases h

/-- What answers a path, answers some path that begins as this one does. -/
theorem reaches_go {path : Path} : {pieces : List Piece} → {start : Path} → {args : List (String × String)} → fits.go pieces path = some args → start <+: path →
    reaches.go pieces start = true
  | _, [], _, _, _ => by simp [reaches.go]
  | [], s :: start, _, h, before => by
    cases path with
    | nil => simp at before
    | cons => simp [fits.go] at h
  | .rest :: _, _ :: _, _, _, _ => by simp [reaches.go]
  | .text s :: pieces, s' :: start, args, h, before => by
    cases path with
    | nil => simp at before
    | cons s'' path =>
      have ⟨eq, more⟩ := List.cons_prefix_cons.1 before
      subst eq
      simp only [fits.go] at h
      split at h
      · next eq => simp only [reaches.go, eq, reaches_go h more, Bool.and_self]
      · cases h
  | .parameter name :: pieces, s' :: start, args, h, before => by
    cases path with
    | nil => simp at before
    | cons s'' path =>
      have ⟨eq, more⟩ := List.cons_prefix_cons.1 before
      subst eq
      simp only [fits.go] at h
      split at h
      · cases h
      · next filled =>
        cases rest : fits.go pieces path with
        | none => simp [rest] at h
        | some => rw [reaches.go, reaches_go rest more, Bool.and_true]; simpa using filled

/-- A pattern that ends with `*` fits all paths that begin like one that it fits, and with the same arguments. -/
theorem fits_go_below {path : Path} : {pieces : List Piece} → {other : Path} → {args : List (String × String)} → .rest ∈ pieces → fits.go pieces path = some args →
    path.take (pieces.length - 1) <+: other → fits.go pieces other = some args
  | [], _, _, rest, _, _ => by cases rest
  | [.rest], other, args, _, h, _ => by simpa [fits.go] using h
  | .rest :: _ :: _, _, _, _, h, _ => by cases path <;> simp [fits.go] at h
  | .text s :: pieces, other, args, rest, h, before => by
    have rest : .rest ∈ pieces := by simpa using rest
    cases path with
    | nil => simp [fits.go] at h
    | cons s' path =>
      obtain ⟨n, long⟩ : ∃ n, pieces.length = n + 1 := Nat.exists_eq_succ_of_ne_zero (by cases pieces <;> simp at rest ⊢)
      simp only [List.length_cons, long, Nat.add_sub_cancel, List.take_succ_cons] at before
      cases other with
      | nil => simp at before
      | cons s'' other =>
        have ⟨eq, more⟩ := List.cons_prefix_cons.1 before
        subst eq
        simp only [fits.go] at h ⊢
        split at h
        · next eq => rw [ite_eq_left eq]; exact fits_go_below rest h (by simpa [long] using more)
        · cases h
  | .parameter name :: pieces, other, args, rest, h, before => by
    have rest : .rest ∈ pieces := by simpa using rest
    cases path with
    | nil => simp [fits.go] at h
    | cons s' path =>
      obtain ⟨n, long⟩ : ∃ n, pieces.length = n + 1 := Nat.exists_eq_succ_of_ne_zero (by cases pieces <;> simp at rest ⊢)
      simp only [List.length_cons, long, Nat.add_sub_cancel, List.take_succ_cons] at before
      cases other with
      | nil => simp at before
      | cons s'' other =>
        have ⟨eq, more⟩ := List.cons_prefix_cons.1 before
        subst eq
        simp only [fits.go] at h ⊢
        split at h
        · cases h
        · next filled =>
          rw [ite_eq_right filled]
          cases found : fits.go pieces path with
          | none => simp [found] at h
          | some args' => rw [fits_go_below rest found (by simpa [long] using more)]; simpa [found] using h

end Route

/-! ## Places -/

theorem places_head (path : Path) : ∃ rest, places path = (path ++ ["<$>"]) :: rest := by
  induction path with
  | nil => exact ⟨_, rfl⟩
  | cons s path ih => have ⟨rest, eq⟩ := ih; exact ⟨_, by rw [places, eq]; rfl⟩

/-- The nearest places come first. -/
theorem places_sorted (path : Path) : (places path).Pairwise fun a b => b.length ≤ a.length := by
  have some_label (path : Path) : ∀ p ∈ places path, 1 ≤ p.length := by
    induction path with
    | nil => simp [places]
    | cons s path ih =>
      intro p hp
      simp only [places, List.mem_append, List.mem_map, List.mem_singleton] at hp
      rcases hp with (⟨q, _, rfl⟩ | hp) | rfl
      · simp
      · split at hp <;> simp at hp; simp [hp]
      · simp
  induction path with
  | nil => simp [places]
  | cons s path ih =>
    simp only [places]
    refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨?_, ?_, ?_⟩, by simp, ?_⟩
    · exact List.pairwise_map.2 (ih.imp fun h => by simpa using h)
    · split <;> simp
    · intro a ha b hb
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
      have := some_label path q hq
      split at hb <;> simp at hb
      subst hb
      simpa using this
    · intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨q, _, rfl⟩ := List.mem_map.1 ha; simp
      · split at ha <;> simp at ha; simp [ha]

theorem mem_places_all {path start : Path} (before : start <+: path) : start ++ ["<*>"] ∈ places path := by
  induction path generalizing start with
  | nil => cases start <;> simp [places] at before ⊢
  | cons s path ih =>
    simp only [places, List.mem_append, List.mem_map, List.mem_singleton]
    cases start with
    | nil => exact .inr rfl
    | cons s' start =>
      have ⟨eq, more⟩ := List.cons_prefix_cons.1 before
      subst eq
      exact .inl (.inl ⟨_, ih more, rfl⟩)

theorem prefix_of_mem_places {path start : Path} (h : start ++ ["<*>"] ∈ places path) (noSlash : start.getLast? ≠ some "") : start <+: path := by
  induction path generalizing start with
  | nil => cases start <;> simp [places] at h ⊢
  | cons s path ih =>
    simp only [places, List.mem_append, List.mem_map, List.mem_singleton] at h
    cases start with
    | nil => exact List.nil_prefix
    | cons s' start =>
      rcases h with (⟨labels, hq, eq⟩ | h) | h
      · simp only [List.cons_append, List.cons.injEq] at eq
        obtain ⟨rfl, rfl⟩ := eq
        refine List.cons_prefix_cons.2 ⟨rfl, ih hq fun last => noSlash ?_⟩
        rw [List.getLast?_cons, last]; rfl
      · split at h
        · cases h
        · cases start <;> simp at h
          subst h; exact absurd rfl noSlash
      · simp at h

theorem mem_places_one {path start : Path} (h : start ++ ["<$>"] ∈ places path) : start = path := by
  induction path generalizing start with
  | nil => cases start <;> simp [places] at h ⊢
  | cons s path ih =>
    simp only [places, List.mem_append, List.mem_map, List.mem_singleton] at h
    rcases h with (⟨labels, hq, eq⟩ | h) | h
    · cases start with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at eq
        have ⟨_, eq⟩ := eq
        subst eq
        cases path <;> simp [places] at hq
      | cons s' start =>
        simp only [List.cons_append, List.cons.injEq] at eq
        obtain ⟨rfl, rfl⟩ := eq
        rw [ih hq]
    · split at h
      · cases h
      · have := congrArg (·.getLast?) (List.mem_singleton.1 h); simp at this
    · cases start <;> simp at h

namespace Site

private theorem look_of_get? {site : Site} {place : Place} {e : Entry} (h : site.get? place = some e) : Folder.look site place.labels = .entry e := by
  unfold get? Sight.entry? at h; split at h <;> simp_all

/-- The place that is found is the first one where something is. -/
theorem findAt_first {n : Nat} {t : Folder n} {labels : List String} {e : Entry} : {places : List (List String)} → findAt t places = some (labels, e) →
    ∃ before after, places = before ++ labels :: after ∧ ∀ p ∈ before, t.look p = .nothing
  | place :: rest, h => by
    unfold findAt at h
    split at h
    · next nothing =>
      have ⟨before, after, eq, all⟩ := findAt_first h
      exact ⟨place :: before, after, by simp [eq], by simpa [nothing] using all⟩
    · cases h; exact ⟨[], rest, rfl, by simp⟩
    · cases h

/-- If gateways take an entry for all paths below `start` for this path, there is no entry for exactly this path, and none for all paths below a longer start. -/
theorem nearest_of_find {site : Site} {path start : Path} {e : Entry} (h : site.find path = some (Place.labels { path := start, all := true }, e))
    (noSlash : start.getLast? ≠ some "") : start <+: path ∧ site.get? { path } = none ∧
      ∀ other, other <+: path → start.length < other.length → site.get? { path := other, all := true } = none := by
  have h : site.find path = some (start ++ ["<*>"], e) := h
  have ⟨before, after, eq, nothing⟩ := findAt_first h
  have mem : start ++ ["<*>"] ∈ places path := by rw [eq]; simp
  have not_here {labels : List String} (at' : labels ∈ places path)
      (long : (start ++ ["<*>"]).length < labels.length ∨ labels ≠ start ++ ["<*>"] ∧ ∃ rest, places path = labels :: rest) :
      Folder.look site labels = .nothing := by
    rcases long with long | ⟨ne, rest, first⟩
    · rw [eq] at at'
      rcases List.mem_append.1 at' with h | h
      · exact nothing _ h
      · have sorted := eq ▸ places_sorted path
        rcases List.mem_cons.1 h with h | h
        · rw [h] at long; exact absurd long (Nat.lt_irrefl _)
        · have := (List.pairwise_cons.1 (List.pairwise_append.1 sorted).2.1).1 _ h
          exact absurd long (Nat.not_lt.2 this)
    · cases before with
      | nil => rw [eq] at first; simp only [List.nil_append, List.cons.injEq] at first; exact absurd first.1.symm ne
      | cons b before => rw [eq] at first; simp only [List.cons_append, List.cons.injEq] at first; have := nothing b (by simp); rwa [first.1] at this
  have none_of {place : Place} (nothing : Folder.look site place.labels = .nothing) : site.get? place = none := by
    cases h : site.get? place with
    | none => rfl
    | some e => rw [look_of_get? h] at nothing; cases nothing
  refine ⟨prefix_of_mem_places mem noSlash, none_of ?_, fun other before' long => none_of ?_⟩
  · have ⟨rest, first⟩ := places_head path
    exact not_here (by rw [first]; simp [Place.labels]) (.inr ⟨fun eq => by have := congrArg (·.getLast?) eq; simp [Place.labels] at this, rest, first⟩)
  · exact not_here (mem_places_all before') (.inl (by simpa [Place.labels] using long))

end Site

namespace Routes

theorem find_eq {t : Routes} {method : String} {path : Path} {r : Route} {args : List (String × String)} :
    t.find method path = some (r, args) ↔
      ∃ before after, t.routes = before ++ r :: after ∧ r.method = method ∧ r.fits path = some args ∧ ∀ o ∈ before, o.method = method → o.fits path = none := by
  have one (o : Route) (x : Route × List (String × String)) :
      ((do guard (o.method == method); return (o, ← o.fits path)) : Option _) = some x ↔ o = x.1 ∧ o.method = method ∧ o.fits path = some x.2 := by
    by_cases same : o.method = method
    · cases o.fits path <;> simp [guard, same, Prod.ext_iff]
    · have : (failure : Option Unit) = none := rfl
      simp [guard, same, this]
  unfold find
  rw [List.findSome?_eq_some_iff]
  constructor
  · rintro ⟨before, o, after, eq, h, none⟩
    have ⟨h₁, h₂, h₃⟩ := (one o (r, args)).1 h
    subst h₁
    refine ⟨before, after, eq, h₂, h₃, fun o ho same => ?_⟩
    cases fit : o.fits path with
    | none => rfl
    | some args' => have := none o ho; rw [(one o (o, args')).2 ⟨rfl, same, fit⟩] at this; cases this
  · rintro ⟨before, after, eq, h₂, h₃, none⟩
    refine ⟨before, r, after, eq, (one r (r, args)).2 ⟨rfl, h₂, h₃⟩, fun o ho => ?_⟩
    cases h : ((do guard (o.method == method); return (o, ← o.fits path)) : Option _) with
    | none => rfl
    | some x => have ⟨_, same, fit⟩ := (one o x).1 h; rw [none o ho same] at fit; cases fit

/-- **A page for all paths is shown only where it belongs.** If the function `r` answers `path`, its page stands at a place for all paths below another, and
a gateway takes this entry for another path, then `r` answers there too, and gets the same arguments. -/
theorem find_of_place {t : Routes} {site : Site} (marked : t.Marked site) {path other : Path} {r : Route} {args : List (String × String)} {e : Entry}
    (here : t.find "GET" path = some (r, args)) (all : (t.place r path).all = true) (there : site.find other = some ((t.place r path).labels, e)) :
    t.find "GET" other = some (r, args) := by
  have ⟨before, after, eq, get, fits, others⟩ := find_eq.1 here
  simp only [place] at all there
  split at all
  next h =>
    rw [ite_eq_left h] at there
    simp only [Bool.and_eq_true, bne_iff_ne] at h
    obtain ⟨⟨rest, free⟩, noSlash⟩ := h
    have ⟨prefix', exact', longer⟩ := Site.nearest_of_find there noSlash
    refine find_eq.2 ⟨before, after, eq, get, Route.fits_go_below (by simpa [Route.isRest] using rest) fits prefix', fun o ho same => ?_⟩
    cases fit : o.fits other with
    | none => rfl
    | some args' =>
      exfalso
      have mem : o ∈ t.before r := by
        have ne (x : Route) (hx : x ∈ before) (get : x.method = "GET") : x.path ≠ r.path := fun eq => by
          have := others x hx get
          rw [Route.fits, eq] at this
          rw [Route.fits, this] at fits
          cases fits
        rw [Routes.before, eq, List.filter_append, List.takeWhile_append_of_pos]
        · exact List.mem_append_left _ (List.mem_filter.2 ⟨ho, by simp [same]⟩)
        · intro x hx
          have ⟨hx, get⟩ := List.mem_filter.1 hx
          simpa using ne x hx (by simpa using get)
      have mark := marked o (by rw [eq]; simp [ho]) same
      have := List.all_eq_true.1 free o mem
      by_cases one : o.isOne = true
      · have eq : other = o.start := Route.isOne_go one fit
        rw [show o.mark = { path := other } by simp [Route.mark, one, eq], exact'] at mark
        cases mark
      · simp only [one, Bool.false_or, Bool.not_eq_true'] at this
        by_cases long : o.start.length > (path.take (r.path.length - 1)).length
        · rw [show o.mark = { path := o.start, all := true } by simp [Route.mark, one], longer o.start (Route.start_prefix fit) long] at mark
          cases mark
        · rw [ite_eq_right long] at this
          rw [Route.reaches, Route.reaches_go fit prefix'] at this
          cases this
  next => cases all

/-- **The same proof, the same page.** If the function `r` makes the page for `path?query` from these arguments, and a gateway takes its entry for another
request, with the same text in the part of the query string that counts, then `r` makes the page for this request, too, and from the same arguments. -/
theorem page_of_proof {t : Routes} {site : Site} (marked : t.Marked site) {path other : Path} {query query' : String} {r : Route}
    {args : List (String × Option String)} {e : Entry} (here : t.page? path query = some (r, args)) (there : site.find other = some ((t.place r path).labels, e))
    (same : r.coverage.queryText query' = r.coverage.queryText query) : t.page? other query' = some (r, args) := by
  simp only [page?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at here
  obtain ⟨⟨r', inPath⟩, found, rfl, rfl⟩ := here
  have : t.find "GET" other = some (r', inPath) := by
    cases all : (t.place r' path).all with
    | true => exact find_of_place marked found all there
    | false =>
      have : t.place r' path = { path } := by
        simp only [place] at all ⊢
        split at all
        · cases all
        · next h => rw [ite_eq_right h]
      rw [this] at there
      have there : site.find other = some (path ++ ["<$>"], e) := there
      have ⟨before, after, eq, _⟩ := Site.findAt_first there
      have : path = other := mem_places_one (by rw [eq]; simp)
      exact this ▸ found
  simp [page?, this, same]

end Routes
end IC.Http.Internal

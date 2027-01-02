import IC.Http.Place
import IC.Http.Tree.Laws

/-!
The hash tree of a canister's pages.

Every change of it keeps what the theorems in `IC.Http.Sound` and `IC.Http.Sound.Routes` assume, and Lean checks this here: the tree was made by changes of
an empty one, and each function has an entry at its mark.
-/

namespace IC.Http.Internal

/-- Each function for `GET` has an entry of some kind at its mark. -/
def Routes.Marked (t : Routes) (site : Site) : Prop := ∀ r ∈ t.routes, r.method = "GET" → (site.get? r.mark).isSome

/-- The tree has room for all marks. `Piece.ofText` sees to that, and it is checked once more when the canister starts. -/
def Routes.Valid (t : Routes) : Prop := ∀ r ∈ t.routes, r.method = "GET" → r.mark.Fits
instance (t : Routes) : Decidable t.Valid := inferInstanceAs (Decidable (∀ r ∈ t.routes, _))

/-- A page: its place in the tree, and the part of the query string that counts. -/
structure Key where
  place : Place
  query : String
  fits : place.Fits

instance : Ord Key := ⟨fun a b => (compare a.place b.place).then (compare a.query b.query)⟩

/-- The key of a page, unless the tree has no room for it. -/
def Key.of? (place : Place) (query : String) : Option Key := if fits : place.Fits then some { place, query, fits } else none

/-- The requests that the page answers. A `HEAD` gets the same response as a `GET`, of which the gateway leaves out the body. -/
def Key.requests (key : Key) : List Digest := ["GET", "HEAD"].map (Coverage.request · key.query)

/-- The hash tree of a canister with these functions. -/
structure Pages (t : Routes) where
  site : Site
  valid : t.Valid
  made : site.Made
  marked : t.Marked site

namespace Pages
variable {t : Routes}

instance : ToHashTree (Pages t) where
  toHashTree p := toHashTree p.site
  digest p := ToHashTree.digest p.site

private theorem marks : (routes : List Route) → (∀ r ∈ routes, r.mark.Fits) → {site : Site} → site.Made →
    let after := routes.foldl (fun site r => site.insert r.mark .byUpdate) site
    after.Made ∧ ∀ place : Place, place.path.Plain → ((site.get? place).isSome ∨ ∃ r ∈ routes, r.mark = place) → (after.get? place).isSome
  | [], _, _, made => ⟨made, fun _ _ h => h.elim id fun ⟨_, h, _⟩ => by simp at h⟩
  | r :: routes, fit, site, made => by
    have here := fit r (by simp)
    have ⟨made', all⟩ := marks routes (fun r h => fit r (by simp [h])) (.insert .byUpdate made here)
    refine ⟨made', fun place plain h => all place plain ?_⟩
    rw [Site.get?_insert made here plain]
    split
    · exact .inl rfl
    · next ne =>
      rcases h with h | ⟨r', h, eq⟩
      · exact .inl h
      · rcases List.mem_cons.1 h with rfl | h
        · exact absurd eq ne
        · exact .inr ⟨r', h, eq⟩

/-- The tree at the start: marks, which say that an update call answers. -/
def start (valid : t.Valid) : Pages t :=
  let routes := t.routes.filter (·.method == "GET")
  have fit (r) (h : r ∈ routes) : r.mark.Fits := have h := List.mem_filter.1 h; valid r h.1 (by simpa using h.2)
  { site := routes.foldl (fun site r => site.insert r.mark .byUpdate) ∅
    valid
    made := (marks routes fit .empty).1
    marked := fun r h get => (marks routes fit .empty).2 r.mark (valid r h get).1 (.inr ⟨r, List.mem_filter.2 ⟨h, by simp [get]⟩, rfl⟩) }

/-- Puts an entry at the place of a page. -/
private def put (p : Pages t) (key : Key) (e : Entry) : Pages t where
  site := p.site.insert key.place e
  valid := p.valid
  made := .insert e p.made key.fits
  marked r h get := by
    rw [Site.get?_insert p.made key.fits (p.valid r h get).1]
    split
    · rfl
    · exact p.marked r h get

/-- Adds a page to the others at the same place, which have another query string. -/
def add (p : Pages t) (key : Key) (coverage : Coverage) (r : Response) : Pages t :=
  let expression := coverage.expression
  let hash := Digest.of expression.toUTF8
  let others := match p.site.get? key.place with
    | some (.page e answers) => if e == hash then answers else {}
    | _ => {}
  let answer : Answer := ⟨Coverage.response expression r⟩
  p.put key (.page hash (key.requests.foldl (·.insert · answer) others))

/-- Adds a page that another tree has. -/
def copy (p : Pages t) (old : Pages t) (key : Key) : Pages t := match old.site.get? key.place with
  | some (.page e answers) =>
    let others := match p.site.get? key.place with
      | some (.page e' answers') => if e' == e then answers' else {}
      | _ => {}
    p.put key (.page e (key.requests.foldl (fun all r => (answers[r]?).elim all (all.insert r)) others))
  | _ => p

/-- Takes a page out. If it was the only one at its place, there is again what `always` has there. -/
def remove (p : Pages t) (always : Pages t) (key : Key) : Pages t := match p.site.get? key.place with
  | some (.page e answers) =>
    let answers := key.requests.foldl (·.erase ·) answers
    if !answers.isEmpty then p.put key (.page e answers) else match h : always.site.get? key.place with
      | some e => p.put key e
      | none =>
        { site := p.site.erase key.place
          valid := p.valid
          made := .erase key.place p.made
          marked := fun r hr get => by
            rw [Site.get?_erase p.made key.fits.1 (p.valid r hr get).1]
            split
            · next eq => have := always.marked r hr get; rw [← eq, h] at this; cases this
            · exact p.marked r hr get }
  | _ => p

end Pages
end IC.Http.Internal

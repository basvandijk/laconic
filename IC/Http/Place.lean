import IC.Http.Route
import IC.Http.Coverage
import IC.Http.Tree

/-!
Where the page of a function stands in the hash tree, and what a proof of it has to cover.
-/

namespace IC.Http.Internal

namespace Route

/-- The first segments, up to a parameter or `*`. -/
def start (r : Route) : Path := go r.path
where
  go : List Piece → Path
    | .text s :: pieces => s :: go pieces
    | _ => []

/-- Does it answer some path that begins like this? -/
def reaches (r : Route) (start : Path) : Bool := go r.path start
where
  go : List Piece → Path → Bool
    | _, [] => true
    | .text s :: pieces, s' :: start => s == s' && go pieces start
    | .parameter _ :: pieces, s :: start => !s.isEmpty && go pieces start
    | .rest :: _, _ => true
    | [], _ => false

/-- Does it answer one path only? -/
def isOne (r : Route) : Bool := r.path.all (· matches .text _)

/-- Each function for `GET` always has an entry here, of some kind. It keeps a page for all paths from being the answer where this function answers. -/
def mark (r : Route) : Place := { path := r.start, all := !r.isOne }

/-- What a proof of its page has to cover besides the path. -/
def coverage (r : Route) : Coverage := { parameters := r.fields }

end Route

namespace Routes

/-- The function for a page, and what it gets: the arguments in its path, and those behind the `?`. It gets no more than what a proof covers, since gateways
take a page for every request that agrees in this. With all of the query string, somebody who asks for `/?%6Dessage=…` could have a page certified for `/`,
with a message for everybody. (`page_of_proof` in IC/Http/Sound/Routes.lean proves that this is enough.) -/
def page? (t : Routes) (path : Path) (query : String) : Option (Route × List (String × Option String)) := do
  let (r, args) ← t.find "GET" path
  return (r, withFields args (fields (r.coverage.queryText query)))

/-- The functions for `GET` that come before this one. -/
def before (t : Routes) (r : Route) : List Route := (t.routes.filter (·.method == "GET")).takeWhile (·.path != r.path)

/-- Where the page of `r` at this path stands. The page of `/docs/*` is the same for all paths below `/docs`, so one entry can be for all of them, if
gateways take it only where `r` answers. So a function that comes before `r` and answers some of these paths must have an entry of its own that is nearer.
(`find_of_place` in IC/Http/Sound/Routes.lean proves that this is enough.) -/
def place (t : Routes) (r : Route) (path : Path) : Place :=
  let start := path.take (r.path.length - 1)
  -- The entry of a function for one path is the nearest one there. That of a function for several is at the start of their paths.
  let isFree := (t.before r).all fun o => o.isOne || !(if o.start.length > start.length then o.start.isPrefixOf path else o.reaches start)
  -- An entry for all paths below `/a/` counts for `/a/b` as well. No function has such a start, since its path has no `//`. So this is for the proof.
  if r.isRest && isFree && start.getLast? != some "" then { path := start, all := true } else { path }

/-- The functions whose pages have no parameters in their paths. Each has one page, which stands where its mark is. -/
def withoutParameters (t : Routes) : List Route := t.routes.filter fun r => r.method == "GET" && r.inPath.isEmpty && t.place r r.start == r.mark

end Routes
end IC.Http.Internal

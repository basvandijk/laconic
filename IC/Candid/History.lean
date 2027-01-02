/-!
Which values of earlier versions a version of the program can read, and how.

The type of the values of a structure can be another one in each version. A value stays as it was written, and is read as if each version since then had
converted all values: into ones of its own type, if nothing gets lost by that, or by a clause `from (old : T) => …`. But the program that runs only has
its own clauses, and not those of the versions before it. And it can be an earlier version that is installed again. Then it does not know what the
values mean that have been written since.

So the directory keeps which types the values had, and which ones there were clauses for. This file says what follows from that. Types are only numbers
here: two have the same one if they are the same. What a type is, and how a value of one becomes one of another, is in `IC.Candid.Schema`.

What is proved about these rules is in tests/Proofs/History.lean:

- no value is taken for one that means something else, also if earlier versions are installed again, in any order. For that, a type has to mean the same
  whenever values have it. If the values of a version mean something else than those of the one before it in this canister, also if that has written none,
  it needs another type, and a clause for theirs. And if the name of a field or a case is gone, it must not come back for something else;
- what a program has a place for, no version has given up since the values were written, unless a clause of the program takes them from before that, or the
  upgrade fails;
- if a program has a clause for the type that a value was written with, this reads the value, or the upgrade fails;
- if a version since then had a clause for this type, the program has one as well, or the upgrade fails;
- if an earlier version is installed again, and has not been forgotten, it reads the values that it knew as before, or the upgrade fails;
- if nothing has been written since, no version since had its type, and it has not been forgotten, it can always be installed again.
-/

namespace IC.Candid.History

/-- What is kept of a version, or of several that came one after the other and had the same type of values. A history has the last ones first. -/
structure Version where
  /-- The type of the values. -/
  type : Nat
  /-- The types that there were clauses for. -/
  clauses : List Nat

/-! ## Which types mean the same

A type does not say if an amount is one of dollars or of cents. If the values of one type become ones of the next without a clause, both mean the same,
as far as anybody has said. If there is a clause, they can mean something else. -/

/-- What is known about types. -/
structure Meanings where
  /-- For each type one that means the same. It is the same one for all types that do. -/
  table : List (Nat × Nat) := []
  /-- The one for the type of the last version. -/
  now : Nat := 0

/-- What the versions of a history say about types. -/
def meanings : List Version → Meanings
  | [] => {}
  | v :: before =>
    let { table, now } := meanings before
    let own := match table.lookup v.type with
      -- A type means what it did when values had it before.
      | some type => type
      | none => if before.isEmpty || v.clauses.any (table.lookup · == some now) then v.type else now
    let table := (v.type, own) :: table
    -- There may have been no values that a clause was for. Then all that is known of their type is that it means something else.
    { table := table ++ (v.clauses.filter (table.lookup · |>.isNone)).map fun type => (type, type), now := own }

/-- Can values of the last version become ones of this type without a clause? Not if it is known, and means something else. -/
def Meanings.allows (m : Meanings) (type : Nat) : Bool := (m.table.lookup type).all (· == m.now)

/-! ## What becomes of the values of a version -/

/-- What becomes of the values that were written while they had the same type. -/
inductive Way where
  /-- They have the type that values have now. -/
  | own
  /-- The program has a clause for them. -/
  | clause
  /-- They are read as if the next version had converted them. -/
  | next
  /-- An earlier version had a clause for them, so this one has to have one, too. -/
  | needsClause
  /-- They have been others in between, because of a clause, and now values have their type again. -/
  | unclear
  /-- They have become others in between, because of a clause, and these had their type again. A clause for this type could be for the ones or for the others. -/
  | older
  /-- A part of them has been lost in between, and now there is a place for it again. Nobody would expect that it is missing. -/
  | dropped
  /-- They mean something else than those of the next version, which has no clause for them. -/
  | meansOther
  deriving DecidableEq

/-- Has one of the `later` versions had a clause for values of this type? It was for all of them, or that version could not have started. -/
def wasConverted (type : Nat) (later : List Version) : Bool := later.any (·.clauses.contains type)

/-- Has a version that brought this type back had a clause for one of those in between? Then values of this type that are from before have become others with it.
The next version is the first of the `later` ones. -/
def cameBackAsOthers (type : Nat) (later : List Version) : Bool :=
  later.zipIdx.any fun (v, i) => v.type == type && (later.take i).any (v.clauses.contains ·.type)

/-- Does the program know of the versions `since` those that had its type? It does if it has a clause for one of them that none of these had. If not, it
can be one of these, which is installed again. -/
def knows (p : Version) (since earlier : List Version) : Bool :=
  p.clauses.any fun type => since.any (·.type == type) && !earlier.any fun v => v.type == p.type && v.clauses.contains type

/-- Those of the versions `since` that values go through on their way to the program `p`, or to a clause of it. -/
def onTheWay (p : Version) : (since : List Version) → List Version
  | [] => []
  | v :: since => v :: if p.clauses.contains v.type then [] else onTheWay p since

/-- What becomes of the values of the version `v`, if the program `p` starts. It is the last of the `later` ones, which begin with the next one after `v`.
Those `before` it begin with the last one before `v`. `loses s t u` says whether a value of the type `s` has a part that is lost if it becomes one of the
type `t`, and that the type `u` has a place for. -/
def way (loses : Nat → Nat → Nat → Bool) (p : Version) (later : List Version) (v : Version) (before : List Version) : Way :=
  match later with
  | [] => .own
  | next :: _ =>
    let since := later.dropLast
    if p.clauses.contains v.type then if cameBackAsOthers v.type later then .older else .clause
    else if wasConverted v.type later then if p.type == v.type then .unclear else .needsClause
    -- If the program is an earlier version, its values have to be what they were. If not, they are what all versions since then have made of them.
    else if v.type == p.type && since.any (p.clauses.contains ·.type) && !knows p since (v :: before) then .unclear
    else if (onTheWay p since).any (loses v.type ·.type p.type) then .dropped
    else if (meanings (v :: before)).allows next.type then .next
    else .meansOther

/-- What becomes of the values of each version in the history `past`, which ends with the ones that are `later`. -/
def ways (loses : Nat → Nat → Nat → Bool) (p : Version) : (later : List Version) → (past : List Version) → List Way
  | _, [] => []
  | later, v :: before => way loses p later v before :: ways loses p (v :: later) before

/-! ## When a version starts -/

/-- Forgets the versions since the last one with the type of the program `p`, if the program can be that one, and no values are left of those since then.
`hasValues` says which versions have some, by their numbers: the first one has the number 0. -/
def goBack (hasValues : Nat → Bool) (p : Version) (past : List Version) : List Version :=
  let since := past.takeWhile (·.type != p.type)
  let earlier := past.drop since.length
  if earlier.isEmpty || knows p since earlier || (List.range since.length).any fun i => hasValues (earlier.length + i) then past else earlier

/-- The history with the version `p` as the last one. -/
def add (p : Version) (past : List Version) : List Version := match past with
  | last :: before =>
    if last.type == p.type then { last with clauses := last.clauses ++ p.clauses.filter (!last.clauses.contains ·) } :: before else p :: past
  | [] => [p]

end IC.Candid.History

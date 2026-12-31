/-
Equality of Candid types.
-/
import IC.Candid.Reference

namespace Tests

open IC.Candid

/-- Are the types the same? They may be infinite, so a question that comes up again has the answer
yes. (That each is a subtype of the other is not enough: every `opt` is a subtype of every other.) -/
partial def same (a b : ClosedType) : Bool := go [(a.type, b.type)] []
where
  go : List (Candid.Slot × Candid.Slot) → List (Candid.Slot × Candid.Slot) → Bool
    | [], _ => true
    | (t, u) :: rest, seen =>
      if seen.contains (t, u) then go rest seen else
      let all (ts us : Array Candid.Slot) : Bool := ts.size == us.size && go ((ts.zip us).toList ++ rest) ((t, u) :: seen)
      match t, u with
      | .primitive p, .primitive q => p == q && go rest seen
      | .ref i, .ref j => match a.table[i]!, b.table[j]! with
        | .opt t, .opt u | .vec t, .vec u => all #[t] #[u]
        | .record fs, .record gs | .variant fs, .variant gs => fs.map (·.1) == gs.map (·.1) && all (fs.map (·.2)) (gs.map (·.2))
        | .func args rets ann, .func args' rets' ann' =>
          args.size == args'.size && ann == ann' && all (args ++ rets) (args' ++ rets')
        | .service ms, .service ms' => ms.map (·.1) == ms'.map (·.1) && all (ms.map (·.2)) (ms'.map (·.2))
        | _, _ => false
      | _, _ => false

end Tests

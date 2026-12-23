/-
Random test data, the same for the same seed.
-/
namespace Tests

abbrev Gen := StateM StdGen

/-- A number below `n`, or 0. -/
def below (n : Nat) : Gen Nat := fun g => if n = 0 then (0, g) else let (r, g) := randNat g 0 (n - 1); (r, g)

/-- True once in `n` times. -/
def once (n : Nat) : Gen Bool := return (← below n) == 0

def pick [Inhabited α] (xs : Array α) : Gen α := return xs[← below xs.size]!

def times (n : Nat) (g : Gen α) : Gen (List α) := (List.range n).mapM fun _ => g

/-- A number whose size is random too, so that small and very large ones come up. -/
def anyNat (maxBits : Nat) : Gen Nat := do
  let bits ← below (maxBits + 1)
  below (2 ^ bits)

/-- Keys below 200 in ascending order, with up to three changes: some are missing, out of order or there twice. -/
def anyKeys : Gen (List Nat) := do
  let mut keys := (List.range (← below 100)).map (2 * ·)
  for _ in [0:← below 4] do
    let i ← below keys.length
    keys ← match ← below 6 with
      | 0 => pure (keys.eraseIdx i)
      | 1 => pure (keys.insertIdx i (keys.getD i 0))
      | 2 => pure (keys.set i (← below 200))
      | 3 => pure (keys ++ [← below 200])
      | 4 => pure keys.reverse
      | _ => times keys.length (below 60)
  return keys

end Tests

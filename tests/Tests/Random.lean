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

/-! ## In tests of canisters -/

/-- Random data from a generator that goes on each time. -/
def Gen.from (generator : IO.Ref StdGen) (gen : Gen α) : BaseIO α := generator.modifyGet gen

/-- How long a random test is, or something like that. The environment can give another number: `STEPS=1000 lake test -- --limit 600 "random versions"`. -/
def setting (name : String) (usual : Nat) : IO Nat := do
  let some text ← IO.getEnv name | return usual
  let some number := text.toNat? | throw <| .userError s!"`{name}` has to be a number, and not {text.quote}"
  return number

/-- The seeds for the test with this number, of so many that share them. `SEEDS="5 24"` says which ones there are for all these tests, and
`SEEDS=7` that there is only this one. -/
def seedsFor (number tests : Nat) (usual : Nat) : IO (List Nat) := do
  let (first, last) ← match (← IO.getEnv "SEEDS").map (·.splitOn " " |>.map (·.toNat?)) with
    | none => pure (1, usual)
    | some [some seed] => pure (seed, seed)
    | some [some first, some last] => pure (first, last)
    | some _ => throw <| .userError "`SEEDS` has to be one number, or the first and the last one, such as `SEEDS=\"5 24\"`"
  return (List.range' first (last + 1 - first)).filter fun seed => seed % tests == number % tests

end Tests

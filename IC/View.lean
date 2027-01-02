import IC.Execution

/-!
Code that reads the canister's variables, and nothing else, so that its result can change only if one of them does:

    def total : View Nat := return (← balances.get).foldl (fun n _ balance => n + balance) 0

Web pages are made of such code (`IC.Http`).
-/

namespace IC

/-- Code that reads variables of the canister, and nothing else: not the time, not who asks, not another canister. It can be used wherever
code reads the state. -/
@[irreducible] def View (α : Type) : Type := Read α

namespace View

unseal View in
/-- Reads a variable. This is for the kinds of variables that the library has, and will ask for more when somebody has to know who has read one. -/
@[always_inline, inline] def Internal.ofRead (run : Read α) : View α := run
open Internal (ofRead)
unseal View in
@[always_inline, inline] private def run (x : View α) : Read α := x

unseal View in
@[always_inline] instance : Monad View := inferInstanceAs (Monad Read)
instance : MonadExceptOf Error View where
  throw e := ofRead (throw e)
  tryCatch x handler := ofRead (tryCatch x.run fun e => (handler e).run)
instance : Inhabited (View α) := ⟨throw default⟩
instance : MonadLift (Except Error) View := ⟨fun x => ofRead (liftM x)⟩
instance : MonadLift (Except String) View := ⟨fun x => ofRead (liftM x)⟩

@[always_inline] instance [MonadLiftT Read μ] : MonadLiftT View μ := ⟨fun x => liftM x.run⟩

/-- Code whose result never changes while the canister runs this version of the program. Nothing checks that it is so. -/
def ofConstant (x : Read α) : View α := ofRead x

end View
end IC

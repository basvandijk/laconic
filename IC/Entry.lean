import IC.Call
import IC.State

/-!
What a canister's entry points are made of. `export_canister` (`IC.Meta.Export`) puts them
together.
-/

namespace IC

/-! ## The message that `inspect_message` decides about -/

/-- The method that the message is for. -/
def calledMethod : Inspect String := System.msgMethodName

/-- The arguments of the message, or an error if they are not of the type `α`: one value, or
`Args` for more. -/
def calledArguments (α : Type) [CandidArgs α] : Inspect α := do
  match decodeCandid α (← System.msgArgData) with
  | .ok a => return a
  | .error e => fail s!"the arguments cannot be read: {e}"

namespace Export

open IC.Candid

/-! ## Entry points -/

/-- What a method may give in the context `c`: a value, or code that computes one. -/
class Result (τ : Type) (c : Context) (α : outParam Type) where
  run : τ → AsyncM c α

@[always_inline] instance [Includes c a] : Result (AtomicM a α) c α := ⟨AsyncM.ofAtomic⟩
@[always_inline] instance [Includes c a] : Result (AsyncM a α) c α := ⟨AsyncM.cast⟩
@[always_inline] instance : Result (View α) c α := ⟨fun x => AsyncM.ofAtomic (liftM x : Read α)⟩
@[always_inline] instance {ε α β : Type} {m : Type → Type} [Result (m (Except ε α)) c β] : Result (ExceptT ε m α) c β := ⟨fun x => Result.run (τ := m (Except ε α)) x⟩
@[always_inline] instance (priority := low) [CandidArgs α] : Result α c α := ⟨AsyncM.pure⟩

/-- Reads the argument number `i`. -/
@[inline] def argument (α : Type) [CandidType α] (name : String) (i : _root_.Candid.FieldId) : FieldDecoder α :=
  field (.name name) i CandidType.default? CandidType.decode

/-- Reads the arguments of a message, and runs the code that `decoder` makes of them. -/
@[inline] def withArguments (decoder : FieldDecoder (AsyncM c α)) : AsyncM c α := do
  match readMessage decoder (← System.msgArgData) with
  | .ok x => x
  | .error e => fail s!"the arguments cannot be read: {e}"

/-- Runs a method, and answers its call with the result. `header` is the start of a reply: the
types of the values. -/
@[inline] def method [CandidArgs α] (header : ByteArray) (x : AsyncM c α) : BaseIO Unit := do
  let task ← Task.new (answered := false)
  x.run task fun
    | .ok a => do
      if ← task.answer then
        System.msgReplyDataAppend (CandidArgs.encode a header)
        System.msgReply
    | .error (.reject message) => do if ← task.answer then System.msgReject message
    | .error e => System.trap (toString e)

@[inline] def inspection (x : AsyncM .inspect Bool) : BaseIO Unit := AsyncM.runAlone do if ← x then System.acceptMessage

/-- What `methodRef%` stands for. -/
def ownMethod (kind : MethodKind) (σ : Type) (name : String) : Read (MethodRef kind σ) := return ⟨← canisterSelf, name⟩

/-- The Candid types of a method's result. -/
def resultTypes (c : Context) (τ : Type) [Result τ c α] [CandidArgs α] : List Ty := CandidArgs.types α

end Export

end IC

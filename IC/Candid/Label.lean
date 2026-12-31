import Candid.Hash

/-!
The labels of fields and alternatives. They have a file of their own because `IC.Import` needs them too: the program `ic`
should not have to be compiled with the rest of `IC.Candid`.
-/

namespace IC.Candid

open _root_.Candid (FieldId hashFieldName)

/-- The label of a record field or a variant's alternative: a name, or a number. -/
inductive Label where
  | name (text : String)
  | id (n : FieldId)
  deriving DecidableEq, Repr, Inhabited

/-- What identifies the field in a message. -/
def Label.fieldId : Label → FieldId
  | .name text => hashFieldName text
  | .id n => n

/-- The label of a field or constructor with this name in Lean. `_7_` is the number 7. -/
def Label.ofName (name : String) : Label :=
  let digits := ((name.drop 1).dropEnd 1).toString
  if name.length > 2 && name.startsWith "_" && name.endsWith "_" && digits.all Char.isDigit then
    match digits.toNat? with
    | some n => if n < UInt32.size then .id n.toUInt32 else .name name
    | none => .name name
  else .name name

end IC.Candid

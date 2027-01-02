import Lean.Elab.Deriving.Basic
import Lean.Elab.Deriving.Util
import IC.Candid.Derive
import IC.StableKey.Range

/-!
`deriving StableKey`.

The bytes of a structure are those of its fields, in the order in which they are declared, so
the map is sorted by the first field, then by the second, and so on. A structure with one
field has the bytes of that field. The bytes of any other inductive type are the number of
the constructor, counted from 0, and those of its arguments. This is also the order that
`deriving Ord` defines, and `deriving OrderedKey` proves it.

A field or argument that is a proof takes no bytes. It is checked when a key is read.
-/

namespace IC.StableKey.Derive

open Lean Elab Meta Command Term Parser.Term
open IC.Candid.Derive (lastPart nameIn numeral textOfName)

/-- What the bytes of a constructor's arguments are made of. -/
structure Arguments where
  /-- The constructor. -/
  name : Name
  /-- A variable for each argument. -/
  vars : Array Ident
  /-- Those that are not proofs: their variables, names and types. -/
  parts : Array (Ident × String × Term)
  /-- The proofs, with what they prove: a term for an `IC.Candid.Condition`. -/
  proofs : Array (Ident × Term)
  deriving Inhabited

/-- The values of a type's parameters, for texts. Those that are types have their names. -/
def parameterValues (xs : Array Expr) (parameters : Array Name) : TermElabM (Array IC.Candid.Derive.Value) :=
  IC.Candid.Derive.parameterValues xs parameters (some fun x => `((IC.StableKey.Format.typeName (IC.StableKey.format $x)).short))

/-- Looks at the arguments of a constructor. -/
def arguments (type : Name) (parameters : Array Name) (name : Name) : TermElabM Arguments := do
  let info ← getConstInfoCtor name
  forallTelescopeReducing info.type fun xs _ => do
    let arguments := xs[info.numParams...*].toArray
    let values ← parameterValues xs[*...info.numParams].toArray parameters
    let function ← `((@$(mkCIdent name) $(parameters.map (mkIdent · : Name → Term))*))
    -- An argument that has no name gets one with macro scopes from Lean. In a structure these only mean that a macro declares it.
    let isStructure := Lean.isStructure (← getEnv) type
    let hasName (argument : LocalDecl) := isStructure || !argument.userName.hasMacroScopes
    let mut vars := #[]
    let mut parts := #[]
    let mut proofs := #[]
    for x in arguments, i in [0:arguments.size] do
      let decl ← x.fvarId!.getDecl
      -- Lean keeps the default value of an argument in its type, and that can be made of other arguments.
      let decl := decl.setType decl.type.cleanupAnnotations
      let shown := decl.userName.eraseMacroScopes
      let var := mkIdent (← mkFreshUserName (.mkSimple s!"x{i}"))
      vars := vars.push var
      if !decl.binderInfo.isExplicit then throwError "`{name}`: the argument `{shown}` is implicit, so a key cannot have it"
      if ← isProp decl.type then
        if (← synthInstance? (← mkAppM ``Decidable #[decl.type])).isNone then
          throwError "`{name}`: the condition{indentExpr decl.type}\nhas no `Decidable` instance, so it cannot be checked when a key is read"
        for y in arguments do
          let argument ← y.fvarId!.getDecl
          let isKnown := hasName argument && (← getLocalDeclFromUserName argument.userName).fvarId == argument.fvarId
          if decl.type.containsFVar argument.fvarId && !isKnown && !(← isProp argument.type) then
            throwError "`{name}`: the condition{indentExpr decl.type}\nis about an argument that has no name, or the same as a later one. \
              Give it a name of its own: later versions find out by the names what the condition is about"
        let (key, shown) ← IC.Candid.Derive.conditionTexts values decl.type
        proofs := proofs.push (var, ← `({ key := $key, shown := $shown }))
      else
        if ← isType x then throwError "`{name}`: the argument `{shown}` is a type, so a key cannot have it"
        if decl.type.hasAnyFVar fun f => arguments.any (·.fvarId! == f) then
          throwError "`{name}`: the type of `{shown}` depends on another argument, which that of a part of a key cannot"
        if decl.type.getUsedConstants.contains type then
          throwError "`{name}`: `{shown}` has the type{indentExpr decl.type}\nso `{type}` contains itself, which a key cannot"
        if !decl.type.hasFVar && (← synthInstance? (← mkAppM ``IC.StableKey #[decl.type])).isNone then
          throwError "`{name}`: `{shown}` has the type{indentExpr decl.type}\nwhich cannot be a part of a key. `deriving StableKey` or `StableKey.via` makes it one{← hint decl.type}"
        parts := parts.push (var, if hasName decl then lastPart shown else "",
          ← `(argument_type% $function $(Syntax.mkNumLit (toString i))))
    return { name, vars, parts, proofs }
where
  /-- What to say of some types, after "has no instance" and the like. -/
  hint (type : Expr) : MetaM MessageData := do
    let some head := type.getAppFn.constName? | return "."
    if head == ``Float || head == ``Float32 then
      return ". (A number with a fractional part has no order that all of its values are in: `NaN` is neither less than another one nor equal to itself.)"
    if [``Array, ``List, ``Std.TreeMap, ``Std.HashMap, ``Std.TreeSet, ``Std.HashSet].contains head then
      return ". Keys of a map in stable memory are small as a rule: maybe this should be in its values."
    return "."

namespace Arguments
variable (a : Arguments)

/-- The type of all of them, as a tuple. One is itself. -/
def type : CommandElabM Term := do
  if a.parts.isEmpty then return ← `(Unit)
  a.parts.pop.foldrM (init := a.parts.back!.2.2) fun (_, _, t) rest => `($t × $rest)

/-- Their values, or a pattern for them. -/
def tuple : CommandElabM Term := do
  if a.parts.isEmpty then return ← `(())
  a.parts.pop.foldrM (init := (a.parts.back!.1 : Term)) fun (x, _, _) rest => `(($x, $rest))

def pattern : CommandElabM Term := `($(mkCIdent a.name) $a.vars*)

/-- The function that applies the constructor to such a tuple, unless what it demands does not hold. -/
def make : CommandElabM Term := do
  let value ← a.proofs.foldrM (init := ← `(some $(← a.pattern))) fun (h, _) rest => `(if $h:ident : _ then $rest else none)
  `(fun $(← a.tuple) => $value)

/-- The format of the arguments, which is `format`, with what is demanded of them. -/
def conditional (format : Term) : CommandElabM Term :=
  a.proofs.foldrM (init := format) fun (_, shown) rest => `(IC.StableKey.Format.where $shown $rest)

end Arguments

/-- The proof that a constructor and its arguments give the value back. It states the equation, because Lean would otherwise compute both sides to find
it, and that goes too far for a condition like `1 = 2`. -/
def lawful (lean : Term) (cs : Array Arguments) : CommandElabM Term := do
  let alternatives ← cs.mapM fun c => do
    let proof ← match c.proofs.toList with
      | [] => `(rfl)
      | (h, _) :: others => do
        let proof ← others.foldlM (init := ← `(dite_eq_left $h)) fun proof (h, _) => `(Eq.trans $proof (dite_eq_left $h))
        `(($proof : ($(← c.make) $(← c.tuple) : Option $lean) = some _))
    `(matchAltExpr| | $(← c.pattern) => $proof)
  `(by exact fun $alternatives:matchAlt*)

/-- The constructor with a number, if there is one. It is found in a few steps, however many there are. -/
partial def search (cs : Array Arguments) (i : Ident) (first stop : Nat) : CommandElabM Term := do
  if stop - first ≤ 1 then return ← `(some $(mkCIdent cs[first]!.name))
  let middle := (first + stop) / 2
  `(bif Nat.blt $i $(numeral middle) then $(← search cs i first middle) else $(← search cs i middle stop))

/-- A type without parameters whose constructors have no arguments. -/
def isEnumeration (name : Name) : CommandElabM Bool := liftCoreM <| isEnumType name

/-- What the type is called: a term for an `IC.StableKey.Format.TypeName`. -/
def typeName (info : InductiveVal) (parameters : Array Name) : CommandElabM Term := do
  let values ← liftTermElabM <| forallTelescopeReducing info.type fun xs _ => parameterValues xs parameters
  let arguments ← values.mapM fun value =>
    -- What people see is known of each value, and not of a type.
    if value.shown?.isSome then `(IC.StableKey.Format.TypeName.text $value.exact) else `(IC.StableKey.Format.typeName (IC.StableKey.format $value.term))
  let parts := (privateToUserName info.name).componentsRev
  let names := (List.range parts.length).map fun n => textOfName ((parts.take (n + 1)).foldr (fun part name => name ++ part) .anonymous)
  `(IC.StableKey.Format.TypeName.of $(quote names) [$arguments,*])

/-- An upgrade knows types and constructors by their names. Two of them that macros declare can look the same, although Lean tells them apart. -/
def checkNames (type : Name) (constructors : Array String) : CommandElabM Unit := do
  if type.hasMacroScopes then
    throwError "`{textOfName type}` is a name that only the macro knows which declares this type. An upgrade knows the types in a key by their \
      names, so the macro needs the name as an argument"
  let sorted := constructors.qsort (· < ·)
  for a in sorted, b in sorted.toSubarray 1 do
    if a == b then throwError "`{type}` has two constructors with the name `{a}`, by which an upgrade knows them"

def mkInstance (name : Name) : CommandElabM Unit := do
  let info ← getConstInfoInduct name
  if info.numIndices > 0 then throwError "`{name}` is a family of types, which cannot be keys"
  let inType ← liftTermElabM <| forallTelescopeReducing info.type fun _ sort => isDefEq sort (mkSort 1)
  unless inType do throwError "`{name}` is not in `Type`, so its values cannot be keys"
  let parameters ← liftTermElabM <| Deriving.mkInductArgNames info
  let binders ← liftTermElabM <| IC.Candid.Derive.binders [``IC.StableKey] info parameters
  let lean ← `(@$(mkCIdent name) $(parameters.map (mkIdent · : Name → Term))*)
  checkNames name (info.ctors.toArray.map (nameIn name))
  let cs ← liftTermElabM <| info.ctors.toArray.mapM (arguments name parameters)
  let (type, law) := (← typeName info parameters, ← lawful lean cs)
  if Lean.isStructure (← getEnv) name then
    let some c := cs[0]? | throwError "unreachable: a structure has a constructor"
    let fields ← c.parts.mapM fun (_, name, t) => `(($(quote name), IC.StableKey.format $t))
    let format ← c.conditional (← `(IC.StableKey.Format.fields [$fields,*]))
    elabCommand (← `(instance $binders:bracketedBinder* : IC.StableKey $lean :=
      IC.StableKey.ofRepr (β := $(← c.type)) (IC.StableKey.Format.named $type $format) (fun $(← c.pattern) => $(← c.tuple)) $(← c.make) $law))
    let beginning := mkIdent (← liftCoreM (mkFreshUserName `π))
    elabCommand (← `(@[default_instance] instance {$beginning : Type} $binders:bracketedBinder* [IC.KeyBeginning $beginning $(← c.type)] :
      IC.KeyBeginning $beginning $lean := IC.KeyBeginning.via (β := $(← c.type)) (fun $(← c.pattern) => $(← c.tuple))))
  else if cs.isEmpty then throwError "`{name}` has no values, so a map cannot have keys of it"
  else if ← isEnumeration name then
    let names : Array Term := cs.map (quote <| nameIn name ·.name)
    let i := mkIdent `i
    let find ← `(fun $i:ident => bif Nat.blt $i $(numeral cs.size) then $(← search cs i 0 cs.size) else none)
    elabCommand (← `(instance : IC.StableKey $lean := IC.StableKey.ofEnumeration $type [$names,*] $(mkCIdent (name ++ `ctorIdx)) $find $law))
  else
    let constructors ← cs.mapM fun c => do
      let conditions : Array Term := c.proofs.map fun (_, shown) => shown
      let fields ← c.parts.mapM fun (_, name, t) => `(($(quote name), IC.StableKey.format $t))
      `(IC.StableKey.Constructor.mk (Args := $(← c.type)) $(quote (nameIn name c.name)) $(← c.make) [$conditions,*]
        (IC.StableKey.Format.fields [$fields,*]))
    let parts ← cs.mapIdxM fun i c => do
      `(matchAltExpr| | $(← c.pattern) => ⟨⟨$(numeral i), Nat.le_of_ble_eq_true rfl⟩, $(← c.tuple)⟩)
    elabCommand (← `(instance $binders:bracketedBinder* : IC.StableKey $lean :=
      IC.StableKey.ofConstructors $type #[$constructors,*] (fun $parts:matchAlt*) $law))

/-! ## `deriving OrderedKey`

It proves that the order of a type's bytes is that of its `Ord` instance, which has to be the derived one, or one
that is the same by computation. -/

/-- Proves that `compare` of two tuples with `n` components is that of two values with these arguments, as `deriving Ord` defines it. -/
def tupleOrder (n : Nat) : CommandElabM Term := do
  let law ← (n - 1).foldM (init := ← `(IC.StableKey.compare_end _ _)) fun _ _ rest => `(IC.StableKey.compare_pair _ _ $rest)
  `(Eq.trans $law rfl)

/-- Fails if an instance is missing that the proof needs, of the type itself or of a part of its keys. -/
def checkInstances (binders : TSyntaxArray ``bracketedBinder) (name : Name) (lean : Term) (cs : Array Arguments) : TermElabM Unit :=
  withoutModifyingEnv do
    addInstance ``lexOrd .local (eval_prio default)
    elabBinders binders fun _ => do
      let missing (cls : Name) (type : Term) : TermElabM Bool := return (← synthInstance? (← elabType (← `($(mkCIdent cls) $type)))).isNone
      for cls in [``Ord, ``IC.StableKey] do
        if ← missing cls lean then
          throwError "`OrderedKey` says that the bytes of `StableKey` are in the order of `Ord`, but `{name}` has no `{lastPart cls}` instance yet. \
            `deriving Ord, StableKey, OrderedKey` makes all three, in this order"
      for c in cs do
        for (_, field, type) in c.parts do
          for cls in [``Ord, ``IC.StableKey, ``IC.OrderedKey] do
            if ← missing cls type then
              throwError "`{c.name}`: {if field.isEmpty then "an argument" else s!"`{field}`"} has the type{indentExpr (← elabType type)}\nwhich has no \
                `{lastPart cls}` instance, so nothing is known about the order of its keys. `deriving {lastPart cls}` gives one to a type of \
                your own, and `deriving instance {lastPart cls} for …` to one that you have not written"

def mkOrdered (name : Name) : CommandElabM Unit := do
  let info ← getConstInfoInduct name
  let parameters ← liftTermElabM <| Deriving.mkInductArgNames info
  let binders ← liftTermElabM <| IC.Candid.Derive.binders [``Ord, ``IC.StableKey, ``IC.OrderedKey] info parameters
  let lean ← `(@$(mkCIdent name) $(parameters.map (mkIdent · : Name → Term))*)
  let cs ← liftTermElabM <| info.ctors.toArray.mapM (arguments name parameters)
  liftTermElabM <| checkInstances binders name lean cs
  let proof ← if Lean.isStructure (← getEnv) name then do
      let some c := cs[0]? | throwError "unreachable: a structure has a constructor"
      if c.parts.isEmpty then
        `(IC.OrderedKey.ofList (fun _ => []) (fun _ => rfl) (fun _ => rfl) fun a b _ _ => by cases a; cases b; rfl)
      else
        `(IC.OrderedKey.via (β := $(← c.type)) (fun $(← c.pattern) => $(← c.tuple)) fun a b => by
          cases a; cases b; exact Eq.symm $(← tupleOrder c.parts.size))
    else if ← isEnumeration name then `(IC.OrderedKey.ofEnumeration (h := $(← lawful lean cs)) fun _ _ => rfl)
    else
      -- What the bytes of each constructor are, and then all pairs of them.
      let named (what : String) (i : Nat) : Ident := mkIdent (.mkSimple s!"{what}{i}")
      -- If Lean compared the bytes of two keys by computation, it could take all memory for that. So `rfl` is never tried before the law.
      let pairs (what : String) (numbered : Name) (law other : Term) (behind : Term → CommandElabM Term) : CommandElabM (TSyntaxArray ``Lean.Parser.Tactic.tacticSeq) := do
        let names : Array Ident := cs.mapIdx fun i _ => named what i
        cs.mapM fun c => do
          let same ← if c.parts.isEmpty then `(rfl) else `(Eq.trans $law $(← behind (← tupleOrder c.parts.size)))
          `(Lean.Parser.Tactic.tacticSeq| cases b <;> simp only [$[$names:ident],*] <;> refine $(mkCIdent numbered) ?_ <;> first
            | exact IC.StableKey.then_other rfl _ $other
            | exact Eq.trans (IC.StableKey.then_same _ _) $same)
      let proof ← `(IC.OrderedKey.ofBytes
        (fun a b r s => by
          cases a
          $[· $(← pairs "bytes" ``compare_numbered (← `(IC.StableKey.compare_bytes_key _ _ _ _)) (← `(_)) fun h => `(congrArg (Ordering.then · _) $h))]*)
        (fun a b => by
          cases a
          $[· $(← pairs "last" ``compare_numbered_last (← `(IC.StableKey.compare_last_key _ _)) (← `(Ordering.eq)) pure)]*))
      (cs.mapIdx fun i c => (i, c)).foldrM (init := proof) fun (i, c) rest => do
        let equation (f law : Name) : CommandElabM (Term × Term) := return (
          ← c.vars.foldrM (fun x rest => `(∀ $x:ident, $rest)) (← `($(mkCIdent f) ($(← c.pattern) : $lean) =
            IC.StableKey.count $(numeral i) ++ $(mkCIdent f) ($(← c.tuple) : $(← c.type)))),
          ← c.vars.foldrM (fun x rest => `(fun $x:ident => $rest)) (← `($(mkCIdent law) $(numeral i) $(← c.tuple) rfl)))
        let (bytes, bytesProof) ← equation ``bytes ``bytes_numbered
        let (last, lastProof) ← equation ``last ``last_numbered
        `(have $(named "bytes" i) : $bytes := $bytesProof
          have $(named "last" i) : $last := $lastProof
          $rest)
  let before ← get
  modify ({ · with messages := {} })
  elabCommand (← `(attribute [local instance] lexOrd in
    instance $binders:bracketedBinder* : IC.OrderedKey $lean := $proof))
  let messages := (← get).messages
  if messages.hasErrors then
    -- Lean may just have given up on a large type.
    if messages.toList.any (·.data.hasTag (`runtime).isPrefixOf) then
      modify ({ · with messages := before.messages ++ messages })
      return
    set before
    let derived ← liftTermElabM <| elabBinders binders fun _ => do
      let key ← synthInstance (← elabType (← `(IC.StableKey $lean)))
      return [``ofRepr, ``ofConstructors, ``ofEnumeration].any ((← unfoldDefinition? key).getD key).isAppOf
    unless derived do
      throwError "`deriving OrderedKey` knows the bytes of `deriving StableKey`, but `{name}` has others. \
        For those of `StableKey.via` there is `OrderedKey.via`"
    throwError "Lean cannot see that the order of the `Ord` instance of `{name}` is that of its bytes, which is the one of \
      `deriving Ord`: {← shape cs}, compared one after the other. The order in a map is that of the bytes. If it is the same order, \
      make the instance with `deriving Ord`, or prove it with `OrderedKey.via`"
  modify fun s => { s with messages := before.messages ++ s.messages }
where
  shape (cs : Array Arguments) : CommandElabM String := do
    let some c := cs[0]? | return ""
    if cs.size > 1 then return "first the constructors, in the order of the declaration, then their arguments"
    return "the fields " ++ ", ".intercalate (c.parts.map (·.2.1)).toList

initialize registerDerivingHandler ``IC.OrderedKey fun names => do
  names.forM mkOrdered
  return true

initialize registerDerivingHandler ``IC.StableKey fun names => do
  if ← names.anyM fun name => return (← getConstInfoInduct name).all.length > 1 then throwError "the types of a `mutual` block cannot be keys"
  names.forM mkInstance
  return true

end IC.StableKey.Derive

import Lean.Elab.Deriving.Basic
import Lean.Elab.Deriving.Util
import Lean.Util.MonadCache
import IC.Candid.Class

/-!
`deriving CandidType`.

A structure becomes a `record` with a field for each of its fields, and any other inductive
type a `variant` with an alternative for each constructor. Names are used as they are: a
field or constructor whose name is a keyword of Lean is written `«from»`, and one named
`_7_` has the number 7 for its label.

A constructor's value depends on its arguments:

    | Stopped                             Stopped, which is Stopped : null
    | Ok (_ : Nat)    or  | Ok : Nat → …  Ok : nat
    | BadFee (expected_fee : Nat)         BadFee : record { expected_fee : nat }
    | Pair (_ _ : Nat)                    Pair : record { nat; nat }

So the arguments that have names are the fields of a record, and an argument without one is
the value itself.

A field or argument that is a proof is not part of the Candid type. It is checked when a
value is read, and one for which it does not hold does not fit the type:

    structure Transfer where
      amount : Nat
      positive : 0 < amount
      deriving CandidType

What it demands, and the default values of a structure's fields, are of use to a `stable state` when the type changes
(`IC.Candid.Ty.where`, `IC.Candid.Ty.withDefault`).
-/

namespace IC.Candid.Derive

open Lean Elab Meta Command Term Parser.Term

/-- `argument_type% f i` is the type of `f`'s argument number `i`, counted from 0, without a default value. -/
syntax (name := argumentType) "argument_type% " term:max num : term

@[term_elab argumentType] def elabArgumentType : TermElab := fun stx _ => do
  let i := stx[2].isNatLit?.getD 0
  let type ← inferType (← elabTermAndSynthesize stx[1] none)
  forallBoundedTelescope type (some (i + 1)) fun xs _ => do
    let some x := xs[i]? | throwError "there is no argument {i}"
    return (← inferType x).cleanupAnnotations

/-- `declaration_name%` is the full name of the declaration that this is in, as a text that no other one has. -/
syntax (name := declarationName) "declaration_name%" : term

@[term_elab declarationName] def elabDeclarationName : TermElab := fun _ _ => do
  return mkStrLit <| ".".intercalate <| ((← getDeclName?).getD .anonymous).components.map fun
    | .str _ part => part.quote
    | part => toString part

/-- The default value of a field, if it has one. -/
inductive Default (α : Type) where
  | none
  /-- Nobody can say what it is in an old value: it depends on other fields, or a tactic makes it, or the compiler has no code for it. Or it is that of an
  argument of a case, which is not for old values. -/
  | unknown
  | known (value : α)
  deriving Inhabited

/-- A field of a record: an argument of a constructor that is not a proof. -/
structure Field where
  /-- Its place among the constructor's arguments. -/
  index : Nat
  label : Label
  var : Ident
  default : Default Term := .none
  /-- If it is a parent of the structure: the fields that have another default value here, for `Ty.parent`. -/
  defaults : Array Term := #[]

/-- What an alternative of a variant has for a value. -/
inductive Payload where
  | null
  | value (f : Field)
  | record (fs : Array Field)

structure Constructor where
  name : Name
  /-- The constructor, applied to the parameters of its type. -/
  function : Term
  label : Label
  /-- A variable for each argument. -/
  vars : Array Ident
  payload : Payload
  /-- The arguments that are proofs. Each has what it proves in the words of the program, which is all that the sender of a value gets to see, and
  the two texts for `Condition.key` and `Condition.shown`, which have the values of constants as well. -/
  proofs : Array (Ident × String × Term × Term)

def lastPart (n : Name) : String := match n.eraseMacroScopes with
  | .str _ s => s
  | n => n.toString

/-- A name as it is in stable memory. `Name.toString` depends on the version of Lean: it puts `«»` around names with certain letters, and which ones these are
has changed before. Here they are only around a part with an ASCII character that no name has without them, such as a space or a dot. The name of something
private does not say which module it is in, and what a macro declares has the name that the macro calls it. Without `marks` there are none, as in the label of a
certified variable. -/
def textOfName (name : Name) (marks : Bool := true) : String :=
  let isPlain (c : Char) : Bool := c.isAlphanum || "_'!?".contains c || c.toNat ≥ 128
  let part : Name → String
    | .str _ s => if !marks || !s.isEmpty && s.all isPlain then s else s!"«{s}»"
    | .num _ n => toString n
    | .anonymous => ""
  ".".intercalate ((privateToUserName name).eraseMacroScopes.components.map part)

/-- A character in a text that is in quotation marks in stable memory. What `String.quote` makes of it depends on the version of Lean, too. -/
def escaped (c : Char) : String := if c == '"' || c == '\\' then s!"\\{c}" else if c == '\n' then "\\n" else c.toString

def quoted (text : String) : String := s!"\"{String.join (text.toList.map escaped)}\""

/-- What something is called in its type, such as a constructor. That can have dots. -/
def nameIn (type name : Name) : String := textOfName ((privateToUserName name).replacePrefix (privateToUserName type) .anonymous)

def numeral (n : Nat) : Term := Syntax.mkNumLit (toString n)

def quoteLabel : Label → CommandElabM Term
  | .name text => `(IC.Candid.Label.name $(quote text))
  | .id n => `(IC.Candid.Label.id $(numeral n.toNat))

/-- In ascending order of the labels' ids. Two labels with one id are an error. -/
def sortById (type : Name) (label : α → Label) (xs : Array α) : CommandElabM (Array α) := do
  let sorted := xs.qsort fun a b => (label a).fieldId < (label b).fieldId
  for a in sorted, b in sorted.toSubarray 1 do
    if (label a).fieldId == (label b).fieldId then
      throwError "`{type}`: `{(label a).toString}` and `{(label b).toString}` are the same to Candid, which identifies a name by its hash"
  return sorted

/-! ### Conditions

Two conditions are the same if they have the same text (`Condition.key`). So this has all that they consist of, and no more than that. It makes no
difference how a version of Lean prints terms, in which namespace a type is, how something in the condition is proved, or what a constant or a
parameter in it is called: what counts is its value. -/

/-- What stands for something that has no text. -/
def unknown : String := "(without a text)"

/-- The type as the texts of conditions have it: without the namespaces of names, so that it is the same for a copy of a type. -/
partial def outline (t : Ty) : String := match t.bare with
  | .prim p => primitiveName p
  | .opt t => s!"opt {outline t}"
  | .vec t => s!"vec {outline t}"
  | .record fs => s!"record \{{fields fs}}"
  | .variant fs => s!"variant \{{fields fs}}"
  | .named name args values _ _ =>
    -- `Name.toString` has made it, and `String.toName` reads that again, except for what a macro adds.
    let name := match ((name.splitOn "._@").headD name).toName with
      | .anonymous => name
      | name => textOfName (.mkSimple (lastPart name))
    let values := values.elim "" (·.1 ())
    s!"{name}{if args.isEmpty then "" else types args}{if values.isEmpty then "" else s!" of {values}"}"
  | .func arguments results annotations =>
    let annotations := annotations.map fun | .query => " query" | .oneway => " oneway" | .compositeQuery => " composite_query"
    s!"func {types arguments} -> {types results}{String.join annotations}"
  | .service methods => s!"service \{{"; ".intercalate (methods.map fun (name, t) => s!"{quoted name} : {outline t}")}}"
  | .where _ _ t | .withDefault _ t | .parent _ t => outline t
where
  fields (fs : List (Label × Ty)) : String := "; ".intercalate (fs.map fun (l, t) => s!"{l} : {outline t}")
  types (ts : List Ty) : String := s!"({", ".intercalate (ts.map outline)})"

/-- Is it the type of a map or a set? -/
def hasNoOrder : Ty → Bool
  | .where condition _ t => (condition ()).isOfContainer || hasNoOrder t
  | .withDefault _ t | .parent _ t => hasNoOrder t
  | _ => false

/-- The text of the value at `pos`, which is written in its Candid form, and where it ends. It has the names of fields and alternatives. So it stays the
same if they come in another order, or if the type gets more alternatives. The elements of a set and the entries of a map are in the order of their texts,
since those of a `Std.HashSet` come in an order that says nothing. -/
partial def textAt (bytes : ByteArray) (t : Ty) (pos : Nat) : String × Nat :=
  let simple {α} (text : α → String) : Read α → String × Nat
    | .ok a next => (text a, next)
    | .error _ => ("?", bytes.size)
  let sorted (fs : List (Label × Ty)) := fs.mergeSort fun (l, _) (m, _) => l.fieldId ≤ m.fieldId
  match t.body with
  | .prim p => match p with
    | .null | .reserved | .empty => (primitiveName p, pos)
    | .bool => simple toString (readBool bytes pos)
    | .nat => simple toString (readNat bytes pos)
    | .int => simple toString (readInt bytes pos)
    | .nat8 => simple toString (readUInt8 bytes pos)
    | .nat16 => simple toString (readUInt16 bytes pos)
    | .nat32 => simple toString (readUInt32 bytes pos)
    | .nat64 => simple toString (readUInt64 bytes pos)
    | .int8 => simple (toString ·.toInt8) (readUInt8 bytes pos)
    | .int16 => simple (toString ·.toInt16) (readUInt16 bytes pos)
    | .int32 => simple (toString ·.toInt32) (readUInt32 bytes pos)
    | .int64 => simple (toString ·.toInt64) (readUInt64 bytes pos)
    | .float32 => simple (s!"the float32 with the bits {·}") (readUInt32 bytes pos)
    | .float64 => simple (s!"the float64 with the bits {·}") (readUInt64 bytes pos)
    | .text => simple quoted (readText bytes pos)
    | .principal => simple toString (readPrincipal bytes pos)
  | .opt t => if bytes[pos]? != some 1 then ("none", pos + 1) else
    let (text, next) := textAt bytes t (pos + 1)
    (s!"some {text}", next)
  | .vec element => Id.run do
    let .ok n next := readNat bytes pos | return ("?", bytes.size)
    let mut (texts, next) := (Array.emptyWithCapacity n, next)
    for _ in [0:n] do
      let (text, after) := textAt bytes element next
      texts := texts.push text
      next := after
    if hasNoOrder t then texts := texts.qsort (· < ·)
    return (s!"[{", ".intercalate texts.toList}]", next)
  | .record fs => Id.run do
    let mut (texts, next) := (#[], pos)
    for (label, t) in sorted fs do
      let (text, after) := textAt bytes t next
      texts := texts.push s!"{label} := {text}"
      next := after
    return (s!"\{{", ".intercalate texts.toList}}", next)
  | .variant fs => match readNat bytes pos with
    | .ok i next => match (sorted fs)[i]? with
      | some (label, t) => if t.body matches .prim .null then (label.toString, next) else
        let (text, next) := textAt bytes t next
        (s!"({label} {text})", next)
      | none => ("?", bytes.size)
    | .error _ => ("?", bytes.size)
  | .func .. => simple (fun (principal, method) => s!"{principal}.{quoted method}") (readMethod bytes pos)
  | .service _ => simple toString (readPrincipal bytes pos)
  | .named .. | .where .. | .withDefault .. | .parent .. => ("?", bytes.size)

/-- The exact text of a value. -/
def textOf [CandidType α] (a : α) : String := (textAt (CandidType.encode a .empty) (CandidType.type α) 0).1

/-- Terms for two texts of a value: an exact one, and what people see of it. For the exact one its type has to be one of the simple ones, or to have a
`CandidType` instance: the text of a `Repr` can be the same for two values, such as numbers with a fractional part, and another version of Lean can show them
in another way. -/
def valueTexts? (type : Expr) (value : Term) : TermElabM (Option (Term × Term)) := do
  let type ← whnfR type
  unless ← isDefEq (← inferType type) (mkSort 1) do return none
  let head := type.getAppFn.constName?.getD .anonymous
  let same (text : Term) : Option (Term × Term) := some (text, text)
  if head == ``String then return some (← `(IC.Candid.Derive.quoted $value), ← `(($value).quote))
  if head == ``Char then return some (← `("'" ++ IC.Candid.Derive.escaped $value ++ "'"), ← `(($value).quote))
  if [``Nat, ``Int, ``Fin, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize, ``Int8, ``Int16, ``Int32, ``Int64, ``ISize].contains head then
    return same (← `(toString $value))
  if type.isConst then if ← isEnumType head then
    let arms ← (← getConstInfoInduct head).ctors.toArray.mapM fun c => `(matchAltExpr| | $(mkCIdent c) => $(quote (nameIn head c)))
    return same (← `((match ($value) with $arms:matchAlt* : String)))
  let has (name : Name) : TermElabM Bool := do
    let some found ← synthInstance? (← mkAppM name #[type]) | return false
    return !found.getUsedConstants.any (isNoncomputable (← getEnv))
  unless ← has ``IC.CandidType do return none
  let exact ← `(IC.Candid.Derive.textOf $value)
  let shown ← if ← has ``Repr then `(toString (repr $value)) else if ← has ``ToString then `(toString $value) else pure exact
  return some (exact, shown)

/-- What a condition mentions that counts by its value: a parameter, a constant, or a field of one of them. With two terms for the text of the value:
an exact one, and what people see. -/
structure Value where
  expr : Expr
  term : Term
  name : String
  exact : Term
  /-- There is none for a parameter that is a type. -/
  shown? : Option Term

/-- One with a text, or with `unknown` for it. -/
def Value.of (expr type : Expr) (term : Term) (name : String) : TermElabM Value := do
  let (exact, shown) := (← valueTexts? type term).getD (← `(IC.Candid.Derive.unknown), ← `(IC.Candid.Derive.unknown))
  return { expr, term, name, exact, shown? := some shown }

/-- The parameters `xs` of a type that have values, such as the 20 of `Text 20`, and with `typeText?` also those that are types. In the program they are
called `parameters`. -/
def parameterValues (xs : Array Expr) (parameters : Array Name) (typeText? : Option (Ident → TermElabM Term) := none) : TermElabM (Array Value) :=
  (xs.zip parameters).filterMapM fun (x, name) => do
    let (type, shownName) := (← inferType x, (← x.fvarId!.getUserName).eraseMacroScopes.toString)
    if ← isType x then
      -- A proposition has no text, and neither has something like `Type`.
      if ← isDefEq type (mkSort 1) then
        let some text := typeText? | return none
        return some { expr := x, term := mkIdent name, name := shownName, shown? := none, exact := ← text (mkIdent name) }
    -- An instance for another parameter is the one that Lean finds, but one like `[Settings]` is what the program has chosen.
    else if (← isProp type) || (← x.fvarId!.getBinderInfo).isInstImplicit && type.hasFVar then return none
    some <$> Value.of x type (mkIdent name) shownName

/-- Those of the parameters `xs` of a type for which a derived instance asks for an instance of the class: they are types, and there is no parameter
`[cls x]` that gives one. -/
def typesWithout (cls : Name) (xs : Array Expr) : MetaM (Array Expr) := do
  let given ← (← xs.filterM fun x => return (← x.fvarId!.getBinderInfo).isInstImplicit).mapM inferType
  xs.filterM fun x => do
    return (← isDefEq (← inferType x) (mkSort 1)) && !given.any fun type => type.isAppOf cls && type.getAppArgs[0]? == some x

/-- The binders of a derived instance: the parameters of the type, and instances of the classes for them. -/
def binders (classes : List Name) (info : InductiveVal) (parameters : Array Name) : TermElabM (TSyntaxArray ``bracketedBinder) :=
  forallTelescopeReducing info.type fun xs _ => do
    let own ← (xs.zip parameters).mapIdxM fun i (x, name) => do
      -- Lean takes a parameter for an instance if it knows the type.
      if (← x.fvarId!.getBinderInfo).isInstImplicit then
        let before : Array Term := (parameters.take i).map (mkIdent ·)
        `(bracketedBinderF| {$(mkIdent name) : argument_type% (@$(mkCIdent info.name) $before*) 0})
      else `(bracketedBinderF| {$(mkIdent name)})
    let others ← classes.toArray.flatMapM fun cls => do
      let types ← typesWithout cls xs
      (xs.zip parameters).filterMapM fun (x, name) => do
        if types.contains x then some <$> `(bracketedBinderF| [$(mkCIdent cls) $(mkIdent name)]) else return none
    return own ++ others

/-- With the instances of `CandidType` that a derived instance has for these parameters. -/
def withInstances (xs : Array Expr) (k : TermElabM α) : TermElabM α := do
  (← typesWithout ``IC.CandidType xs).foldr (init := k) fun x k => do
    withLocalDecl (← mkFreshUserName `inst) .instImplicit (← mkAppM ``IC.CandidType #[x]) fun _ => k

/-- What a term stands for if it counts by its value: one of these parameters, a constant, or a field of such a value, as in `limits.title`. That counts
by itself, so another field of `limits` makes no difference. Functions, types and instances have no value. -/
partial def value? (parameters : Array Value) (e : Expr) : TermElabM (Option Value) := do
  if let some parameter := parameters.find? (·.expr == e) then return parameter
  let some name := e.getAppFn.constName? | return none
  let (term, shown) ← if e.isConst then
      unless (← getConstInfo name) matches .defnInfo _ | .opaqueInfo _ do return none
      if ← isInstance name then return none
      pure ((mkCIdent name : Term), lastPart name)
    else
      let some info ← getProjectionFnInfo? name | return none
      unless e.getAppNumArgs == info.numParams + 1 do return none
      let some owner ← value? parameters e.appArg! | return none
      pure (← `(@$(mkCIdent name) $(.replicate info.numParams (← `(_)))* $owner.term), s!"{owner.name}.{lastPart name}")
  let type ← inferType e
  if (← isProp type) || (← whnf type) matches .forallE .. | .sort _ then return none
  -- If a constant is in many universes, `term` does not say which one is meant, and a `noncomputable` one has no code.
  let rec owner : Expr → Expr
    | .app _ e => owner e
    | e => e
  if owner e matches .const _ (_ :: _) || (owner e).constName?.any (isNoncomputable (← getEnv)) then
    let unknown ← `(IC.Candid.Derive.unknown)
    return some { expr := e, term, name := shown, exact := unknown, shown? := some unknown }
  some <$> Value.of e type term shown

/-- The name of a constant. A type and what belongs to it, such as a field, are without the namespace that the type is in: a clause
`from (old : T) => …` is for a copy of an old type, which is in another one. -/
def constantText (name : Name) : MetaM String := do
  let env ← getEnv
  let module := (env.getModuleIdxFor? name).elim env.mainModule (env.header.moduleNames[·.toNat]!)
  let name := privateToUserName name
  -- The type can be private, or what belongs to it, or both.
  let isType (name : Name) := [name, mkPrivateNameCore module name].any fun name =>
    (env.find? name).any fun info => info matches .inductInfo _ || info.type.getForallBody matches .sort (.succ _)
  let rec inType : Name → Option String
    | .anonymous => none
    | type@(.str parent _) | type@(.num parent _) =>
      if isType type then some s!"{textOfName (.mkSimple (lastPart type))}.{nameIn type name}" else inType parent
  if isType name then return textOfName (.mkSimple (lastPart name))
  return (inType name.getPrefix).getD (textOfName name)

/-- Is this argument an instance that Lean finds, such as the `Ord Nat` of a comparison? If it has something in it whose type is a class, and that is not
an instance, the program has chosen it. -/
def isFound (parameters : Array Value) (argument : Expr) : MetaM Bool := do
  let isClass (e : Expr) : MetaM Bool := return (← isClass? e).isSome
  unless ← isClass (← inferType argument) do return false
  if ← parameters.anyM fun x => return argument.containsFVar x.expr.fvarId! && (← isClass (← inferType x.expr)) then return false
  argument.getUsedConstants.allM fun name => return (← isInstance name) || !(← isClass (← getConstInfo name).type)

/-- Prints terms. The state has what counts by its value and has been there so far, and the other array the parameters. The text of a term depends on how
many variables are bound around it, and not on what those in it are called: `==` does not look at that either. -/
abbrev TextM := MonadCacheT (Expr × Nat) String (StateRefT (Array Value) (ReaderT (Array Value) TermElabM))

/-- The exact text of a term. It has all arguments of a function except for proofs and instances. The variables in `bound` are those that are bound
around it, which have numbers for names. -/
partial def exactText (e : Expr) (bound : Array Expr := #[]) : TextM String := checkCache (e, bound.size) fun _ => do
  let (parameters, there) := (← readThe (Array Value), ← getThe (Array Value))
  if let some i := there.findIdx? (·.expr == e) then return s!"${i + 1}"
  if let some value ← value? parameters e then
    modifyThe (Array Value) (·.push value)
    return s!"${there.size + 1}"
  -- `Time` is another word for `Nat`.
  if (← isType e) && !(← isProp e) then
    let type ← whnfR e
    if type != e then return ← exactText type bound
  let bind (word arrow : String) (type body : Expr) : TextM String := do
    let type' ← exactText type bound
    withLocalDeclD `x type fun x => return s!"({word} #{bound.size + 1} : {type'}{arrow} {← exactText (body.instantiate1 x) (bound.push x)})"
  let application (parts : Array String) : String := if parts.size == 1 then parts[0]! else s!"({" ".intercalate parts.toList})"
  match e with
  | .mdata _ e => exactText e bound
  | .lit (.natVal n) => return toString n
  | .lit (.strVal s) => return quoted s
  | .fvar x => return (← (bound.idxOf? e).elim (return textOfName (← x.getUserName)) fun i => return s!"#{i + 1}")
  | .sort u => return if u.isZero then "Prop" else "Type"
  | .const name _ => constantText name
  | .lam _ type body _ => bind "fun" " =>" type body
  | .forallE _ type body _ => bind "∀" "," type body
  | .letE _ _ value body _ => exactText (body.instantiate1 value) bound
  | .proj type i e =>
    let field := (getStructureFields (← getEnv) type)[i]?.getD (.mkSimple (toString i))
    return s!"({← constantText (type ++ field)} {← exactText e bound})"
  | .app .. =>
    if let some app ← matchMatcherApp? e then
      -- The function that Lean has made for a `match` is called after the first place in the program that has the same one. Its type has the patterns.
      -- Lean also matches all proofs that are about the value: those are left out, and so are the variables that are in no pattern then.
      let type ← inferType (mkAppN (.const app.matcherName app.matcherLevels.toList) app.params)
      let isProof ← app.discrs.mapM (isProof ·)
      let withoutProofs (es : Array Expr) : Array Expr := (es.zip isProof).filterMap fun (e, isProof) => if isProof then none else some e
      let texts (es : Array Expr) (bound : Array Expr) : TextM String := return ", ".intercalate (← es.toList.mapM (exactText · bound))
      let alternatives ← forallBoundedTelescope type (some (1 + app.discrs.size + app.alts.size)) fun xs _ =>
        ((xs.extract (1 + app.discrs.size)).zip app.alts).mapM fun (x, body) => do
          forallTelescope (← inferType x) fun variables result => do
            let patterns := withoutProofs result.getAppArgs
            let bound := bound ++ variables.filter fun x => patterns.any (·.containsFVar x.fvarId!)
            return s!" | {← texts patterns bound} => {← exactText (body.beta variables) bound}"
      let matched := s!"(match {← texts (withoutProofs app.discrs) bound} with{String.join alternatives.toList})"
      return application (#[matched] ++ (← app.remaining.mapM (exactText · bound)))
    let (f, args) := (e.getAppFn, e.getAppArgs)
    if f.isConstOf ``OfNat.ofNat && args.size == 3 then return s!"({← exactText args[1]! bound} : {← exactText args[0]! bound})"
    -- `unreachable!` and `assert!` say where they are in the file, and `assert!` also what is written there. That is not a part of the condition.
    if let some (_, arity) := [(``_root_.panic, 3), (``panicWithPos, 6), (``panicWithPosWithDecl, 7)].find? (f.isConstOf ·.1) then
      if arity ≤ args.size then
        return application (#["panic", ← exactText args[0]! bound] ++ (← (args.extract arity).mapM (exactText · bound)))
    let mut parts := #[← exactText f bound]
    for argument in args do
      unless ← isFound parameters argument do
        parts := parts.push (← if ← isProof argument then pure "_" else exactText argument bound)
    return application parts
  | .bvar _ | .mvar _ => return "?"

/-- A term for the exact text of a condition, and one for what people see. Both have the values of the parameters and constants in it: the condition of
`Text 20` is not that of `Text 10`. -/
def conditionTexts (parameters : Array Value) (condition : Expr) : TermElabM (Term × Term) := do
  let condition := (← instantiateMVars condition).cleanupAnnotations
  let (text, values) ← ((exactText condition).run.run #[]).run parameters
  let text := if text.startsWith "(" then ((text.drop 1).dropEnd 1).toString else text
  let mut key : Term := quote text
  let mut shown : Term := quote (toString (← ppExpr condition))
  let mut (keyWord, shownWord) := (", where ", ", where ")
  for value in values, i in [1:values.size + 1] do
    key ← `($key ++ $(quote s!"{keyWord}${i} = ") ++ $value.exact)
    keyWord := ", "
    if let some text := value.shown? then
      shown ← `($shown ++ $(quote s!"{shownWord}{value.name} = ") ++ $text)
      shownWord := ", "
  return (key, shown)

/-! ### Default values -/

/-- The definition that Lean has for the default value of a field, also for one of a parent. The structure has these parameters. -/
def defaultFunction (type field : Name) (numParams : Nat) : MetaM (Default Name) := do
  let env ← getEnv
  if let some function := getEffectiveDefaultFnForField? env type field then
    let dependsOnOthers := (← forallTelescope (← getConstInfoDefn function).type fun xs _ => return xs.size) != numParams
    return if dependsOnOthers then .unknown else .known function
  let constructor ← getConstInfo (mkFlatCtorOfStructCtorName (getStructureCtor env type).name)
  let isMadeByTactic := (constructor.type.getForallBodyMaxDepth numParams).find? fun
    | .forallE name type .. => name == field && type.isAutoParam
    | _ => false
  return if isMadeByTactic.isSome then .unknown else .none

/-- A term for this default value. Lean has no code for it, so it gets a definition of its own. That is a function, since a constant would be computed
whenever the program starts, also if nothing needs it. -/
def defaultValue (type field : Name) (numParams : Nat) (parameters : Array Name) : TermElabM (Default Term) := do
  let function ← match ← defaultFunction type field numParams with
    | .none => return .none
    | .unknown => return .unknown
    | .known function => pure function
  let info ← getConstInfoDefn function
  let env ← getEnv
  -- It is private, since two modules can derive instances for the same type of a third one.
  let name := mkPrivateName env (privateToUserName type ++ field ++ `whenMissing)
  unless env.contains name do
    -- Otherwise the compiler would say later that it has made no code.
    try withOptions (Elab.async.set · false) do
      let (type, value) := (mkForall `unit .default (mkConst ``Unit) info.type, mkLambda `unit .default (mkConst ``Unit) info.value)
      addAndCompile (.defnDecl { name, levelParams := info.levelParams, type, value, hints := .abbrev, safety := .safe })
    catch _ =>
      setEnv env
      return .unknown
  .known <$> `(@$(mkCIdent name) () $(parameters.map (mkIdent · : Name → Term))*)

/-- The fields of a structure that are no proofs, also those of its parents, each with the path to it: the structures, and the field of each. -/
partial def allFields (type : Name) (path : List (Name × Name) := []) : MetaM (Array (Name × List (Name × Name))) := do
  let env ← getEnv
  (getStructureFields env type).flatMapM fun field => do
    let path := path ++ [(type, field)]
    if let some parent := isSubobjectField? env type field then return ← allFields parent path
    let some function := getProjFnForField? env type field | return #[]
    return if ← forallTelescope (← getConstInfo function).type fun _ type => isProp type then #[] else #[(field, path)]

/-- The type of a field with this default value. That is a function here too, since a message or a `state` needs only the type. -/
def withDefault [CandidType α] (value : Unit → α) : Ty := .withDefault (fun _ => some (CandidType.encode (value ()) .empty)) (CandidType.type α)

/-- The fields of the parent `parent args` of a structure that have another default value than there, for `Ty.parent`. -/
def otherDefaults (type : Name) (params : Array Expr) (parameters : Array Name) (parent : Name) (args : Array Expr) : TermElabM (Array Term) := do
  (← allFields parent).filterMapM fun (field, path) => do
    let value (function : Name) (args : Array Expr) : MetaM Expr := do
      let value := mkAppN (← mkConstWithFreshMVarLevels function) args
      -- Also for a default value that the structure only inherits Lean makes a definition, which is another one than that of the parent.
      return (← unfoldDefinition? value).getD value
    let isSame ← match ← defaultFunction type field params.size, ← defaultFunction parent field args.size with
      | .none, .none | .unknown, .unknown => pure true
      | .known f, .known g => withReducible (isDefEq (← value f params) (← value g args))
      | _, _ => pure false
    if isSame then return none
    let path ← path.mapM fun (type, name) => `(($(quote type.toString), IC.Candid.Label.ofName $(quote (lastPart name))))
    let unknown ← `(IC.Candid.Ty.withDefault (fun _ => none) (.prim .empty))
    let type ← match ← defaultValue type field params.size parameters with
      -- The type of the field can have no instance here: that of the parent can be written by hand, without this field, or that of the field can be `scoped`.
      | .known value => `(by first | exact IC.Candid.Derive.withDefault fun _ => $value | exact $unknown)
      | _ => pure unknown
    some <$> `(([$(path.toArray),*], $type))

/-- Looks at the arguments of a constructor. -/
def constructor (siblings : List Name) (parameters : Array Name) (isStructure : Bool) (name : Name) : TermElabM Constructor := do
  let info ← getConstInfoCtor name
  forallTelescopeReducing info.type fun xs _ => do
    let arguments := xs[info.numParams...*].toArray
    let params := xs[*...info.numParams].toArray
    withInstances params do
    let values ← parameterValues params parameters (some fun x => `(IC.Candid.Derive.outline (IC.CandidType.type (α := $x))))
    let mut vars := #[]
    let mut fields : Array Field := #[]
    let mut anonymous := #[]
    let mut proofs := #[]
    -- What conditions call the arguments. One without a name is `_0_`, `_1_` … there, as is the field that it becomes in Candid.
    let mut names ← getLCtx
    for x in arguments, i in [0:arguments.size] do
      let decl ← x.fvarId!.getDecl
      -- Lean keeps the default value of an argument in its type, and that can be made of other arguments.
      let annotated := decl.type
      let decl := decl.setType annotated.cleanupAnnotations
      let shown := decl.userName.eraseMacroScopes
      let var := mkIdent (← mkFreshUserName (.mkSimple s!"x{i}"))
      vars := vars.push var
      if !decl.binderInfo.isExplicit then throwError "`{name}`: the argument `{shown}` is implicit, so a message cannot have it"
      if ← isProp decl.type then
        proofs := proofs.push <| ← withLCtx' names do return (var, toString (← ppExpr decl.type), ← conditionTexts values decl.type)
      else
        if ← isType x then throwError "`{name}`: the argument `{shown}` is a type, so a message cannot have it"
        if decl.type.hasAnyFVar fun f => arguments.any (·.fvarId! == f) then
          throwError "`{name}`: the type of `{shown}` depends on another argument, which a Candid type cannot"
        -- The generated code would fail too, with less to say. (An instance for a parameter, or
        -- for one of the types that are being derived, does not exist yet.)
        let pending := decl.type.hasFVar || decl.type.getUsedConstants.any siblings.contains
        if !pending && (← synthInstance? (← mkAppM ``IC.CandidType #[decl.type])).isNone then
          -- The modules of these three import this one.
          let unfolded ← Meta.transform decl.type (pre := fun e => return .continue (← whnfR e))
          let isStable := unfolded.getUsedConstants.any [`IC.StableMap, `IC.StableSet, `IC.StableArray].contains
          let remedy := if isStable then "A `StableMap`, a `StableSet` or a `StableArray` cannot be a part of another type. Each of them is a \
            `stable state` of its own" else "`deriving CandidType` or `CandidType.via` gives it one"
          throwError "`{name}`: `{shown}` has the type{indentExpr decl.type}\nwhich has no Candid type. {remedy}"
        let default ← if isStructure then defaultValue info.induct shown info.numParams parameters else do
          -- That of an argument of a case is not for old values. But they do not get `none` instead of it. It can be `none` in other words, such as `default`.
          let isNone (value : Expr) : MetaM Bool := do
            if !(← whnf decl.type).isAppOf ``Option then return false
            let before ← IO.getNumHeartbeats
            -- If this takes too long, there have to be heartbeats left for the rest.
            try tryCatchRuntimeEx (return (← whnf value).isAppOf ``Option.none) fun _ => return false
            finally IO.setNumHeartbeats before
          let isOther ← annotated.getOptParamDefault?.elim (pure annotated.isAutoParam) fun value => return !(← isNone value)
          pure <| if isOther then .unknown else .none
        let defaults ← if !isStructure then pure #[] else match isSubobjectField? (← getEnv) info.induct shown with
          | some parent => otherDefaults info.induct params parameters parent decl.type.getAppArgs
          | none => pure #[]
        let isAnonymous := decl.userName.hasMacroScopes || decl.userName.isAnonymous
        if isAnonymous && !isStructure then names := names.setUserName x.fvarId! (.mkSimple s!"_{fields.size}_")
        fields := fields.push { index := i, label := .ofName (lastPart shown), var, default, defaults }
        anonymous := anonymous.push isAnonymous
    let payload ← if isStructure then pure (.record fields)
      else if fields.isEmpty then pure .null
      else if anonymous.all (!·) then pure (.record fields)
      else if !anonymous.all id then
        throwError "`{name}`: either every argument has a name, and they are the fields of a record, or none has"
      else match fields with
        | #[f] => pure (.value f)
        | fs => pure (.record (fs.mapIdx fun i f => { f with label := .id i.toUInt32 }))
    return { name, function := ← `((@$(mkCIdent name) $(parameters.map (mkIdent · : Name → Term))*)), label := .ofName (lastPart name), vars, payload, proofs }

/-- How many fields of a record one function reads or writes. Where a field cannot be read, those before it have to be
released, so the code of a function grows with the square of the number of its fields. The replica refuses a module
with a function that is too complex, for which 46 optional numbers were enough. So a record with more fields than this
is read and written in groups of them, each by a function of its own. That takes a little more time, which is why a
smaller record has no groups. -/
def groupSize := 16

namespace Constructor
variable (c : Constructor)

/-- The Lean type of a field, and its Candid type. -/
def lean (f : Field) : CommandElabM Term := do
  `(argument_type% $c.function $(Syntax.mkNumLit (toString f.index)))
def candid (f : Field) : CommandElabM Term := do
  `(IC.CandidType.type (α := $(← c.lean f)))

def recordType (fs : Array Field) : CommandElabM Term := do
  let fields ← fs.mapM fun f => do
    let type ← c.candid f
    let type ← if f.defaults.isEmpty then pure type else `(IC.Candid.Ty.parent [$f.defaults,*] $type)
    let type ← match f.default with
      | .none => pure type
      | .unknown => `(IC.Candid.Ty.withDefault (fun _ => none) $type)
      | .known value => `(IC.Candid.Ty.withDefault (fun _ => some (IC.CandidType.encode ($value : $(← c.lean f)) .empty)) $type)
    `(($(← quoteLabel f.label), $type))
  `(IC.Candid.Ty.record [$fields,*])

/-- The Candid type of the alternative's value, with the conditions on it. -/
def type : CommandElabM Term := do
  let type ← match c.payload with
    | .null => `(IC.CandidType.type (α := Unit))
    | .value f => c.candid f
    | .record fs => c.recordType fs
  c.proofs.foldrM (init := type) fun (_, _, key, shown) type => `(IC.Candid.Ty.where (fun _ => { key := $key, shown := $shown }) (fun _ => false) $type)

/-- The groups of `fs`, each with a name for its function. -/
def groups (what : String) (fs : Array Field) : Array (Ident × Array Field) := Id.run do
  let mut groups := #[]
  for start in [0:fs.size:groupSize] do
    groups := groups.push (mkIdent (.mkSimple s!"{what}_{lastPart c.name}_{groups.size}"), fs.extract start (start + groupSize))
  return groups

/-- Appends the alternative's value to `bs`. -/
def encode (bs : Term) : CommandElabM Term := do match c.payload with
  | .null => return bs
  | .value f => `(IC.CandidType.encode $f.var $bs)
  | .record fs => do
    let fs ← sortById c.name (·.label) fs
    let write (fs : Array Field) (bs : Term) : CommandElabM Term :=
      fs.foldlM (init := bs) fun bs f => `(IC.CandidType.encode $f.var $bs)
    if fs.size ≤ groupSize then return ← write fs bs
    let groups := c.groups "write" fs
    let written ← groups.foldlM (init := bs) fun bs (function, _) => `($function $bs)
    let bs := mkIdent (← liftCoreM (mkFreshUserName `bs))
    groups.foldrM (init := written) fun (function, fs) body => do
      `(let rec @[noinline] $function:ident ($bs : ByteArray) : ByteArray := $(← write fs bs); $body)

/-- The constructor, applied to its variables. If some are proofs it is an `Except String`:
the constructor if what they prove holds, and what does not otherwise. -/
def value : CommandElabM Term := do
  let value ← `($c.function $c.vars*)
  if c.proofs.isEmpty then return value
  c.proofs.foldrM (init := ← `(Except.ok $value)) fun (var, condition, _) rest =>
    `(if $var:ident : _ then $rest else Except.error $(quote s!"{condition} does not hold"))

/-- The decoder of the alternative's value. -/
def decode : CommandElabM Term := do
  let value ← c.value
  let decoder ← match c.payload with
    | .null => `(IC.Candid.Decoder.map (fun _ => $value) (IC.CandidType.decode (α := Unit)))
    | .value f => `(IC.Candid.Decoder.map (fun $f.var => $value) (IC.CandidType.decode (α := $(← c.lean f))))
    | .record fs => do
      let fs ← sortById c.name (·.label) fs
      let size := numeral fs.size
      let read (fs : Array Field) (value : Term) : CommandElabM Term := do
        fs.foldrM (init := ← `(IC.Candid.FieldDecoder.pure $value)) fun f rest => do
          `(IC.Candid.FieldDecoder.bind
              (IC.Candid.field $(← quoteLabel f.label) $(numeral f.label.fieldId.toNat) IC.CandidType.default? IC.CandidType.decode)
              fun ($f.var : $(← c.lean f)) => $rest)
      if fs.size ≤ groupSize then `(IC.Candid.record $size $(← read fs value)) else do
        -- A group gets the function that makes the value of its fields and those after them, and
        -- applies it to its own. If the value has proofs, the function that makes it at the end
        -- borrows the fields, so that it need not release them all wherever a proof does not hold.
        let groups := c.groups "read" fs
        let types ← fs.mapM fun f => do if c.proofs.isEmpty then c.lean f else `(@& $(← c.lean f))
        let fields ← groups.foldlM (init := ← `(IC.Candid.FieldDecoder.pure fun $[($(fs.map (·.var)) : $types)]* => $value))
          fun fields (function, _) => `(IC.Candid.FieldDecoder.bind $fields $function)
        let make := mkIdent (← liftCoreM (mkFreshUserName `make))
        groups.foldrM (init := ← `(IC.Candid.record $size $fields)) fun (function, fs) body => do
          let type ← fs.foldrM (init := ← `(β)) fun f type => do `($(← c.lean f) → $type)
          `(let rec @[noinline] $function:ident {β : Type} ($make : $type) (input : @& IC.Candid.Input)
                (sent : @& Array (_root_.Candid.FieldId × _root_.Candid.Slot)) (start stall : @& Nat) (next pos fuel : Nat) : IC.Candid.FieldResult β :=
              ($(← read fs (← `($make $(fs.map (·.var))*))) : IC.Candid.FieldDecoder β) input sent start stall next pos fuel; $body)
  if c.proofs.isEmpty then return decoder else `(IC.Candid.Decoder.filterMap id $decoder)

/-- Is the alternative without a value, and without something to check? -/
def isConstant : Bool := c.payload matches .null && c.proofs.isEmpty

end Constructor

/-- What to do for the id `id`: that of one of `arms`, which are in the order of their ids, or else `otherwise`. If there
are many, each comparison leaves out half of them. (The C compiler takes minutes for hundreds of cases in one another.) -/
partial def search (id : Ident) (arms : Array (_root_.Candid.FieldId × Term)) (otherwise : Term) : CommandElabM Term := do
  if arms.size ≤ 4 then
    return ← arms.foldrM (init := otherwise) fun (x, arm) rest => `(if $id == $(numeral x.toNat) then $arm else $rest)
  let half := arms.size / 2
  let (below, above) := (← search id (arms.extract 0 half) otherwise, ← search id (arms.extract half arms.size) otherwise)
  `(if $id < $(numeral arms[half]!.1.toNat) then $below else $above)

/-- The decoder of a variant whose alternatives `cs` are, in the order of their ids. Each that has a value gets a function
that reads it. If there were a decoder for each of them, from which one is chosen, all of them would have to be made and
released whenever a value is read. -/
def decodeVariant (lean : Term) (cs : Array Constructor) : CommandElabM Term := do
  let fresh (name : Name) : CommandElabM Ident := return mkIdent (← liftCoreM (mkFreshUserName name))
  let (id, arguments) := (← fresh `id, ← #[`input, `wire, `stall, `pos, `fuel].mapM fresh)
  let function (c : Constructor) : Ident := mkIdent (.mkSimple s!"alternative_{lastPart c.name}")
  let arms ← cs.mapM fun c => do
    let decoder ← if c.isConstant then `(IC.Candid.alternative $(← quoteLabel c.label) $(← c.value))
      else `(IC.Candid.alternativeWith $(function c))
    return (c.label.fieldId, ← `($decoder $arguments*))
  let decoder ← `(IC.Candid.variant fun $id $arguments* => $(← search id arms (← `(IC.Candid.noAlternative $id $arguments*))))
  (cs.filter (!·.isConstant)).foldrM (init := decoder) fun c rest => do
    `(let rec @[noinline] $(function c):ident (input : @& IC.Candid.Input) (wire : @& _root_.Candid.Slot) (stall pos fuel : Nat) :
          IC.Candid.Result $lean :=
        IC.Candid.Decoder.within $(← quoteLabel c.label) $(← c.decode) input wire stall pos fuel; $rest)

/-- One of the types that an instance is derived for. -/
structure Target where
  info : InductiveVal
  /-- The type, applied to its parameters. -/
  lean : Term
  /-- The body of its Candid type, and the functions of its instance. -/
  type : Term
  encode : Term
  decode : Term

def target (parameters : Array Name) (name : Name) : CommandElabM Target := do
  let info ← getConstInfoInduct name
  if info.numIndices > 0 then throwError "`{name}` is a family of types, which has no Candid type"
  let inType ← liftTermElabM <| forallTelescopeReducing info.type fun _ sort => isDefEq sort (mkSort 1)
  unless inType do throwError "`{name}` is not in `Type`, so it has no Candid type"
  let structured := Lean.isStructure (← getEnv) name
  let cs ← liftTermElabM <| info.ctors.toArray.mapM (constructor info.all parameters structured)
  let lean ← `(@$(mkCIdent name) $(parameters.map (mkIdent · : Name → Term))*)
  let bs := mkIdent (← liftCoreM (mkFreshUserName `bs))
  if structured then
    let some c := cs[0]? | throwError "unreachable: a structure has a constructor"
    return { info, lean, type := ← c.type, decode := ← c.decode
             encode := ← `(fun x $bs => match x with | $(mkCIdent c.name) $c.vars* => $(← c.encode bs)) }
  let sorted ← sortById name (·.label) cs
  let alternatives ← cs.mapM fun c => do `(($(← quoteLabel c.label), $(← c.type)))
  let encode ← if cs.isEmpty then `(nofun) else do
    -- A value starts with the place of its alternative among the sorted ones.
    let arms ← sorted.mapIdxM fun i c => do
      let start ← if i < 128 then `(ByteArray.push $bs $(numeral i)) else `(IC.Candid.pushNat $(numeral i) $bs)
      `(matchAltExpr| | $(mkCIdent c.name) $c.vars*, $bs => $(← c.encode start))
    `(fun $arms:matchAlt*)
  return { info, lean, encode, type := ← `(IC.Candid.Ty.variant [$alternatives,*]), decode := ← decodeVariant lean sorted }

/-- The Candid type of one that does not contain itself, and has parameters which are not types. -/
def alone (name : String) (arguments : List Ty) (values : Unit → String) (body : Unit → Ty) (source : String) : Ty :=
  .named name arguments (some (values, fun _ => [body ()])) body source

/-- The bodies of all types that are declared together, of which `α` is one. So the result of a function says which parameters they have. -/
abbrev Bodies (_α : Type) := List Ty

def mkInstances (names : Array Name) : CommandElabM Unit := do
  let some first := names[0]? | return
  let info ← getConstInfoInduct first
  -- The types of a `mutual` block have the same parameters.
  let parameters ← liftTermElabM <| Deriving.mkInductArgNames info
  let targets ← names.mapM (target parameters)
  let binders ← liftTermElabM <| binders [``IC.CandidType] info parameters
  -- An instance that is a `variable`, such as `[CandidType Amount]`, becomes a parameter of the new one if that uses it. Only Lean knows which ones it
  -- uses. So if there are any, the bodies of the types are elaborated here once more, to see whether they do. One that they do not use, such as `[Monad m]`,
  -- must not count, since it would make the texts of all types that are declared there longer (`Ty.key`).
  let usesVariables ← runTermElabM fun xs => do
    unless ← xs.anyM fun x => return (← isClass? (← inferType x)).isSome do return false
    let bodies ← targets.foldrM (init := ← `(([$(targets.map (·.type)),*] : List IC.Candid.Ty))) fun t bodies =>
      `(letI : IC.CandidType $t.lean := default; $bodies)
    -- If there is an error in it, the instance will say so.
    try withoutModifyingState <| withoutErrToSorry <| elabBinders binders fun _ => do
      let bodies ← elabTermAndSynthesize bodies none
      return xs.any (bodies.containsFVar ·.fvarId!)
    catch _ => return true
  let (arguments, values?) ← liftTermElabM <| forallTelescopeReducing info.type fun xs _ => withInstances xs do
    let types ← (xs.zip parameters).filterMapM fun (x, name) => do return if ← isDefEq (← inferType x) (mkSort 1) then some name else none
    let values : Array Term := (← parameterValues xs parameters).map (·.exact)
    -- The program can choose an instance such as `[Inhabited α]`, which has no text. (One of `CandidType` is in the arguments.)
    let hasOthers ← xs.anyM fun x => do
      let type ← inferType x
      return (← x.fvarId!.getBinderInfo).isInstImplicit && !(type.isAppOf ``IC.CandidType && type.appArg!.isFVar)
    let text ← `(String.intercalate ", " [$values,*])
    return (types, if values.isEmpty && !hasOthers && !usesVariables then none else some text)
  let arguments : Term ← `([$[IC.CandidType.type (α := $(arguments.map mkIdent))],*])
  let name (t : Target) : Term := quote t.info.name.toString
  unless names.size > 1 || info.isRec || info.isNested do
    -- The compiler sees into an instance. If these were not functions of their own, it would put the code for a type into
    -- that for each type around it, once for each time that it occurs there, and so on.
    let (typeOf, encode, decode) := (mkIdent `candidType, mkIdent `candidEncode, mkIdent `candidDecode)
    for t in targets do
      elabCommand (← `(instance $binders:bracketedBinder* : IC.CandidType $t.lean where
          type := $typeOf
          encode := $encode
          decode := $decode
        where
          @[reducible, noinline] $typeOf:ident : IC.Candid.Ty := $(← match values? with
            | none => `(IC.Candid.Ty.named $(name t) $arguments none (fun _ => $t.type) declaration_name%)
            | some values => `(IC.Candid.Derive.alone $(name t) $arguments (fun _ => $values) (fun _ => $t.type) declaration_name%))
          @[noinline] $encode:ident (x : @& $t.lean) (bs : ByteArray) : ByteArray :=
            ($t.encode : $t.lean → ByteArray → ByteArray) x bs
          @[noinline] $decode:ident (input : @& IC.Candid.Input) (wire : @& _root_.Candid.Slot) (stall pos fuel : Nat) :
              IC.Candid.Result $t.lean :=
            ($t.decode : IC.Candid.Decoder $t.lean) input wire stall pos fuel))
    return
  -- Functions that call each other. The instances that their bodies need are those that they
  -- are the parts of, so each body makes them again. Lean takes `A.candidType` for the last of them
  -- whose name ends like this, so if there are types `A` and `A.A`, the longer names come first.
  -- They are private, since two modules can derive instances for the same type of a third one.
  let nameOf (t : Target) : Name := privateToUserName t.info.name
  let isEnd (a b : Target) := a.info.name != b.info.name && (nameOf a).isSuffixOf (nameOf b)
  let targets := if !targets.any (fun a => targets.any (isEnd a)) then targets else
    (targets.toList.mergeSort fun a b => a.info.name.getNumParts ≥ b.info.name.getNumParts).toArray
  let part (t : Target) (name : String) : Ident := mkIdent (nameOf t ++ .mkSimple name)
  let root (t : Target) (name : String) : Ident := mkIdent (`_root_ ++ nameOf t ++ .mkSimple name)
  let within (body : Term) : CommandElabM Term := targets.foldrM (init := body) fun t body =>
    `(letI : IC.CandidType $t.lean := $(part t "candidType") (); $body)
  let mut functions := #[]
  let mut values ← `(none)
  if let (some text, some t) := (values?, targets[0]?) then
    -- All of the types have the same bodies, so these are a function too. Otherwise Lean would elaborate all of them again for each type.
    let bodies ← targets.foldrM (init := ← `([$(targets.map (·.type)),*])) fun t bodies =>
      `(letI : IC.CandidType $t.lean := { $(part t "candidType") () with type := IC.Candid.Ty.named $(name t) [] none fun _ => default }; $bodies)
    functions := functions.push (← `(command| private partial def $(root t "candidBodies"):ident $binders:bracketedBinder* (_ : Unit) :
      IC.Candid.Derive.Bodies $t.lean := $bodies))
    values ← `(some (fun _ => $text, ($(part t "candidBodies") : Unit → IC.Candid.Derive.Bodies $t.lean)))
  for t in targets do
    functions := functions
      |>.push (← `(command| private partial def $(root t "candidEncode"):ident $binders:bracketedBinder*
            (x : @& $t.lean) (bs : ByteArray) : ByteArray :=
          $(← within (← `(($t.encode : $t.lean → ByteArray → ByteArray) x bs)))))
      |>.push (← `(command| private partial def $(root t "candidDecode"):ident $binders:bracketedBinder*
            (input : @& IC.Candid.Input) (wire : @& _root_.Candid.Slot) (stall pos fuel : Nat) : IC.Candid.Result $t.lean :=
          $(← within (← `(($t.decode : IC.Candid.Decoder $t.lean) input wire stall pos fuel)))))
      |>.push (← `(command| private partial def $(root t "candidType"):ident $binders:bracketedBinder* (_ : Unit) : IC.CandidType $t.lean where
          type := IC.Candid.Ty.named $(name t) $arguments $values (fun _ => $(← within t.type)) declaration_name%
          encode := $(part t "candidEncode")
          decode := $(part t "candidDecode")))
  elabCommand (← `(set_option warn.classDefReducibility false in mutual $functions:command* end))
  for t in targets do
    elabCommand (← `(instance $binders:bracketedBinder* : IC.CandidType $t.lean := $(root t "candidType") ()))

initialize registerDerivingHandler ``IC.CandidType fun names => do
  -- `deriving instance CandidType for A, B` can be for types of several `mutual` blocks.
  let mut rest := names
  while h : 0 < rest.size do
    let mut together := (← getConstInfoInduct rest[0]).all
    -- Those that the types of a block mention come first, also if they do so through an abbreviation, or are the type of a constant that they
    -- mention: the text of a condition can have its value.
    for _ in rest do
      let used ← together.flatMapM fun type => do
        (← getConstInfoInduct type).ctors.flatMapM fun c => liftTermElabM do
          let mentioned (name : Name) : TermElabM (List Name) := do
            let unfolded ← Meta.transform (← getConstInfo name).type (pre := fun e => return .continue (← whnfR e))
            return unfolded.getUsedConstants.toList
          let constants ← mentioned c
          return constants ++ (← constants.flatMapM mentioned)
      if let some other := rest.find? fun name => used.contains name && !together.contains name then
        together := (← getConstInfoInduct other).all
    mkInstances (rest.filter together.contains)
    rest := rest.filter (!together.contains ·)
  return true

end IC.Candid.Derive

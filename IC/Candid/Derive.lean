import Lean.Elab.Deriving.Basic
import Lean.Elab.Deriving.Util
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
-/

namespace IC.Candid.Derive

open Lean Elab Meta Command Term Parser.Term

/-- `argument_type% f i` is the type of `f`'s argument number `i`, counted from 0. -/
syntax (name := argumentType) "argument_type% " term:max num : term

@[term_elab argumentType] def elabArgumentType : TermElab := fun stx _ => do
  let i := stx[2].isNatLit?.getD 0
  let type ← inferType (← elabTermAndSynthesize stx[1] none)
  forallBoundedTelescope type (some (i + 1)) fun xs _ => do
    let some x := xs[i]? | throwError "there is no argument {i}"
    inferType x

/-- A field of a record: an argument of a constructor that is not a proof. -/
structure Field where
  /-- Its place among the constructor's arguments. -/
  index : Nat
  label : Label
  var : Ident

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
  /-- The arguments that are proofs, with what they prove. -/
  proofs : Array (Ident × String)

def lastPart (n : Name) : String := match n with
  | .str _ s => s
  | n => n.toString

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

/-- Looks at the arguments of a constructor. -/
def constructor (siblings : List Name) (parameters : Array Name) (isStructure : Bool) (name : Name) : TermElabM Constructor := do
  let info ← getConstInfoCtor name
  forallTelescopeReducing info.type fun xs _ => do
    let arguments := xs[info.numParams...*].toArray
    let mut vars := #[]
    let mut fields : Array Field := #[]
    let mut anonymous := #[]
    let mut proofs := #[]
    for x in arguments, i in [0:arguments.size] do
      let decl ← x.fvarId!.getDecl
      let shown := decl.userName.eraseMacroScopes
      let var := mkIdent (← mkFreshUserName (.mkSimple s!"x{i}"))
      vars := vars.push var
      if ← isProp decl.type then
        proofs := proofs.push (var, toString (← ppExpr decl.type))
      else
        if !decl.binderInfo.isExplicit then throwError "`{name}`: the argument `{shown}` is implicit, so a message cannot have it"
        if ← isType x then throwError "`{name}`: the argument `{shown}` is a type, so a message cannot have it"
        if decl.type.hasAnyFVar fun f => arguments.any (·.fvarId! == f) then
          throwError "`{name}`: the type of `{shown}` depends on another argument, which a Candid type cannot"
        -- The generated code would fail too, with less to say. (An instance for a parameter, or
        -- for one of the types that are being derived, does not exist yet.)
        let pending := decl.type.hasFVar || decl.type.getUsedConstants.any siblings.contains
        if !pending && (← synthInstance? (← mkAppM ``IC.CandidType #[decl.type])).isNone then
              throwError "`{name}`: `{shown}` has the type{indentExpr decl.type}\nwhich has no Candid type. `deriving CandidType` or `CandidType.via` gives it one"
        fields := fields.push { index := i, label := .ofName (lastPart shown), var }
        anonymous := anonymous.push (decl.userName.hasMacroScopes || decl.userName.isAnonymous)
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
  let fields ← fs.mapM fun f => do `(($(← quoteLabel f.label), $(← c.candid f)))
  `(IC.Candid.Ty.record [$fields,*])

/-- The Candid type of the alternative's value. -/
def type : CommandElabM Term := match c.payload with
  | .null => `(IC.CandidType.type (α := Unit))
  | .value f => c.candid f
  | .record fs => c.recordType fs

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
  c.proofs.foldrM (init := ← `(Except.ok $value)) fun (var, shown) rest =>
    `(if $var:ident : _ then $rest else Except.error $(quote s!"{shown} does not hold"))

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

def mkInstances (names : Array Name) : CommandElabM Unit := do
  let some first := names[0]? | return
  let info ← getConstInfoInduct first
  -- The types of a `mutual` block have the same parameters.
  let parameters ← liftTermElabM <| Deriving.mkInductArgNames info
  let targets ← names.mapM (target parameters)
  let binders : TSyntaxArray ``bracketedBinder := ((← liftTermElabM <| Deriving.mkImplicitBinders parameters)
    ++ (← liftTermElabM <| Deriving.mkInstImplicitBinders ``IC.CandidType info parameters)).map (⟨·⟩)
  let types ← liftTermElabM <| forallTelescopeReducing info.type fun xs _ =>
    (xs.zip parameters).filterMapM fun (x, name) => do return if (← inferType x).isSort then some name else none
  let arguments : Term ← `([$[IC.CandidType.type (α := $(types.map mkIdent))],*])
  let name (t : Target) : Term := quote t.info.name.toString
  -- `Callback .query` and `Callback .update` have the same name and `arguments`. So if a parameter is not a type, a text of what
  -- is in the types tells them apart. Where one of these types is in there again, the text has only its name.
  let contents ← if types.size == parameters.size then `(none) else do
    let text ← targets.foldrM (init := ← `(String.join [$[IC.Candid.Ty.key $(targets.map (·.type))],*])) fun t text =>
      `(letI : IC.CandidType $t.lean := { (default : IC.CandidType $t.lean) with type := IC.Candid.Ty.named $(name t) [] fun _ => default }; $text)
    `(some fun _ => $text)
  let named (t : Target) (type : Term) : CommandElabM Term := `(IC.Candid.Ty.named $(name t) $arguments (fun _ => $type) $contents)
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
          @[reducible, noinline] $typeOf:ident : IC.Candid.Ty := $(← named t t.type)
          @[noinline] $encode:ident (x : @& $t.lean) (bs : ByteArray) : ByteArray :=
            ($t.encode : $t.lean → ByteArray → ByteArray) x bs
          @[noinline] $decode:ident (input : @& IC.Candid.Input) (wire : @& _root_.Candid.Slot) (stall pos fuel : Nat) :
              IC.Candid.Result $t.lean :=
            ($t.decode : IC.Candid.Decoder $t.lean) input wire stall pos fuel))
    return
  -- Functions that call each other. The instances that their bodies need are those that they
  -- are the parts of, so each body makes them again. Lean takes `A.candidType` for the last of them
  -- whose name ends like this, so if there are types `A` and `A.A`, the longer names come first.
  let isEnd (a b : Target) := a.info.name != b.info.name && a.info.name.isSuffixOf b.info.name
  let targets := if !targets.any (fun a => targets.any (isEnd a)) then targets else
    (targets.toList.mergeSort fun a b => a.info.name.getNumParts ≥ b.info.name.getNumParts).toArray
  let part (t : Target) (name : String) : Ident := mkIdent (t.info.name ++ .mkSimple name)
  let root (t : Target) (name : String) : Ident := mkIdent (`_root_ ++ t.info.name ++ .mkSimple name)
  let within (body : Term) : CommandElabM Term := targets.foldrM (init := body) fun t body =>
    `(letI : IC.CandidType $t.lean := $(part t "candidType") (); $body)
  let mut functions := #[]
  for t in targets do
    functions := functions
      |>.push (← `(command| partial def $(root t "candidEncode"):ident $binders:bracketedBinder*
            (x : @& $t.lean) (bs : ByteArray) : ByteArray :=
          $(← within (← `(($t.encode : $t.lean → ByteArray → ByteArray) x bs)))))
      |>.push (← `(command| partial def $(root t "candidDecode"):ident $binders:bracketedBinder*
            (input : @& IC.Candid.Input) (wire : @& _root_.Candid.Slot) (stall pos fuel : Nat) : IC.Candid.Result $t.lean :=
          $(← within (← `(($t.decode : IC.Candid.Decoder $t.lean) input wire stall pos fuel)))))
      |>.push (← `(command| partial def $(root t "candidType"):ident $binders:bracketedBinder* (_ : Unit) : IC.CandidType $t.lean where
          type := $(← named t (← within t.type))
          encode := $(part t "candidEncode")
          decode := $(part t "candidDecode")))
  elabCommand (← `(set_option warn.classDefReducibility false in mutual $functions:command* end))
  for t in targets do
    elabCommand (← `(instance $binders:bracketedBinder* : IC.CandidType $t.lean := $(root t "candidType") ()))

initialize registerDerivingHandler ``IC.CandidType fun names => do
  mkInstances names
  return true

end IC.Candid.Derive

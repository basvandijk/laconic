/-!
The names that Lean and this library have for something of their own, so that no interface can have them in the
code of `lake exe ic import`. They are written out here so that the program does not contain all of Lean.
`tests/Tests/Import/Taken.lean` compares them with what there is.
-/

namespace IC.Import

/-- The names outside of all namespaces that begin with a capital letter, as those of interfaces do. -/
def takenByLean : List String :=
  ["Acc", "Add", "Alternative", "And", "AndOp", "AndThen", "Append", "Applicative", "Array", "BEq", "BaseIO",
   "Bind", "BitVec", "Bool", "BreakT", "ByteArray", "ByteSlice", "Char", "Coe", "CoeDep", "CoeFun", "CoeHTC",
   "CoeHTCT", "CoeHead", "CoeOTC", "CoeOut", "CoeSort", "CoeT", "CoeTC", "CoeTail", "Complement", "ContinueT",
   "Decidable", "DecidableEq", "DecidableLE", "DecidableLT", "DecidablePred", "DecidableRel", "Div",
   "DoResultBC", "DoResultPR", "DoResultPRBC", "DoResultSBC", "Dvd", "Dyadic", "Dynamic", "EIO", "EST",
   "EStateM", "EarlyReturnT", "Empty", "EmptyCollection", "Eq", "EquivBEq", "Equivalence", "Erased", "Except",
   "ExceptCpsT", "ExceptT", "Exists", "False", "Fin", "Float", "Float32", "FloatArray", "ForIn", "ForIn'",
   "ForInStep", "ForM", "Functor", "GetElem", "GetElem?", "HAdd", "HAnd", "HAndThen", "HAppend", "HDiv", "HEq",
   "HMod", "HMul", "HOr", "HOrElse", "HPow", "HSMul", "HShiftLeft", "HShiftRight", "HSub", "HXor", "HasEquiv",
   "HasSSubset", "HasSubset", "Hashable", "HomogeneousPow", "IO", "ISize", "Id", "Iff", "Inhabited", "Insert",
   "Int", "Int16", "Int32", "Int64", "Int8", "IntCast", "Inter", "Inv", "InvImage", "LE", "LT",
   "LawfulApplicative", "LawfulBEq", "LawfulFunctor", "LawfulGetElem", "LawfulHashable", "LawfulMonad",
   "LawfulMonadAttach", "LawfulMonadLift", "LawfulMonadLiftT", "LawfulSingleton", "LeanServerTestRefsTest0",
   "List", "ListSlice", "MProd", "Max", "Membership", "Min", "Mod", "Monad", "MonadAttach", "MonadControl",
   "MonadControlT", "MonadEval", "MonadEvalT", "MonadExcept", "MonadExceptOf", "MonadFinally", "MonadFunctor",
   "MonadFunctorT", "MonadLift", "MonadLiftT", "MonadReader", "MonadReaderOf", "MonadShareCommon",
   "MonadState", "MonadStateOf", "MonadWithReader", "MonadWithReaderOf", "Mul", "Nat", "NatCast", "NatPow",
   "Ne", "NeZero", "Neg", "NonScalar", "Nonempty", "NonemptyType", "Not", "OfNat", "OfScientific", "One",
   "Option", "OptionT", "Or", "OrElse", "OrOp", "Ord", "Ordering", "PEmpty", "PLift", "PNonScalar", "PProd",
   "PSigma", "PSum", "PULift", "PUnit", "PartialEquivBEq", "Pow", "Prod", "Pure", "Quot", "Quotient",
   "RandomGen", "Rat", "ReaderM", "ReaderT", "ReflBEq", "Repr", "ReprAtom", "ReprTuple", "SDiff", "SMul",
   "SSuperset", "ST", "STWorld", "Sep", "Seq", "SeqLeft", "SeqRight", "Setoid", "ShareCommonM", "ShareCommonT",
   "ShiftLeft", "ShiftRight", "Sigma", "Singleton", "SizeOf", "Squash", "StateCpsT", "StateM", "StateRefT'",
   "StateT", "StdGen", "Stream", "String", "Sub", "Subarray", "SubarrayIterator", "Subrelation",
   "Subsingleton", "Substring", "Subtype", "Sum", "Superset", "Task", "Thunk", "ToBool", "ToStream",
   "ToString", "Trans", "True", "TypeName", "TypeNameData", "UInt16", "UInt32", "UInt64", "UInt8", "ULift",
   "USize", "Union", "Unit", "Vector", "Void", "WeaklyLawfulMonadAttach", "WellFounded", "WellFoundedRelation",
   "XorOp", "Zero"]

/-- The types of this library that have no parameters. The code has `open IC`, so Lean would not know which of the two
`self : Timer` means. -/
def takenByLibrary : List String :=
  ["CallError", "CanisterStatus", "Context", "Digest", "Duration", "Error", "HashTree", "MethodKind",
   "Persistent", "Principal", "Region", "Reserved", "Task", "Time", "Timer", "Wait"]

end IC.Import

/-
Two modules that have given the same type of a third one an instance can be imported together, if they are in namespaces of their own.
-/
import Tests.StableAccepted
import Tests.StableRejected

example : IC.CandidType (Tests.StableImported.Options × Tests.StableImported.Folder) := inferInstance

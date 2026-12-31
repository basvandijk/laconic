/-
`import_candid` for the interface of ledgers with the standard ICRC-3, and values of its types. A `Value`
can have records that have a `Value`, and an answer can name methods that give more such answers.
-/
import Tests.Candid
import Tests.Import

namespace Tests.Import

check_import Icrc3 "../did/icrc3.did"

open IC Icrc3

private def block : Value := .Map #[
  ⟨"phash", .Blob ⟨#[0, 255]⟩⟩,
  ⟨"ts", .Nat (10 ^ 30)⟩,
  ⟨"tx", .Map #[⟨"op", .Text "mint"⟩, ⟨"change", .Int (-5)⟩, ⟨"to", .Array #[.Blob .empty, .Array #[], .Map #[]]⟩]⟩]

private def answer : GetBlocksResult where
  log_length := 8
  blocks := #[⟨7, block⟩]
  archived_blocks := #[⟨#[⟨0, 7⟩], ⟨default, "get_blocks"⟩⟩]

#guard (decodeCandid GetBlocksResult (encodeCandid answer)).toOption == some answer
#guard answer != { answer with blocks := #[⟨7, .Map #[]⟩] }
#guard (default : Value.MapValue) == ⟨"", .Blob .empty⟩

-- Random values, against the specification.
run_cmd discard <| Tests.Candid.differential 1 200 #[Tests.Candid.subject "Value" Value, Tests.Candid.subject "GetBlocksResult" GetBlocksResult]

end Tests.Import

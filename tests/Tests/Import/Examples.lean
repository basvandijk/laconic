/-
`import_candid` for DFINITY's own examples, which are in the package with the reference
implementation, and for an example of our own with everything that is difficult.
-/
import Tests.Import

namespace Tests.Import

check_example Tricky "../did/tricky.did" 4
-- What is left out of these are types like `type o = opt o`, services that refer to themselves, and
-- methods with names that Lean cannot have.
check_example Actor "../../../.lake/packages/candid/rust/candid_parser/tests/assets/actor.did" 2
check_example Class "../../../.lake/packages/candid/rust/candid_parser/tests/assets/class.did"
check_example Comment "../../../.lake/packages/candid/rust/candid_parser/tests/assets/comment.did"
check_example Cyclic "../../../.lake/packages/candid/rust/candid_parser/tests/assets/cyclic.did" 7
check_example Nothing "../../../.lake/packages/candid/rust/candid_parser/tests/assets/empty.did"
check_example Escape "../../../.lake/packages/candid/rust/candid_parser/tests/assets/escape.did" 1
check_example Example "../../../.lake/packages/candid/rust/candid_parser/tests/assets/example.did" 6
check_example Floats "../../../.lake/packages/candid/rust/candid_parser/tests/assets/float.did"
check_example Inline "../../../.lake/packages/candid/rust/candid_parser/tests/assets/inline_methods.did"
check_example Keyword "../../../.lake/packages/candid/rust/candid_parser/tests/assets/keyword.did" 6
check_example Malicious "../../../.lake/packages/candid/rust/candid_parser/tests/assets/malicious_doc.did"
check_example OldManagement "../../../.lake/packages/candid/rust/candid_parser/tests/assets/management.did"
check_example Recursion "../../../.lake/packages/candid/rust/candid_parser/tests/assets/recursion.did" 6
check_example RecursiveClass "../../../.lake/packages/candid/rust/candid_parser/tests/assets/recursive_class.did" 2
check_example Service "../../../.lake/packages/candid/rust/candid_parser/tests/assets/service.did" 7
check_example MethodEscape "../../../.lake/packages/candid/rust/candid_parser/tests/assets/service_method_escape.did"
check_example Unicode "../../../.lake/packages/candid/rust/candid_parser/tests/assets/unicode.did" 1
check_example Imported "../../../.lake/packages/candid/rust/candid_parser/tests/assets/import/a.did"

end Tests.Import

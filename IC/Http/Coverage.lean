import IC.Sha256
import IC.Http.Message
import IC.Candid.Encode

/-!
What a proof of a page covers, and the hashes that stand for a request and a response in it.

Here a proof covers all of the response: the status, all headers and the body. Of the request it covers the method, the body, and the parameters behind the
`?` that the page has. The [specification of HTTP gateways](https://docs.internetcomputer.org/references/http-gateway-protocol-spec) describes the hashes.
-/

namespace IC.Http.Internal

/-- What a page depends on besides its path: the names of its parameters behind the `?`. -/
structure Coverage where
  parameters : List String := []

namespace Coverage

/-- The header that says what a proof covers. -/
def header : String := "IC-CertificateExpression"

/-- Its value. -/
def expression (c : Coverage) : String :=
  let names := ",".intercalate (c.parameters.map fun name => s!"\"{name}\"")
  "default_certification(ValidationArgs{certification:Certification{request_certification:RequestCertification{certified_request_headers:[],\
    certified_query_parameters:[" ++ names ++ "]},response_certification:ResponseCertification{response_header_exclusions:ResponseHeaderList{headers:[]}}}})"

private def hashOf (fields : List (String × ByteArray)) (body : ByteArray) : Digest :=
  let hashes := fields.map fun (name, value) => sha256 name.toUTF8 ++ sha256 value
  let sorted := hashes.mergeSort fun a b => (compare a b).isLE
  .of (sha256 (sorted.foldl (· ++ ·) .empty) ++ sha256 body)

/-- What the hash tree has for a response that `Reply.of` sends, with this expression. -/
def response (expression : String) (r : Response) : Digest :=
  let fields := (r.headers.toList.filter (!isOfProof ·.1)).map fun (name, value) => (name.toLower, value.toUTF8)
  hashOf ((":ic-cert-status", Candid.pushNat r.status.toNat .empty) :: (header.toLower, expression.toUTF8) :: fields) r.body

/-- The part of a query string that counts, as it stands in the address. -/
def queryText (c : Coverage) (query : String) : String :=
  "&".intercalate ((query.splitToList (· == '&')).filter fun field =>
    c.parameters.any fun name => name.toLower == ((field.splitToList (· == '=')).headD "").toLower)

/-- What the hash tree has for a request. `queryText` is the part of the query string that counts. -/
def request (method queryText : String) (body : ByteArray := .empty) : Digest :=
  hashOf ((":ic-cert-method", method.toUTF8) :: if queryText.isEmpty then [] else [(":ic-cert-query", queryText.toUTF8)]) body

end Coverage
end IC.Http.Internal

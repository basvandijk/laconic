/-
HTTP requests of canisters, and answers that a real server would not give.
-/
import IC.Test
open IC.Test

import_canister Till from Till

/-- ✗ `fetch` trapped, called by the anonymous user: …Replicas had different responses. (Each gets another `date`, as from a real server:
`transform` has to leave out what differs.) -/
test "a response that differs from node to node" do
  let till ← deploy Till
  let page ← submit (till.fetch "https://example.com/")
  (← outcall).answer "hello"
  check (← page.result) == 200

/-- ✓ Note: Till has trapped, and the test has not seen it: …Replicas had different responses. (Each gets another `date`, as from a real server:
`transform` has to leave out what differs.) -/
test "the same for a timer" do
  let till ← deploy Till
  till.fetchSoon "https://example.com/"
  wait (seconds 1)
  (← outcall).answer "hello"
  check (← till.get) == 0

/-- ✗ request.answer "hello again" (headers := #[("date", "today")])
the canister does not wait for an answer to GET https://example.com/ any more. Either it has one, or the request has timed out -/
test "a request that is answered twice" do
  let till ← deploy Till
  let page ← submit (till.fetch "https://example.com/")
  let request ← outcall
  request.answer "hello" (headers := #[("date", "today")])
  request.answer "hello again" (headers := #[("date", "today")])
  check (← page.result) == 200

/-- ✗ request.answer "hello"
the canister does not wait for an answer to GET https://example.com/ any more. Either it has one, or the request has timed out, which it does after
a minute by the instance's clock -/
test "a request that is answered after two minutes" do
  let till ← deploy Till
  let page ← submit (till.fetch "https://example.com/")
  let request ← outcall
  advanceTime (minutes 2)
  request.answer "hello"
  check (← page.result) == 200

/-- ✗ `fetch` trapped, called by the anonymous user: the call was rejected (SYS_FATAL): Http body exceeds size limit of 1000 bytes. -/
test "a response that is larger than the canister allows" do
  let till ← deploy Till
  let page ← submit (till.fetch "https://example.com/")
  (← outcall).answer ("".pushn 'x' 1000) (headers := #[("date", "today")])
  check (← page.result) == 200

/-- ✗ no canister has made an HTTP request in 20 rounds -/
test "no request" do
  let _ ← deploy Till
  (← outcall).answer "hello"

/-- ✗ no canister has made an HTTP request to https://example.org/, but there are those to [https://example.com/] -/
test "a request to another address" do
  let till ← deploy Till
  let _ ← submit (till.fetch "https://example.com/")
  (← outcall "https://example.org/").answer "hello"

/-- ✗ check (← till.fetch "https://example.com/") == 200
`fetch` has given no answer after 100 rounds
nobody has answered these requests of canisters, which the test can do with `outcall`, after `submit`:
GET https://example.com/ -/
test "a test that waits for the canister, which waits for the test" do
  let till ← deploy Till
  check (← till.fetch "https://example.com/") == 200

/-- ✗ let result ← attempt (till.fetch "https://example.com/")
`fetch` has given no answer after 100 rounds -/
test "an attempt that has no result" do
  let till ← deploy Till
  let result ← attempt (till.fetch "https://example.com/")
  check result matches .error _

/-- ✗ let page ← browser.get "/"
a browser gets no answer if the clock is ahead of that outside -/
test "a browser, and then a day" do
  let till ← deploy Till
  let browser ← browse till
  wait (days 1)
  let page ← browser.get "/"
  check page.status == 200

/-- ✗ check page.status == 200
left: 503
right: 200
the last page had the status 503: Error from Canister Till: Canister has no query method 'http_request' -/
test "a browser, and a canister without pages" do
  let till ← deploy Till
  let browser ← browse till
  let page ← browser.get "/"
  check page.status == 200

/-- ✗ check (← browser.get "/").text.contains "welcome"
the answer: status 503: Error from Canister Till: Canister has no query method 'http_request' -/
test "a page without this text" do
  let till ← deploy Till
  let browser ← browse till
  check (← browser.get "/").text.contains "welcome"

/-- ✗ this request needs a response for each of its 13 nodes -/
test "a response for three of thirteen nodes" do
  let till ← deploy Till
  let _ ← submit (till.fetch "https://example.com/")
  (← outcall).answerEach (nodes := some 3) fun _ => "hello"

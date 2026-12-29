/-
Both sides of the web: the servers that canisters ask, and the browsers that ask canisters.
-/
import IC.Test
open IC IC.Test

import_canister Clock from Timers
import_canister Sys from System
import_canister Proxy from Management

test "each node gets another date from a web server, so a canister without `transform` fails" do
  let c ← deploy Proxy
  let call ← submit (c.request { url := "https://example.com/", method := .get, headers := #[] } 60)
  (← outcall).answer "x"
  let (response, _) ← call.result
  let .error reason := response | fail "the nodes agree"
  check reason.contains "Replicas had different responses"
  -- If the test says the date, all of them get that.
  let call ← submit (c.request { url := "https://example.com/", method := .get, headers := #[] } 60)
  (← outcall).answer "x" (status := 404) (headers := #[("Date", "today")])
  let (.ok response, _) ← call.result | fail "the nodes do not agree"
  check response.status == 404

test "nodes that get different prices" do
  let c ← deploy Proxy
  for (price, result) in [(fun _ => "12.50", ".ok 200"), (fun node => if node < 5 then "12.50" else "12.51", "Replicas had different responses")] do
    let call ← submit (c.fetch "https://example.com/")
    (← outcall).answerEach (fun node => price node)
    -- `fetch` leaves out the headers, and so the `date`, which this adds too.
    if result == ".ok 200" then check String.fromUTF8? (← call.result).body == some "12.50!" else expectReject result call.result
  let call ← submit (c.request { url := "https://example.com/", method := .get, headers := #[] } 60)
  (← outcall).answerEach fun _ => "12.50"
  check (← call.result).1 matches .error _

test "a web server that cannot be reached" do
  let c ← deploy Proxy
  let call ← submit (c.fetch "https://example.com/")
  (← outcall).reject "connection refused"
  expectReject "SYS_TRANSIENT…connection refused" call.result

test "a canister goes on as soon as its request has an answer" do
  let c ← deploy Proxy
  let call ← submit (c.fetch "https://example.com/")
  (← outcall).answer "x"
  check (← c.getAnswers) == 1
  check String.fromUTF8? (← call.result).body == some "x!"

test "requests in any order" do
  let c ← deploy Proxy
  let calls ← #["1", "2", "3"].mapM fun path => submit (c.fetch s!"https://example.com/{path}")
  for path in ["2", "1", "3"] do (← outcall s!"https://example.com/{path}").answer s!"answer {path}"
  check (← calls.mapM fun call => return String.fromUTF8? (← call.result).body) == #["answer 1!", "answer 2!", "answer 3!"]

test "a request waits for a minute" do
  let c ← deploy Proxy
  for rounds in [0, 10] do
    let call ← submit (c.fetch "https://example.com/")
    let request ← outcall
    advanceTime (seconds 59)
    tick rounds
    request.answer "x"
    check String.fromUTF8? (← call.result).body == some "x!"

test "a request that times out" do
  let c ← deploy Proxy
  let call ← submit (c.fetch "https://example.com/")
  let request ← outcall
  advanceTime (hours 2)
  expectFailure "or the request has timed out" (request.answer "x")
  expectReject "Canister http request timed out" call.result
  check (← c.getAnswers) == 0

test "a request for which each node gives its own response" do
  let c ← deploy Proxy
  let replication := { total_requests := 10, min_responses := 3, max_responses := 7 }
  let ask := submit (c.flexible { url := "https://example.com/", method := .get, headers := #[], replication := some replication })
  let all ← ask
  let request ← outcall
  check request.replication matches .flexible 10 3 7
  request.answer "x"
  let .ok responses := ← all.result | fail "there are enough responses"
  check responses.all fun response => response.body == "x".toUTF8
  let three ← ask
  (← outcall).answerEach (nodes := some 3) fun node => if node == 1 then "b" else "a"
  let .ok responses := ← three.result | fail "three are enough"
  check sorted (responses.filterMap fun response => String.fromUTF8? response.body) == #["a", "a", "b"]
  let none ← ask
  (← outcall).reject "connection refused"
  expectFailure "connection refused" none.result

test "a request from a subnet that PocketIC has added" do
  -- Ids of mainnet's subnet for finance, which has 34 nodes.
  let c ← deploy Proxy (id := principal! "mxzaz-hqaaa-aaaar-qaada-cai")
  let call ← submit (c.fetch "https://example.com/")
  (← outcall).answer "x"
  check String.fromUTF8? (← call.result).body == some "x!"
  let call ← submit (c.fetch "https://example.com/")
  (← outcall).reject
  expectReject "the server cannot be reached" call.result

test "what a browser sends, and what it gets" do
  let browser ← browse (← deploy Sys ("x", none))
  let page ← browser.get "/a?b=c"
  check page.status == 404
  check page.text == "GET /a?b=c none (some )"
  check page.header? "X-Seen" == some "yes"
  check (← browser.post "/" "{}").text == "POST / (some application/json) (some {})"
  check (← browser.post "/" "a=b" (contentType := "text/plain")).text == "POST / (some text/plain) (some a=b)"

test "browsers of two canisters, while the test is still the web server" do
  let (one, other) := (← deploy Proxy, ← deploy Clock)
  -- This moves the clock, by years.
  let early ← submit (other.many 3)
  let (first, second) := (← browse one, ← browse other)
  early.result
  let call ← submit (one.fetch "https://127.0.0.1:9/")
  -- Neither has a web page.
  for browser in [first, second, first] do check (← browser.get "/").text.contains "http_request"
  IO.sleep 2500
  let request ← outcall
  request.answer "x"
  check String.fromUTF8? (← call.result).body == some "x!"
  wait (days 1)
  expectFailure "ahead of that outside" (first.get "/")

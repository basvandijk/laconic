/-
Pages that come with a proof: a visitor gets them from one node, without an update call, and the gateway checks the proof.
-/
import IC.Http.Sound
import IC.Test
import IC.Test.Certified
import Tests.Random
open IC IC.Test
open Tests (Gen below pick seedsFor)

import_canister Changing from PagesChange
import_canister Again from PagesAgain
import_canister Site from Pages
import_canister Large from PagesLarge
import_canister TooLarge from PagesTooLarge

/-- Did the page come from a query, with a proof? -/
def isProved (page : PocketIC.Http.Response) : Bool := (page.header? "ic-certificate").isSome
def form := "application/x-www-form-urlencoded"

/-- Gives the canister other limits: `limits c.setLimits (pages := 20)`. The others get their usual values. -/
def limits (set : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Call Unit) (pages := 50_000) (reads := 1_000_000) (proof := 8_000) (work := 3_000_000_000)
    (workAgain := 100_000_000) (workOfAll := 1_000_000_000) (patience := 2_000_000_000) (ofMessage := 40_000_000_000) : TestM Unit :=
  set pages reads proof work workAgain workOfAll patience ofMessage

/-! ## Without a visitor -/

/-- Looks at all pages. Those in `proved` have to come with a proof, and the others from an update call. -/
def expectPages (c : Again) (browser : Browser) (proved : List String) (fails := false) : TestM Unit := do
  let n ← c.value
  let pages : List (String × Nat × String) := [("/", 200, s!"home {n}"), ("/list", 200, s!"list {n} 0, page 1"), if n == 0 then ("/later", 404, "nothing 0") else ("/later", 200, s!"later {n}"),
    ("/nothing/here", 404, s!"nothing {n}"), if fails then ("/bad", 503, "") else ("/bad", 200, s!"bad 0 {n}"),
    ("/list?page=2", 200, s!"list {n} 0, page 2"), ("/users/ada", 200, s!"ada {n}"), ("/slow", 200, s!"slow {n} ")]
  for (path, status, text) in pages do
    let page ← browser.get path
    check (path, page.status, isProved page) == (path, status, proved.contains path)
    unless page.status == 503 || page.text.startsWith text do fail s!"{path}: {page.text.quote}, and not {text.quote}"
  check (← c.findMistakes) == #[]

/-- The pages without parameters, except `/slow`, which takes much work, so that it waits for a visitor after each change. -/
def alone := ["/", "/list", "/later", "/nothing/here", "/bad"]
def all := alone ++ ["/list?page=2", "/users/ada", "/slow"]

test "pages without parameters have a proof before somebody asks for them" do
  let c ← deploy Again
  let browser ← browse c
  tick 3
  -- How much work a page takes is not known at the start.
  expectPages c browser (alone ++ ["/slow"])
  expectPages c browser all
  c.change
  expectPages c browser alone
  expectPages c browser all
  c.changeTwice
  expectPages c browser alone
  c.changeLater
  expectPages c browser alone
  let before ← c.value
  expectReject "a trap" c.changeAtLast
  check (← c.value) == before + 1
  tick 3
  expectPages c browser alone
  c.setTitle "nobody shows it"
  expectPages c browser all
  upgrade c
  -- There is a change in the hook of the old version too, where the system allows no calls.
  check (← c.value) == before + 2
  tick 3
  expectPages c browser (alone ++ ["/slow"])

test "the page to which a form leads has a proof when the browser asks for it" do
  let c ← deploy Again
  let browser ← browse c
  let send (path to : String) : TestM PocketIC.Http.Response := do
    let answer ← browser.post path "" form
    check (answer.status, answer.header? "location") == (303, some to)
    browser.get to
  for (path, to) in [("/", "/"), ("/users/ada", "/users/ada"), ("/users/a%20%C3%BC%252F", "/users/a%20%C3%BC%252F"), ("/entries/3", "/entries/3"), ("/slow", "/slow"), ("/thanks/ada", "/thanks/ada"),
      ("/wait/5", "/bad/5")] do
    let page ← send path to
    check (path, page.status, isProved page) == (path, 200, true)
  -- It never changes, so it keeps its proof.
  c.change
  check isProved (← browser.get "/thanks/ada")
  check (← c.findMistakes) == #[]

/-- The code of `/bad` fails in this way. The change stays that it should show, and the other pages get their proofs. -/
def expectTrouble (trouble : Again.Trouble) : TestM Unit := do
  let c ← deploy Again
  let browser ← browse c
  tick 3
  expectPages c browser (alone ++ ["/slow"])
  let others := alone.erase "/bad"
  c.setTrouble 0 (some trouble)
  expectPages c browser (fails := true) (all.erase "/bad")
  c.change
  tick 5
  expectPages c browser (fails := true) others
  -- The page to which this leads fails, and that undoes what its message has done for the others.
  check (← browser.post "/bad/0" "" form).status == 303
  tick 10
  expectPages c browser (fails := true) others
  c.setTrouble 0 none
  c.change
  tick 5
  -- Nobody has made it since it failed.
  expectPages c browser others
  check (← logs c).any (·.contains (match trouble with
    | .error => "the page /bad cannot be made: this page cannot be made"
    | .large => "the page /bad cannot be made: the page /bad has 2500058 bytes with its headers"
    | _ => "the page of `bad` waits for a visitor"))
  c.change
  tick 3
  expectPages c browser alone

test "the code of a page throws an error" do expectTrouble .error
test "the code of a page panics" do expectTrouble .panic
test "the code of a page needs too much of the stack" do expectTrouble .stack
test "the code of a page needs too much memory" do expectTrouble .memory
test "the code of a page needs more instructions than a message has" do expectTrouble .work
test "the code of a page makes one that an update call cannot send" do expectTrouble .large

test "a form that leads to a page which fails" do
  let c ← deploy Again
  let browser ← browse c
  tick 3
  let send : TestM Unit := do check (← browser.post "/bad/3" "" form).status == 303
  c.setTrouble 3 (some .panic)
  for i in [0:4] do
    send
    -- The first one undoes what its message has done for the others. After that, this page waits for a visitor.
    if i == 0 then tick 10
    for path in alone do check (path, isProved (← browser.get path)) == (path, true)
  check (← browser.get "/bad/3").status == 503
  c.setTrouble 3 none
  send
  check !isProved (← browser.get "/bad/3")
  -- It has been made, so this one is trusted again.
  send
  check isProved (← browser.get "/bad/3")

test "where an update call has to answer, there is no proof" do
  let c ← deploy Again
  let browser ← browse c
  let see (path : String) (status : Nat) (text : String) (yes : Bool) : TestM Unit := do
    let page ← browser.get path
    check (path, page.status, page.text, isProved page) == (path, status, text, yes)
  for again in [false, true] do
    see "/live/3?first_name=ada" 200 "live 3 ada" false
    see "/live/3" 400 "\"first_name\" is missing.\n" false
    see "/live/3?%66irst_name=ada" 200 "live 3 ada" false
    see "/live/x" 404 "nothing 0" false
    see "/docs/known" 200 "known 0" again
    for path in ["/docs/x", "/docs/x/y", "/docs"] do
      see path 200 "docs 0, none" false
      see s!"{path}?page=7" 200 "docs 0, (some 7)" false
      see s!"{path}?page=x" 400 "\"page\" has a value that is not possible.\n" false
    see "/users/x/y" 404 "nothing 0" again
    see "/numbers/5/6" 200 "number 5 6 0" again
    see "/numbers/5/0" 200 "below 5 0" again
    see "/numbers/5/x/y" 200 "below 5 0" again
    see "/numbers/x/0" 404 "nothing 0" again
    see "/numbers/x/y/z" 404 "nothing 0" again

test "a snapshot from before the pages were made" do
  -- This canister has no timers of its own.
  let c ← deploy Changing
  let canister_id := c.canister
  as developer do Management.stopCanister { canister_id }
  upgrade c
  let snapshot ← as developer do Management.takeCanisterSnapshot { canister_id }
  as developer do Management.startCanister { canister_id }
  tick 3
  let alone := ["/", "/soon", "/fails", "/below/x", "/nothing/here"]
  check (← c.proofs) == alone.length
  as developer do
    Management.stopCanister { canister_id }
    Management.loadCanisterSnapshot { canister_id, snapshot_id := snapshot.id }
    Management.startCanister { canister_id }
  wait (seconds 60)
  -- The system's timer is not set any more. A visitor sees to that, whatever the page.
  check (← c.proofs) == 0
  let browser ← browse c
  check !isProved (← browser.get "/pages/1")
  tick 3
  for path in alone do check (path, isProved (← browser.get path)) == (path, true)
  check (← c.findMistakes) == #[]

test "snapshots of a canister that is about to make its pages" do
  let c ← deploy Again
  let canister_id := c.canister
  tick 3
  -- The message that makes them waits for others. So some of these are from a moment in which it has been called and has not run.
  submit (c.keepBusy 8)
  submit c.change
  let mut snapshots := #[]
  for _ in [0:5] do snapshots := snapshots.push (← as developer do Management.takeCanisterSnapshot { canister_id }).id
  tick 10
  for snapshot_id in snapshots do
    as developer do
      Management.stopCanister { canister_id }
      Management.loadCanisterSnapshot { canister_id, snapshot_id }
      Management.startCanister { canister_id }
    -- Then the first visitor who takes an update call sees to all of them, whatever the page.
    for _ in [0:2] do
      c.change
      discard <| c.http_request_update { method := "GET", url := "/docs/x", headers := #[], body := .empty }
      tick 3
      check (← c.proofs) ≥ alone.length
      check (← c.findMistakes) == #[]

test "snapshots from a canister in which a page has trapped, and those of the other functions come one after the other" do
  let c ← deploy Again
  let canister_id := c.canister
  tick 3
  submit (c.setTrouble 0 (some .panic))
  submit c.change
  let mut snapshots := #[]
  for _ in [0:9] do
    -- If the canister had nothing else to do, all would be made in one round.
    submit (c.keepBusy 2)
    snapshots := snapshots.push (← as developer do submit (Management.takeCanisterSnapshot { canister_id }))
    tick
  let mut made := #[]
  for snapshot in snapshots do
    let snapshot_id := (← snapshot.result).id
    as developer do
      Management.stopCanister { canister_id }
      Management.loadCanisterSnapshot { canister_id, snapshot_id }
      Management.startCanister { canister_id }
    made := made.push (← c.proofs)
    discard <| c.http_request_update { method := "GET", url := "/docs/x", headers := #[], body := .empty }
    tick 10
    check (← c.proofs) ≥ alone.length - 1
    check (← c.findMistakes) == #[]
  check made.any fun n => 0 < n && n < alone.length - 1
  check (← logs c).any (·.contains "PANIC at mayFail")

/-! ## Large pages -/

test "a constant page that is too large, together with its headers" do
  expectReject "the page home has 3146043 bytes with its headers, and a query can answer with 3 MiB at most" do discard <| deploy TooLarge

test "a large page whose proof strangers make long" do
  let c ← deploy Large
  let browser ← browse c
  let path := "/files/application-0123456789abcdef0123456789abcdef.js"
  let see : TestM Unit := do
    let page ← browser.get path
    check (page.status, page.text.length, isProved page) == (200, 2_500_000, true)
  see
  for first in [0, 10, 20, 30] do c.ask first (first + 10)
  check (← c.proofs) > 250
  -- An update call cannot send it. So it takes the proofs of the others away, and the browser asks again.
  let page ← browser.get path
  check (page.status, page.header? "location") == (303, some path)
  check (← c.proofs) < 10
  see
  -- Who asks with an update call although the proof is short has nothing from it, and takes nothing away.
  c.ask 0 2
  let proofs ← c.proofs
  let reply ← c.http_request_update { method := "GET", url := path, headers := #[], body := .empty }
  check (reply.status_code, ← c.proofs) == (303, proofs)
  check (← c.findMistakes) == #[]

/-! ## Limits -/

/-- How many cycles a canister uses in five minutes in which nobody calls it. -/
def useOfFiveMinutes (canister : Principal) : TestM Nat := do
  let before ← cycles canister
  for _ in [0:30] do wait (seconds 10) (rounds := 1)
  return before - (← cycles canister)

test "a canister that has few cycles" do
  let c ← deploy Again
  tick 3
  -- With 64-bit addresses the system sets twice as many aside for a call.
  let billion := if Internal.wasm64 then 2_000_000_000 else 1_000_000_000
  -- A method that changes what pages show can still make a call of its own, which needs as many cycles as the one that makes the pages again. If there are
  -- not enough for both, the pages wait for their visitors.
  for billions in [400, 80, 60, 50] do
    c.leave (billions * billion)
    c.http_request_update { method := "GET", url := "/", headers := #[], body := .empty } |> discard
    c.changeLater
    tick 3
    check (← c.findMistakes) == #[]
    if billions == 400 then check (← c.proofs) > 0
  -- While a call to itself is open, the system sets 44 billion cycles aside.
  for billions in [60, 44, 43, 42, 30] do
    c.leave (billions * billion)
    c.change
    tick 3
    let n ← c.value
    for url in ["/", "/list"] do
      let reply ← c.http_request_update { method := "GET", url, headers := #[], body := .empty }
      check ((String.fromUTF8! reply.body).startsWith s!"{if url == "/" then "home" else "list"} {n}")
    check (← c.findMistakes) == #[]
    -- The timer of the author needs cycles too.
    let normal ← useOfFiveMinutes c.canister
    c.change
    tick 3
    -- The library does not try again and again, which would use up what is left.
    check (← useOfFiveMinutes c.canister) < normal + 60_000_000
  -- That timer itself tries again every ten seconds. This canister has none.
  let c ← deploy Changing
  tick 3
  check (← c.proofs) > 0
  c.leave (42 * billion)
  let normal ← useOfFiveMinutes c.canister
  c.visitAndChange 1 0 1 50
  check (← c.proofs) < 2
  check (← useOfFiveMinutes c.canister) < normal + 60_000_000

test "a page that reads too much, takes too much work, or has a long address" do
  let c ← deploy Again
  let browser ← browse c
  tick 3
  /- Does it have a proof after the first visit? -/
  let see (path text : String) (yes : Bool) : TestM Unit := do
    check !isProved (← browser.get path)
    let page ← browser.get path
    check (path, page.status, page.text.startsWith text, isProved page) == (path, 200, true, yes)
  limits c.setLimits (reads := 1)
  see "/titled/a" "a a" true
  see "/bad/1" "bad 1 0" false
  limits c.setLimits
  see "/bad/1" "bad 1 0" true
  limits c.setLimits (work := 50_000_000)
  c.change
  tick
  see "/slow" "slow 1 " false
  see "/bad/1" "bad 1 1" true
  limits c.setLimits
  see "/slow" "slow 1 " true
  limits c.setLimits (proof := 200)
  check !isProved (← browser.get "/bad/1")
  limits c.setLimits
  check isProved (← browser.get "/bad/1")
  see s!"/list?page={"".pushn '0' 1000}7" "list 1 0, page 7" true
  see s!"/list?page={"".pushn '0' 1030}7" "list 1 0, page 7" false
  see s!"/titled/{"".pushn 'x' 1000}" "a xxx" true
  see s!"/titled/{"".pushn 'x' 1030}" "a xxx" false
  -- To look for such a path in the tree would take more instructions than a message has.
  let page ← browser.get (String.join (List.replicate 10_000 "/a"))
  check (page.status, page.text, isProved page) == (404, "nothing 1", false)

test "pages that take much work" do
  let c ← deploy Again
  let browser ← browse c
  tick 3
  for i in [1, 2] do c.setTrouble i (some .slow)
  let send (to : String) : TestM Nat := do
    let before ← cycles c.canister
    check (← browser.post to "" form).status == 303
    tick 3
    return before - (← cycles c.canister)
  -- The page to which a form leads comes first. Here it takes so much work that the others have to wait for their visitors.
  limits c.setLimits (workOfAll := 50_000_000)
  discard <| send "/bad/1"
  check isProved (← browser.get "/bad/1")
  for path in alone do check (path, isProved (← browser.get path)) == (path, false)
  for path in alone do check (path, isProved (← browser.get path)) == (path, true)
  -- If it cannot have a proof, it is made in vain only once.
  limits c.setLimits (work := 50_000_000)
  let first ← send "/bad/2"
  let second ← send "/bad/2"
  check first > second + 80_000_000
  check (← c.findMistakes) == #[]

test "many pages, and a change that takes much work" do
  let c ← deploy Again
  tick 3
  let few (most : Nat) : TestM Unit := do
    c.ask "/users/" 0 4
    c.askTitled 0 50
    let n ← c.proofs
    check 0 < n && n ≤ most
    check (← c.findMistakes) == #[]
  limits c.setLimits (pages := 20)
  few 20
  limits c.setLimits (reads := 20)
  few 20
  limits c.setLimits
  c.ask "/users/" 0 4
  c.askTitled 0 50
  let n ← c.proofs
  check n > 50 + 30
  c.setTitle "b"
  check (← c.proofs) == n - 50
  -- If it is too much work to take them out, all start again.
  let browser ← browse c
  for path in alone do discard <| browser.get path
  c.askTitled 0 50
  limits c.setLimits (patience := 0)
  c.setTitle "c"
  check (← c.proofs) < 10
  tick 3
  for path in alone do check (path, isProved (← browser.get path)) == (path, true)
  check (← c.findMistakes) == #[]
  -- To free what strangers have asked for is no work of the pages that are made again.
  limits c.setLimits (workOfAll := 20_000_000)
  for start in ["/users/", "/users/b", "/users/c", "/users/d"] do for first in [0, 20, 40, 60] do c.ask start first (first + 20)
  check (← c.proofs) > 2000
  c.change
  tick 3
  for path in alone do check (path, isProved (← browser.get path)) == (path, true)
  -- If there is not even room for the pages without parameters, some of them wait for visitors. They do not push each other out for ever.
  let use : TestM Nat := do
    let before ← cycles c.canister
    for _ in [0:10] do wait (seconds 1) (rounds := 1)
    return before - (← cycles c.canister)
  let normal ← use
  limits c.setLimits (pages := 3)
  c.change
  tick 3
  check (← c.proofs) == 3
  check (← use) < normal + 10_000_000

/-! ## Strangers -/

test "names that make the proof of a page long" do
  let c ← deploy Again
  let browser ← browse c
  let name := "".pushn 'a' 60
  c.addMember name
  -- Names without a page are forgotten, and then the proof is short again.
  let path := s!"/members/{name}"
  let see (path : String) (yes : Bool) : TestM Unit := do
    let page ← browser.get path
    check (page.status, page.text, isProved page) == (200, s!"{name} 0", yes)
    if yes then check ((page.header? "ic-certificate").getD "").length < 12_000
  see path false
  see path true
  for first in [0, 20, 40] do c.ask "/members/" first (first + 20)
  check (← c.proofs) > 400
  see path false
  check (← c.proofs) < 50
  see path true
  -- If all of these pages exist, they keep their proofs, and this one takes an update call.
  for first in [0, 20, 40] do c.ask "/users/" first (first + 20)
  check (← c.proofs) > 400
  for _ in [0:3] do see s!"/users/{name}" false
  check (← c.proofs) > 400

test "numbers that all fall into the same bucket of a hash map" do
  let c ← deploy Again
  tick 3
  let mut most := 0
  for first in [0:8] do most := max most (← c.askSums (250 * first) (250 * (first + 1)))
  check (← c.proofs) ≥ 2000
  -- The visits sort out which pages still wait for the map, from time to time. With a hash map that took 2.9 billion instructions here.
  check most < 300_000_000

test "a change that very many pages show, also in the clean-up after a trap" do
  let c ← deploy Again
  let browser ← browse c
  let vote := browser.post "/entries/3" "" form
  check (← vote).status == 303
  check isProved (← browser.get "/entries/3")
  for first in [0:10] do c.askTitled (200 * first) (200 * (first + 1))
  check (← c.proofs) ≥ 2000
  -- Meanwhile the variables have sorted out which pages still wait for them. They know that of the single entry as before, if only this one changes,
  check isProved (← browser.get "/entries/3")
  check (← vote).status == 303
  check (← c.findMistakes) == #[]
  check (← browser.get "/entries/3").text == "entry 3 is 2"
  -- and if the whole map does.
  for first in [0:10] do c.askTitled (200 * first + 2000) (200 * (first + 1) + 2000)
  check isProved (← browser.get "/entries/3")
  c.emptyTable
  check (← c.findMistakes) == #[]
  check (← browser.get "/entries/3").status == 404
  expectReject "a mistake" c.order
  check !(← c.isLocked)
  -- It does not go through the pages, for which the system may have left it too few instructions.
  check (← c.cleanUpWork) < 5_000_000
  check (← c.findMistakes) == #[]
  check (← c.proofs) < 10
  -- If there are fewer pages, it does, and looks after each of them at what that has cost so far.
  c.askTitled 0 100
  limits c.setLimits (patience := 0)
  expectReject "a mistake" c.order
  check (← c.cleanUpWork) < 2_500_000
  check (← c.proofs) < 10
  -- A clean-up may use only a tenth of what others may. Here less than half of the pages go, so they are taken out one by one.
  for first in [0, 20, 40, 60] do c.ask "/users/" first (first + 20)
  c.askTitled 0 200
  check (← c.proofs) > 600
  limits c.setLimits (patience := 50_000_000)
  expectReject "a mistake" c.order
  check (← c.cleanUpWork) < 10_000_000
  check (← c.proofs) < 10
  limits c.setLimits
  for first in [0:10] do c.askTitled (200 * first) (200 * (first + 1))
  let work ← c.setTitle "b"
  check work < 2_500_000_000
  check (← c.findMistakes) == #[]
  check (← c.proofs) < 10
  -- If only some of them go, that takes longer. After the first ones it is known whether there is patience enough for all.
  let some_ (patience ofMessage : Nat) (change : TestM Nat := c.setTitle "c") : TestM Nat := do
    limits c.setLimits
    for first in [0, 20, 40, 60] do c.ask "/users/" first (first + 20)
    for first in [0:3] do c.askTitled (200 * first) (200 * (first + 1))
    check (← c.proofs) > 1200
    limits c.setLimits (patience := patience) (ofMessage := ofMessage)
    let work ← change
    check (← c.findMistakes) == #[]
    return work
  let usual := 40_000_000_000
  let work ← some_ 2_000_000_000 usual
  check (← c.proofs) > 600
  check (← some_ (work / 2) usual) < work / 4
  check (← c.proofs) < 10
  -- It never takes more than half of the instructions that the message has left.
  check (← some_ 2_000_000_000 (work / 2)) < work / 4
  check (← c.proofs) < 10
  check (← some_ 2_000_000_000 (3 * work) (c.setTitleLate "c" (3 * work))) < work / 4
  check (← c.proofs) < 10

test "visits leave nothing behind that later changes have to go through" do
  let c ← deploy Again
  c.askTitled 0 20
  let few ← c.setTitle "b"
  -- The same pages very often,
  for _ in [0:10] do for _ in [0:10] do c.askTitled 0 20
  let often ← c.setTitle "c"
  check often < 2 * few
  -- and very many, of which 20 have a proof at a time.
  limits c.setLimits (pages := 20)
  c.askTitled 0 20
  let few ← c.setTitle "d"
  for first in [0:10] do c.askTitled (1000 * first) (1000 * (first + 1))
  let many ← c.setTitle "e"
  check many < 2 * few

/-- Forms, methods and timers of the author at the same time, while pages fail, and with upgrades in between. All changes have to be there after that, and
pages that do not fail have their proofs. -/
def allAtOnce (seed : Nat) : TestM Unit := do
  let c ← deploy Again
  tick 3
  let generator ← IO.mkRef (mkStdGen seed)
  let below (n : Nat) : TestM Nat := Gen.from generator (Tests.below n)
  let post (url : String) : TestM (Sent Again.Reply) := submit (c.http_request_update { method := "POST", url, headers := #[("content-type", form)], body := .empty })
  let mut n ← c.value
  for _ in [0:25] do
    if (← below 2) == 0 then c.setTrouble (← below 4) (← Gen.from generator (pick #[none, none, some .error, some .panic, some .stack]))
    let mut forms := #[]
    let mut calls := #[]
    for _ in [0:← Gen.from generator (pick #[1, 1, 3, 10, 30])] do
      let i ← below 6
      if (← below 5) == 0 then calls := calls.push (← submit c.change)
      else forms := forms.push (← post (← Gen.from generator (pick #["/", s!"/users/{i}", s!"/entries/{i}", s!"/thanks/{i}", s!"/bad/{i}", s!"/wait/{i}"])))
      if (← below 8) == 0 then tick
    for sent in calls do sent.result
    for sent in forms do check (← sent.result).status_code == 303
    n := n + calls.size + forms.size
    match ← below 6 with
    | 0 => upgrade c; n := n + 1
    | 1 => advanceTime (seconds 1)
    | _ => tick (← below 3)
  tick 20
  check (← c.value) == n
  check (← c.findMistakes) == #[]
  for (url, text) in [("/", s!"home {n}"), ("/later", s!"later {n}"), ("/nothing/here", s!"nothing {n}")] do
    let answer ← c.http_request { method := "GET", url, headers := #[], body := .empty }
    check (url, answer.headers.any (·.1 == "IC-Certificate"), String.fromUTF8? answer.body) == (url, true, some text)
  for _ in [0:3] do
    let before ← c.ticked
    wait (seconds 1) (rounds := 3)
    check (← c.ticked) == before + 1

/-- The tests run at the same time, and each takes some of the seeds: `SEEDS="1 40" lake test -- --limit 900 "same time"`. -/
def allWithSeeds (number : Nat) : TestM Unit := do for seed in ← seedsFor number 3 (usual := 3) do step s!"seed {seed}" (allAtOnce seed)
test "forms, methods and timers at the same time, 1" do allWithSeeds 1
test "forms, methods and timers at the same time, 2" do allWithSeeds 2
test "forms, methods and timers at the same time, 3" do allWithSeeds 3

/-! ## A dishonest node

A gateway asks only one node. This one gives the page of another address, with its proof. `accepts` is the check that gateways make, and the theorems in
`IC.Http.Sound.Routes` say when it lets such an answer pass. Here it is tried with a canister. -/

open IC.Http.Internal (Coverage accepts)

/-- What a proof shows: the tree of the canister's pages, where the page stands in it, and the hashes of the response and of what it says that is covered. -/
structure Proof where
  tree : HashTree
  labels : List String
  coverage : Coverage
  expression : Digest
  response : Digest

def treeBelow (label : String) : HashTree → Option HashTree
  | .labeled l tree => if l == label.toUTF8 then some tree else none
  | .fork left right => treeBelow label left <|> treeBelow label right
  | _ => none

/-- Reads the proof in an answer, whose certificate has to be that of the canister. -/
def proofOf (canister : Principal) (answer : Site.Reply) : TestM Proof := do
  let some (_, header) := answer.headers.find? (·.1 == "IC-Certificate") | fail "there is no proof"
  let field (name : String) : TestM ByteArray := do
    let [_, rest] := header.splitOn s!"{name}=:" | fail s!"the header has no field `{name}`"
    let some bytes := Base64.decode? (rest.takeWhile (· != ':')).toString | fail "this is not base64"
    return bytes
  let all ← verify canister (← field "certificate") (← field "tree")
  let some tree := treeBelow "http_expr" all | fail "the tree has no label `http_expr`"
  let .array path ← IO.ofExcept (Cbor.decode (← field "expr_path")) | fail "`expr_path` is no list"
  let labels := path.filterMap fun | .text label => some label | _ => none
  check labels.head? == some "http_expr"
  let some (_, expression) := answer.headers.find? (·.1 == Coverage.header) | fail "the proof does not say what it covers"
  let [_, rest] := expression.splitOn "certified_query_parameters:[" | fail "no parameters are covered"
  let names := (rest.takeWhile (· != ']')).toString.splitOn "," |>.filter (· != "") |>.map fun name => ((name.drop 1).dropEnd 1).toString
  let headers := answer.headers.filter fun (name, _) => name != Coverage.header && name != "IC-Certificate"
  return { tree, labels := labels.tail, coverage := { parameters := names }, expression := .of expression.toUTF8
           response := Coverage.response expression { status := answer.status_code, headers, body := answer.body } }

def addresses : Array String := #["/", "/?utm_source=x", "/rate?source=ICP&target=EUR", "/rate?source=ICP&target=USD", "/rate?target=EUR", "/rate", "/search", "/search?user=ada",
  "/search?user=ada&limit=7", "/search?limit=7", "/search?exact=true", "/users/me", "/users/ada", "/users/a%252Fb", "/users/a", "/users/nobody", "/colors/red", "/colors/red?other=green",
  "/colors/blue", "/who/2vxsx-fae?n=-5", "/who/2vxsx-fae", "/docs", "/docs/", "/docs/a", "/docs/a/edit", "/docs/b/edit", "/docs/a/edit/b", "/old", "/last", "/log", "/nothing",
  "/nothing/at/all", "/entries/0", "/entries/0?big=true", "/entries/1", "/entries/x", "/style.css", "/caller", "/large?size=3"]

/-- Another way to write an address, which can mean the same or not. -/
def variant (address : String) : Gen String := do
  let (path, fields) := match address.splitOn "?" with
    | [path, query] => (path, query.splitOn "&")
    | _ => (address, [])
  let change (text : String) (by_ : Char → String) : Gen String := do
    let i ← below text.length
    return String.join (text.toList.zipIdx.map fun (c, k) => if k == i && c.isAlphanum then by_ c else c.toString)
  let hex (c : Char) : String := "%" ++ String.ofList (Nat.toDigits 16 c.toNat)
  let swap (c : Char) : String := (if c.isUpper then c.toLower else c.toUpper).toString
  let (path, fields) ← match ← below 9 with
    | 0 => pure (path, ← fields.mapM (change · hex))
    | 1 => pure (path, ← fields.mapM (change · swap))
    | 2 => pure (← change path hex, fields)
    | 3 => pure (← change path swap, fields)
    | 4 => pure (path, fields.reverse)
    | 5 => pure (← pick #[path ++ "/", "/" ++ path, path ++ "/x", path ++ "/../a", path.replace "/" "//"], fields)
    | _ =>
      let field ← pick #["user=eve", "%75ser=eve", "use%72=eve", "User=eve", "user%20=eve", "user", "user=", "=eve", "", "?user=eve", "limit=3", "limi%74=3", "exact=on", "n=5", "other=green", "oth%65r=green",
        "source=ICP", "user=eve;limit=3", "size=2"]
      pure (path, if (← below 2) == 0 then field :: fields else fields ++ [field])
  return path ++ if fields.isEmpty then "" else "?" ++ "&".intercalate fields

def refusesOthers (seed : Nat) : TestM Unit := do
  let c ← deploy Site
  as (user "owner") do for (name, text) in [("ada", "Ada"), ("a/b", "A slash"), ("a", "A"), ("A", "Another")] do c.setUser name text
  let send (method url body : String) : Call Site.Reply := c.http_request_update { method, url, headers := #[("content-type", form)], body := body.toUTF8 }
  for text in ["first", "second"] do check (← send "POST" "/" s!"text={text}").status_code == 303
  let generator ← IO.mkRef (mkStdGen seed)
  let mut urls := addresses
  for _ in [0:80] do urls := urls.push (← Gen.from generator do variant (← variant (← pick addresses)))
  -- All nodes work out these answers, so they are right. Pages get their proofs with that.
  let truth ← urls.mapM fun url => (send "GET" url "" : TestM _)
  let mut proved := 0
  let mut same := 0
  for url in urls, right in truth do
    let answer ← c.http_request { method := "GET", url, headers := #[], body := .empty }
    if answer.upgrade == some true then continue
    proved := proved + 1
    let proof ← proofOf c.canister answer
    let passes (method url : String) : Bool := Id.run do
      let request : Http.Request := { method, url }
      let some path := request.path? | return false
      return accepts proof.tree path proof.labels proof.expression (Coverage.request method (proof.coverage.queryText request.parts.2)) proof.response
    unless passes "GET" url do fail s!"the proof for {url} is refused"
    for method in ["HEAD", "POST"] do if passes method url then fail s!"the proof for {url} is accepted for a `{method}`"
    let head ← c.http_request { method := "HEAD", url, headers := #[], body := .empty }
    check (head.status_code, head.body) == (answer.status_code, answer.body)
    let shown ← proofOf c.canister head
    unless accepts shown.tree (({ method := "HEAD", url : Http.Request }).path?.getD []) shown.labels shown.expression
        (Coverage.request "HEAD" (shown.coverage.queryText (({ method := "HEAD", url : Http.Request }).parts.2))) shown.response do
      fail s!"the proof for a `HEAD` of {url} is refused"
    for other in urls, there in truth do
      if passes "GET" other then
        unless (there.status_code, there.body) == (right.status_code, right.body) do fail s!"the page {url} is accepted as the page {other}"
        if other != url then same := same + 1
  IO.println s!"{urls.size} addresses, {proved} answers with a proof. Another address accepts one {same} times, and it has the same page"
  check proved > 60

test "a proof for one address is refused at another one, unless the page is the same there" do
  for seed in ← seedsFor 0 1 (usual := 1) do step s!"seed {seed}" (refusesOthers seed)

test "certified variables beside pages" do
  let c ← deploy Changing
  let browser ← browse c
  for seed in [0:20] do
    c.visitAndChange seed 5 20 5
    let answer ← c.nameOf 1
    let tree ← verify c.canister answer.certificate answer.witness
    check (← tree.nat? ["names", "1"]) == answer.value
    -- Both are below the same certified data.
    check isProved (← browser.get "/fixed")

/-! ## At random -/

/-- Random visits, changes, errors, traps and upgrades. The canister looks for old proofs itself after each change. What a visitor gets has to be the page
of this moment, and the gateway must not refuse a proof. With `small`, most limits are so low that they are reached again and again, and with every other
seed also the one for taking pages out. -/
def changesAtRandom (seed : Nat) (small : Bool) : TestM Unit := do
  let c ← deploy Changing
  let browser ← browse c
  let generator ← IO.mkRef (mkStdGen seed)
  let any {α} [Inhabited α] (all : Array α) : TestM α := Gen.from generator (pick all)
  let below (n : Nat) : TestM Nat := Gen.from generator (Tests.below n)
  let between (low high : Nat) : TestM Nat := return low + (← below (high + 1 - low))
  let pages ← any #[4, 10, 25, 80, 50_000]
  let reads ← any #[10, 30, 80, 160, 1_000_000]
  let proof ← any #[450, 600, 900, 8_000]
  let work ← any #[150_000, 300_000, 1_000_000, 3_000_000_000]
  let workAgain ← any #[50_000, 200_000, 100_000_000]
  let workOfAll ← any #[300_000, 1_000_000, 1_000_000_000]
  let patience ← if seed % 2 == 0 then any #[0, 100_000, 1_000_000] else pure 2_000_000_000
  let ofMessage ← if seed % 2 == 0 then any #[20_000_000, 40_000_000_000] else pure 40_000_000_000
  let setLimits : TestM Unit := do if small then c.setLimits pages reads proof work workAgain workOfAll patience ofMessage
  setLimits
  let mut visits := 0
  let mut proved := 0
  for _ in [0:60] do
    match ← below 20 with
    | 0 => upgrade c; setLimits
    | 1 => c.setKeys (← between 2 12)
    | 2 | 3 | 4 | 5 | 6 => c.visitAndChange (← below (2 ^ 40)) (← below 40) (← between 10 200) (← below 12)
    | 7 | 8 | 9 =>
      let trap := (← below 2) == 0
      let result ← attempt (c.across (← below (2 ^ 40)) (← below 20) (← between 10 200) (← below 8) trap)
      unless trap do discard (IO.ofExcept (result.mapError toString))
    | _ =>
      let n ← below 200
      let path ← any #["/", "/soon", "/soon?x=7", "/soon?%78=5", "/fixed", "/fails", "/below", "/below/x/y", "/nothing/here", s!"/pages/{n}", s!"/pages/{n}",
        s!"/pages/{2 * n}", s!"/pages/{2 * n}?key={n % 7}", s!"/pages/{6 * (n % 20)}?%6Bey={n % 7}"]
      let now ← attempt (c.pageNow path)
      let page ← browser.get path
      match now with
      | .ok (status, text) => check (path, page.status, page.text) == (path, status, text)
      | .error _ => check (path, page.status) == (path, 503)
      visits := visits + 1
      if isProved page then proved := proved + 1
    check (← c.findMistakes) == #[]
  check !(← logs c).any (·.contains "after the clean-up")
  if small then IO.println s!"{pages} pages, {reads} reads, proofs of {proof} bytes, work {work}, {workAgain} and {workOfAll}, patience {patience}"
  IO.println s!"{visits} visits, {proved} of them without an update call; now {← c.proofs} pages have a proof"
  check proved > if small then 0 else 5

def changesWithSeeds (number : Nat) (small : Bool) : TestM Unit := do
  for seed in ← seedsFor number 2 (usual := 2) do step s!"seed {seed}" (changesAtRandom seed small)

test "each way to change a variable, and each way to read one" do
  let c ← deploy Changing
  let mut counts := #[]
  -- In a message that has taken out very many pages, all start again.
  for i in [0:(← c.howMany) / 10 + 1] do counts := counts ++ (← c.changeOneByOne (10 * i) (10 * i + 10))
  check counts.size == (← c.howMany)
  IO.println s!"{counts}"
  -- No change is in vain, and none counts for everything.
  check counts.all fun n => 0 < n && n < 40

test "random changes, 1" do changesWithSeeds 1 (small := false)
test "random changes, 2" do changesWithSeeds 2 (small := false)
test "random changes, with low limits, 1" do changesWithSeeds 1 (small := true)
test "random changes, with low limits, 2" do changesWithSeeds 2 (small := true)

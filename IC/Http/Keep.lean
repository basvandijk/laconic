import IC.Http.Pages
import IC.Certified

/-!
Which pages have a proof.

A page gets one when an update call has made it, and loses it in the message that changes a variable which its code has read. So a proof is never out of
date: it only makes a page fast.

Few visitors have to wait for an update call. Right after a change, pages without parameters get their proof again, and so does the page to which a form
leads. That is done in a message of its own. If the code of a page fails, nothing else does.
-/

namespace IC.Http.Internal

/-- So much can be in the answer of an update call, of which the system allows 2 MiB. -/
def largest : Nat := 2_090_000

def checkSize (address : String) (reply : Reply) : Write Unit := do
  if reply.size > largest then fail s!"the page {address} has {reply.size} bytes with its headers, and an update call can answer with 2 MiB at most"

/-! ## Limits -/

/-- How much may be done for proofs. Strangers choose which pages are asked for, so without limits they could fill the canister's memory, or make the
messages of others fail. -/
structure Limits where
  /-- No more pages than this have a proof at a time. Then all start again. -/
  pages : Nat := 50_000
  /-- And their code has not read more variables and entries of maps than this, since each takes memory. -/
  reads : Nat := 1_000_000
  /-- A proof has at most so many bytes. Strangers can make the one of a page longer: for each bit of its name they ask for another name that differs
  there, and each such name is a step of 38 bytes. Clients take headers of some length only, such as 16 KB. So a page whose proof would be longer takes an
  update call. -/
  proof : Nat := 8_000
  /-- A query may take 5 billion instructions. So a page whose code takes more than this has no proof, and each visitor gets it from an update call. -/
  work : Nat := 3_000_000_000
  /-- A page without parameters is made again after each change of what it shows. If that takes more instructions than this, which cost about as much as ten
  small messages, it waits for its next visitor instead, as pages with parameters do. -/
  workAgain : Nat := 100_000_000
  /-- And all pages together that a change makes again take not much more than this. The others wait for their visitors. So other messages have their turn. -/
  workOfAll : Nat := 1_000_000_000
  /-- At the start all are made, whatever it takes. When that has taken so many instructions, another message goes on. -/
  workAtStart : Nat := 10_000_000_000
  /-- Taking pages out may cost so many instructions in a message. Strangers can make the tree so deep that a single page costs millions, and what an author
  does in a message must not fail because of that. -/
  patience : Nat := 2_000_000_000
  /-- The system gives so many to a message. What the author does can have used nearly all of them, and taking pages out takes at most half of the others. -/
  ofMessage : Nat := 40_000_000_000
  deriving Inhabited

/-- The limits. Tests change them. -/
initialize limits : IO.Ref Limits ← IO.mkRef {}

/-! ## What there is -/

/-- A canister with pages. -/
structure Server where
  routes : Routes
  /-- What is always certified: the marks of the functions, and the pages without parameters that read no variables. -/
  always : Pages routes
  pages : CertifiedState (Pages routes)

/-- Has this page its proof from the start on? Then it never loses it. -/
private def Server.isAlways (s : Server) (key : Key) : Bool := s.always.site.get? key.place matches some (.page ..)

/-- Only a canister with pages has this, from its start on. If the certified variable were made here, each canister would have its label in its hash tree, and
all of Lean in its program: Lasm leaves out the code of a module that the program does not need only if it does not touch a variable that the program reads,
such as the list of certified variables. -/
private initialize server? : IO.Ref (Option Server) ← IO.mkRef none

def server : Read Server := do
  let some s ← server?.get | fail "this canister has no pages"
  return s

/-- A page that has a proof and may lose it. -/
structure Kept where
  watch : View.Watch
  /-- There is nothing at this address, or a parameter in it is not possible. -/
  empty : Bool
  /-- It is one of `unasked`, and making it is not much work. -/
  again : Bool
  /-- How many variables and entries of maps its code has read. -/
  reads : Nat

initialize kept : IO.Ref (Std.TreeMap Key Kept) ← IO.mkRef {}
/-- How many variables and entries all of them have read. -/
initialize reads : IO.Ref Nat ← IO.mkRef 0

/-- Those among them that have lost it, until all that a change affects are known. -/
private initialize lost : IO.Ref (List Key) ← IO.mkRef []

/-- The pages without parameters, as far as they read variables. They get their proof again without waiting for a visitor. Strangers cannot add others. -/
private initialize unasked : IO.Ref (Std.TreeSet Key) ← IO.mkRef {}

/-- Pages that are to get a proof right after this message execution. -/
private initialize again : IO.Ref (List Key) ← IO.mkRef []

/-- The functions that have failed to make a page, or needed too much work for a proof, and have not made a page with a proof since then. -/
private initialize suspects : IO.Ref (Std.HashSet String) ← IO.mkRef {}

/-- What is not needed any more. To free it can take a billion instructions, and a clean-up after a trap may have only two. So that is done before the next
page is made. -/
private initialize over : IO.Ref (List (Std.TreeMap Key Kept × Site)) ← IO.mkRef []

/-! ## Making a page -/

/-- A page, and what a proof of it has to cover. -/
structure Made where
  function : String
  response : Response
  place : Place
  /-- The part of the query string that counts. -/
  query : String
  coverage : Coverage
  /-- It is always the same. -/
  constant : Bool := false
  /-- There is nothing at this address, or a parameter in it is not possible. -/
  empty : Bool := false

/-- Makes the page at an address, unless that takes an update call. -/
def Routes.make (t : Routes) (path : Path) (query : String) : View (Option Made) := do
  let some (r, arguments) := t.page? path query | return none
  -- The other functions get more than what a proof covers, and have parameters with names that it cannot have. So they answer wrong requests themselves.
  unless r.isPage do return none
  let coverage := r.coverage
  let query := coverage.queryText query
  let request : Request := { method := "GET", url := "" }
  -- Only the code can say that there is nothing, so this path gets an entry of its own, with the page for paths that have none.
  let one (response : Response) : Made := { function := r.function, response := response.fresh, place := { path }, query, coverage, empty := true }
  let nothing : View (Option Made) := do
    for (r, code) in t.below path request do
      -- The nearest one answers, also if it takes an update call.
      unless r.isPage do return none
      -- Such a page has no parameters behind the `?`. So the error is one in its path, and it is not for this address.
      let .ok (.page _ make) := code | continue
      if let some response ← make then return some (one response)
    return none
  match r.run arguments request with
  | .error (name, message) => if r.inPath.contains name then nothing else return some (one (.text message (status := 400)))
  | .ok (.update _) => return none
  | .ok (.page constant make) =>
    let some response ← make | nothing
    return some { function := r.function, response := if constant then response else response.fresh, place := t.place r path, query, coverage, constant }

/-! ## Taking proofs away -/

namespace Server

/-- Is there no room for another page? -/
private def isFull : Write Bool := return (← kept.get).size ≥ (← limits.get).pages || (← reads.get) ≥ (← limits.get).reads

/-- All start again without a proof, except those that have one from the start on. It must not be done while a page is being made. -/
def startAgain (s : Server) : Write Unit := do
  let old ← kept.swap {}
  over.modify ((old, (← s.pages.get).site) :: ·)
  -- Pages that have read so much wait for their visitors. If they were made again at once, each time some of them would push out the others.
  if (← reads.swap 0) < (← limits.get).reads then
    for key in ← unasked.get do if old[key]?.any (·.again) then again.modify (key :: ·)
  View.Watch.cancelAll
  s.pages.set s.always

/-- What taking pages out has cost already: when, what the system's counter of this message was then, and how much. -/
private initialize spent : IO.Ref (Time × Nat × Nat) ← IO.mkRef default

/-- Does something for some pages at a time. The result says whether there was patience enough for all. -/
private def inParts (all : List α) (work : List α → Write Unit) : Write Bool := do
  let counter : Write Nat := return (← System.performanceCounter 0).toNat
  let (now, start) := (← time, ← counter)
  let (when, last, much) ← spent.get
  -- In another message the counter has begun again.
  let before := if when == now && last ≤ start then much else 0
  -- If a message has used up all of its instructions, its clean-up has 2 billion, and what it does matters more: it may give back a lock. Strangers can make
  -- the tree so deep that a single page takes 100 million.
  let limits ← limits.get
  let (patience, size) := if ← Task.isCleaningUp then (limits.patience / 10, 1) else (limits.patience, 16)
  let patience := min patience ((limits.ofMessage - start) / 2)
  let mut left := all
  let mut done := 0
  -- After the first pages it is known well enough what all of them cost. If that is too much, the others need not be tried.
  while !left.isEmpty && before + ((← counter) - start) * (if done < 64 then 1 else all.length / done) ≤ patience do
    work (left.take size)
    left := left.drop size
    done := done + size
  let stop ← counter
  spent.set (now, stop, before + (stop - start))
  return left.isEmpty

/-- Takes out the pages that a change has made out of date. If that is too much work, all start again, which is cheap. -/
private def settle (s : Server) : Write Unit := do
  let gone ← lost.swap []
  if gone.isEmpty then return
  let all ← kept.get
  if all.size < 2 * gone.length then
    -- It is less work to begin with the tree of the start, and to put in the pages that are left.
    let old ← (s.pages.get : Write _)
    over.modify ((all, old.site) :: ·)
    kept.set {}
    reads.set 0
    s.pages.set s.always
    let mut left := []
    for (key, page) in all do
      if ← page.watch.isWaiting then left := (key, page) :: left else if page.again then again.modify (key :: ·)
    let done ← inParts left fun part => do
      for (key, page) in part do
        kept.modify (·.insert key page)
        reads.modify (· + page.reads)
      s.pages.modify fun pages => part.foldl (fun pages (key, _) => pages.copy old key) pages
    unless done do
      kept.set all
      s.startAgain
  else
    let done ← inParts gone fun part => do
      for key in part do
        if let some page := (← kept.get)[key]? then
          kept.modify (·.erase key)
          reads.modify (· - page.reads)
          if page.again then again.modify (key :: ·)
      s.pages.modify fun pages => part.foldl (·.remove s.always ·) pages
    unless done do s.startAgain

/-- Has this page a proof, but one that is too long for the answer of a query? -/
def isLong (s : Server) (path : Path) (request : Digest) : Write Bool := do
  -- The tree has no place for a longer path, and the work of looking for one grows with the square of its length.
  if path.length > Path.maxDepth then return false
  let site := (← s.pages.get).site
  let some (_, .page _ answers) := site.find path | return false
  -- This is only the way through the tree of the pages. In an answer it begins in the tree of the canister, which has other certified variables as well.
  return answers[request]?.isSome && (site.witness path request).toCbor.size > (← limits.get).proof * 3 / 4

/-- Can there be a proof for an address where there is nothing? To look for one goes through all pages. -/
private initialize mayBeEmpty : IO.Ref Bool ← IO.mkRef false

/-- Takes the proofs away from addresses where there is nothing. Strangers can have chosen them to make the proof of another page long. -/
def forgetEmpty (s : Server) : Write Unit := do
  unless ← mayBeEmpty.swap false do return
  let empty := (← kept.get).filter fun _ page => page.empty
  for page in empty.values do page.watch.cancel
  lost.modify (empty.keys ++ ·)
  s.settle

/-! ## Giving a page its proof -/

/-- The key of a page that `GET` asks for, unless it cannot have a proof. -/
private def key? (place : Place) (path : Path) (query : String) : Option Key := do
  guard (path.isValid && query.utf8ByteSize ≤ Path.maxSize)
  Key.of? place query

/-- Makes the page, and gives it a proof if queries can make it as well. The result also says whether it has one from the start on. -/
def keep (s : Server) (path : Path) (query : String) : Write (Option (Response × Bool)) := do
  if ← isFull then s.startAgain
  over.set []
  View.Watch.tidy
  let limits ← limits.get
  let start ← System.performanceCounter 0
  let (made?, watch) ← View.Watch.run (s.routes.make path query)
  let some made := made? | return none
  let work : Write Nat := return (← System.performanceCounter 0).toNat - start.toNat
  let some key := key? made.place path made.query | return some (made.response, false)
  if s.isAlways key then return some (made.response, true)
  let read ← watch.size
  if (← work) > limits.work || read > limits.reads then
    suspects.modify (·.insert made.function)
    return some (made.response, false)
  -- Right after an upgrade a larger one would work, and after the next change its visitors could not get it any more.
  checkSize path.toText (.of made.response)
  if let some old := (← kept.get)[key]? then
    old.watch.cancel
    reads.modify (· - old.reads)
  -- What waits for a change holds on to the key only, and not to the text of the page.
  watch.wait do lost.modify (key :: ·)
  s.pages.modify (·.add key made.coverage made.response)
  let isQuick := (← work) ≤ limits.workAgain
  kept.modify (·.insert key { watch, empty := made.empty, again := isQuick && (← unasked.get).contains key, reads := read })
  reads.modify (· + read)
  if made.empty then mayBeEmpty.set true else suspects.modify (·.erase made.function)
  return some (made.response, false)

end Server

/-! ## Pages that are made without a visitor

A message of its own makes them, since the code of a page can fail in ways that no code can catch: a panic, or no more instructions, stack or memory. In
the message that has changed the variable, this would undo the change. -/

/-- The one that is to come: what runs it, when that was begun, its pages, and those of the messages after it. -/
private initialize turn : IO.Ref (Option (Timer × Time × IO.Ref (List Key) × List (List Key))) ← IO.mkRef none

/-- An upgrade has begun. No page of this version is needed any more, and no calls are possible. -/
private initialize stopped : IO.Ref Bool ← IO.mkRef false

/-- What a canister with pages does before an upgrade. -/
def stop : Write Unit := stopped.set true

/-- A path of this page. For the page of all paths below another one, any will do that has no page of its own. -/
private def Key.somePath (key : Key) : Path := if key.place.all then key.place.path ++ ["no such page", "at all"] else key.place.path

namespace Server

/-- Makes these pages, unless they have a proof already, until the message has taken so many instructions, but at least one of them. The result is what is
left. -/
private def makeAll (s : Server) (most : Nat) : List Key → Write (List Key)
  | [] => return []
  | key :: keys => do
    -- Pages that nobody has asked for do not push out others.
    if ← isFull then return []
    let path := key.somePath
    if !(← kept.get).contains key && (!key.place.all || (s.routes.find "GET" path).any (·.1.isRest)) then
      try discard <| s.keep path key.query catch e => print s!"the page {path.toText} cannot be made: {e}"
    if (← System.performanceCounter 0).toNat > most then return keys
    s.makeAll most keys

mutual
/-- Has pages made in a message of its own, and then those in `later`, each list in another one. At the start all pages are made. After a change, those that
are too much work together wait for their visitors. -/
private partial def makeSoon (s : Server) (keys : List Key) (later : List (List Key) := []) (now := true) (isStart := false) : Write Unit := do
  let waiting ← IO.mkRef keys
  let next (later : List (List Key)) (now : Bool) : Write Unit := do if let keys :: later := later then s.makeSoon keys later now isStart
  let make : Async Unit := do
    let limits ← limits.get
    -- Strangers can have asked for so many pages that it takes a billion to free them. These pages have not used it.
    over.set []
    View.Watch.tidy
    let start := (← System.performanceCounter 0).toNat
    let left ← s.makeAll (start + if isStart then limits.workAtStart else limits.workOfAll) (← waiting.get)
    s.renew
    next (if isStart && !left.isEmpty then left :: later else later) true
  let timer ← Timer.Internal.start make (now := now) (afterTrap := do
    -- One of them undoes what the message has done for the others. So the pages of each function get a message of their own, and those of the one that fails
    -- wait for their visitors. They come one after the other: each message sets 44 billion cycles aside while it is open, and many at once would keep the
    -- timers of the author waiting.
    let functions := (← waiting.get).groupByKey fun key => ((s.routes.find "GET" key.somePath).map (·.1.function)).getD ""
    suspects.modify (·.insertMany functions.keys)
    if functions.size > 1 then next (functions.values ++ later) false
    else
      -- The system writes nothing into the log if a message needs too many instructions.
      for function in functions.keys do print s!"the page of `{function}` waits for a visitor, since its code traps or needs too many instructions"
      next later false)
  turn.set (some (timer, ← time, waiting, later))

/-- Has the pages in `again` made right after this message execution. -/
partial def renew (s : Server) : Write Unit := do
  let mut keys ← again.swap []
  if ← stopped.get then return
  if let some (timer, begun, waiting, later) ← turn.get then
    -- A snapshot that is loaded has the queue, but the system's timer may not be set.
    let isInQueue ← TimerQueue.contains timer
    if isInQueue then TimerQueue.awaitTurn
    -- One for all changes in a message is enough.
    let isSet ← timer.isSet
    if isInQueue || isSet && begun == (← time) then return ← waiting.modify (keys ++ ·)
    -- That of an earlier round may never come, if a snapshot has been loaded since. If it does, it makes only the pages that have no proof by then.
    if isSet then keys := keys ++ (← waiting.get) ++ later.flatten
  unless keys.isEmpty do s.makeSoon keys
end

/-- Somebody is about to ask for this address. If a page of this canister is there that has no proof, it gets one now. -/
def expect (s : Server) (address : String) : Write Unit := do
  unless address.startsWith "/" && !address.startsWith "//" do return
  let request : Request := { method := "GET", url := address }
  let some path := request.path? | return
  let some (r, _) := s.routes.find "GET" path | return
  -- Whether the arguments are possible only the page finds out: the author has written what reads them, and that may fail. If a form leads to a page that
  -- fails, each such form would undo the message that makes the other pages again. So after the first time it waits for its visitor.
  if !r.isPage || (← suspects.get).contains r.function then return
  let some key := key? (s.routes.place r path) path (r.coverage.queryText request.parts.2) | return
  unless (← kept.get).contains key || s.isAlways key do again.modify (key :: ·)

end Server

/-! ## At the start -/

/-- What a canister with pages does at its start, before its own code. Pages that are always the same get their proofs now, and those without parameters
a moment later. -/
def start (all : List Route) : Write Unit := do
  let routes := Routes.of all
  if valid : routes.Valid then
    let mut always := Pages.start valid
    let mut others := []
    for r in routes.withoutParameters do
      unless r.isPage do continue
      let some key := Key.of? r.mark "" | continue
      let .ok (.page constant make) := r.code (fun _ => none) { method := "GET", url := "" } | continue
      if !constant || !r.fields.isEmpty then others := key :: others
      else if let some response ← make then
        -- A query can answer with 3 MiB, in which there has to be the proof as well.
        let size := (Reply.of response).size
        if size > 3_130_000 then fail s!"the page {r.function} has {size} bytes with its headers, and a query can answer with 3 MiB at most"
        always := always.add key r.coverage response
    let s : Server := { routes, always, pages := ← CertifiedState.new "http_expr" always }
    server?.set (some s)
    unasked.set (.ofList others)
    View.Watch.afterwards.set fun all => do (if all then s.startAgain else s.settle); s.renew
    unless others.isEmpty do s.makeSoon others (now := false) (isStart := true)
  else fail "the path of a page has too many parts"

end IC.Http.Internal

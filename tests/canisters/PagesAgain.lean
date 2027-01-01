/-
Pages that get a proof without a visitor, code of pages that fails, and strangers who ask for very many pages.
-/
import IC
import Shared.Pages
open IC IC.Http

/-- All pages show it. -/
state n : Nat := 0
state table : Std.TreeMap Nat Nat := {}
state title : String := "a"

/-- How the code of a page can fail, or take more than 100 million instructions. -/
inductive Trouble where
  | error | panic | work | stack | memory | large | slow
  deriving CandidType
/-- Which of the pages `/bad/{i}` fail. `/bad` is the one with the number 0. -/
state troubles : Std.TreeMap Nat Trouble := {}

def steps : Nat → UInt64 → UInt64
  | 0, x => x
  | k + 1, x => steps k (x * 6364136223846793005 + 1442695040888963407)
/-- Each step takes a place on the stack. -/
def deep : Nat → UInt64 → UInt64
  | 0, x => x
  | k + 1, x => deep k (x * 3) + 1

def mayFail (i : Nat) : View Response := do
  let n ← n.get
  match ← troubles.get? i with
  | none => return .text s!"bad {i} {n}"
  | some .error => fail "this page cannot be made"
  | some .panic => panic! "this page"
  | some .work => return .text s!"{steps 9_000_000_000 n.toUInt64}"
  | some .stack => return .text s!"{deep 10_000_000 n.toUInt64}"
  | some .memory => return .text s!"{(Array.replicate 2_000_000_000 n).size}"
  -- A query could send it.
  | some .large => return .text ("".pushn 'x' 2_500_000)
  | some .slow => return .text s!"bad {i} {n} {steps 20_000_000 n.toUInt64}"

@[get "/"] def home : View Response := return .text s!"home {← n.get}"
@[get "/list"] def list (page : Option Nat) : View Response := return .text s!"list {← n.get} {(← table.get).size}, page {page.getD 1}"
/-- At first there is nothing here. -/
@[get "/later"] def later : View (Option Response) := do if (← n.get) == 0 then return none else return some (.text s!"later {← n.get}")
@[get "/users/{name}"] def user (name : String) : View Response := return .text s!"{name} {← n.get}"
/-- Who is a member, and only these have a page here. -/
state members : Std.TreeMap String Nat := {}
@[get "/members/{name}"] def member (name : String) : View (Option Response) := return (← members.get? name).map fun x => .text s!"{name} {x}"
@[get "/entries/{i}"] def entry (i : Nat) : View (Option Response) := return (← table.get? i).map fun x => .text s!"entry {i} is {x}"
/-- It takes more than 100 million instructions. -/
@[get "/slow"] def slow : View Response := do let n ← n.get; return .text s!"slow {n} {steps 20_000_000 n.toUInt64}"
@[get "/bad"] def bad : View Response := mayFail 0
@[get "/bad/{i}"] def badOne (i : Nat) : View Response := mayFail i
/-- It never changes, but there are many of them. -/
@[get "/thanks/{name}"] def thanks (name : String) : Response := .text s!"Thank you, {name}!"
@[get "/titled/{x}"] def titled (x : String) : View Response := return .text s!"{← title.get} {x}"
/-- Numbers that a `Std.HashMap` puts into the same bucket, all of them. Strangers can choose such numbers. -/
def sameBucket (i : Nat) : Nat :=
  let s := i.toUInt64 <<< 20
  let f := s ^^^ (s >>> 16) ^^^ (s >>> 32) ^^^ (s >>> 48)
  (f ^^^ (f >>> 32)).toNat
@[get "/sums/{i}"] def sum (i : Nat) : View Response := do
  let mut sum := 0
  for k in [0:10] do sum := sum + ((← table.get? (sameBucket (10 * i + k))).getD 0)
  return .text s!"sum {i} is {sum}"
@[get "/*"] def missing : View Response := return .text s!"nothing {← n.get}" (status := 404)

/-! ## Functions that need an update call -/

/-- A proof cannot speak of this parameter, as its name has a `_`. -/
@[get "/live/{i}"] def live (i : Nat) (first_name : String) : Update Response := return .text s!"live {i} {first_name}"
@[get "/docs/{name}"] def doc (name : String) : View (Option Response) := do if name == "known" then return some (.text s!"known {← n.get}") else return none
/-- This one is nearer than the page for `/*`. -/
@[get "/docs/*"] def docs (page : Option Nat) : Update Response := return .text s!"docs {← n.get}, {page}"
/-- And this one is for some of its paths only, so others lead to the page for `/*`. -/
@[get "/numbers/{i}/*"] def below (i : Nat) : View Response := return .text s!"below {i} {← n.get}"
@[get "/numbers/{i}/{k}"] def number (i : String) (k : Nat) : View (Option Response) := do
  if k == 0 then return none else return some (.text s!"number {i} {k} {← n.get}")

/-! ## Forms that lead to a page -/

@[post "/"] def add : Update Response := do n.modify (· + 1); return .redirect "/"
@[post "/users/{name}"] def addFor (name : String) : Update Response := do n.modify (· + 1); return .redirect url!"/users/{name}"
@[post "/entries/{i}"] def addTo (i : Nat) : Update Response := do table.insert i ((← table.get? i).getD 0 + 1); n.modify (· + 1); return .redirect url!"/entries/{i}"
@[post "/slow"] def addSlow : Update Response := do n.modify (· + 1); return .redirect "/slow"
@[post "/thanks/{name}"] def addThanks (name : String) : Update Response := do n.modify (· + 1); return .redirect url!"/thanks/{name}"
@[post "/bad/{i}"] def addBad (i : Nat) : Update Response := do n.modify (· + 1); return .redirect (if i == 0 then "/bad" else url!"/bad/{i}")
/-- It waits before it leads to the page. -/
@[post "/wait/{i}"] def addLater (i : Nat) : Update Response := do
  n.modify (· + 1)
  discard <| await Management.rawRand
  table.insert i 7
  return .redirect url!"/bad/{i}"

/-! ## Methods -/

/-- At first, a message makes only one page, and another one goes on. After an upgrade, one makes them all. -/
@[canister_init] def begin : Init Unit := Http.Internal.limits.modify ({ · with workAtStart := 1 })
@[update] def change : Update Unit := n.modify (· + 1)
@[update] def changeTwice : Update Unit := do n.modify (· + 1); n.modify (· + 1)
/-- The second change is in another message. -/
@[update] def changeLater : Update Unit := do n.modify (· + 1); discard <| await Management.rawRand; n.modify (· + 1)
/-- The change is in the clean-up after a trap, where the system allows no calls. -/
@[update] def changeAtLast : Update Unit := do
  try discard <| await Management.rawRand; panic! "a trap" finally n.modify (· + 1)
/-- And in this hook it allows none either. -/
@[pre_upgrade] def beforeUpgrade : PreUpgrade Unit := n.modify (· + 1)
/-- A change of the whole map. -/
@[update] def emptyTable : Update Unit := table.set {}
@[update] def setTrouble (i : Nat) (trouble : Option Trouble) : Update Unit := match trouble with
  | some t => troubles.insert i t
  | none => troubles.erase i
@[query] def value : Query Nat := n.get
/-- Takes a quarter of a round. -/
@[update] def burn : Update Unit := do
  let start ← instructionCounter
  while (← instructionCounter) < start + 1_000_000_000 do discard <| time
/-- Keeps the canister busy with calls to itself. -/
@[update] def keepBusy (calls : Nat) : Update Unit := do for _ in [0:calls] do (call (← canisterSelf) "burn" () : Call Unit).send

/-- A timer of the author's, which goes on whatever the pages do. -/
state ticks : Nat := 0
@[every seconds 1] def tick : Async Unit := ticks.modify (· + 1)
@[query] def ticked : Query Nat := ticks.get

/-! ## Strangers -/

/-- Eight names that leave the way to the name `aaa…` after `k` letters, each at another bit. -/
def neighbours (k : Nat) : List String :=
  let start := "".pushn 'a' k
  (start :: [64, 32, 16, 8, 4, 2, 1].map fun bit => start.push (Char.ofNat (97 ^^^ bit))).filter (· != "")
@[update] def ask (start : String) (first last : Nat) : Update Unit := do
  for k in [first:last] do for name in neighbours k do Shared.ask (start ++ Path.encode name)
@[update] def addMember (name : String) : Update Unit := members.insert name 0
@[update] def askTitled (first last : Nat) : Update Unit := do for x in [first:last] do Shared.ask s!"/titled/{x}"
/-- The most instructions that one of these visits takes. -/
@[update] def askSums (first last : Nat) : Update Nat := do
  let mut most := 0
  for i in [first:last] do
    let before ← instructionCounter
    Shared.ask s!"/sums/{i}"
    most := max most ((← instructionCounter) - before)
  return most

/-- Nobody else may order while this waits. The clean-up after the trap changes what very many pages show, and gives the lock back. -/
state locked : Bool := false
/-- How many instructions that change took. -/
state cleanUp : Nat := 0
@[update] def order : Update Unit := do
  if ← locked.get then fail "somebody else is ordering"
  locked.set true
  try
    discard <| await Management.rawRand
    panic! "a mistake"
  finally
    let before ← instructionCounter
    title.modify (· ++ "!")
    cleanUp.set ((← instructionCounter) - before)
    locked.set false
@[query] def isLocked : Query Bool := locked.get
@[query] def cleanUpWork : Query Nat := cleanUp.get
/-- How many instructions a change takes that so many pages show. -/
@[update] def setTitle (text : String) : Update Nat := do title.set text; instructionCounter
/-- The same in a message that has used so many instructions before. -/
@[update] def setTitleLate (text : String) (before : Nat) : Update Nat := do
  while (← instructionCounter) < before do discard <| time
  return (← setTitle text) - before

export_canister

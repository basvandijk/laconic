import IC.Principal

/-!
Writing Candid values. Every function here appends to a byte array, which is its last
argument, so that a message is written into one array from its start to its end.
-/

namespace IC.Candid

/-- The `count` lowest digits of `n` to the base 128, the lowest first. All of them but the
last are marked as having a successor, and that one too unless `last`. A long number is
split in halves: taking digit after digit from it takes quadratic time. -/
def pushDigits (n count : Nat) (last : Bool) (bs : ByteArray) : ByteArray :=
  if _ : count ≤ 8 then small count n.toUInt64 bs
  else
    let low := count / 2
    let high := n >>> (7 * low)
    -- What is left of `n` is `n % 128 ^ low`. But in a canister `%` takes quadratic time.
    pushDigits high (count - low) last (pushDigits (n - high <<< (7 * low)) low false bs)
termination_by count
where
  small : Nat → UInt64 → ByteArray → ByteArray
    | 0, _, bs => bs
    | 1, n, bs => bs.push (if last then n.toUInt8 &&& 127 else n.toUInt8 ||| 128)
    | k + 1, n, bs => small k (n >>> 7) (bs.push (n.toUInt8 ||| 128))

/-- The bits that `n` takes: 0 for 0. -/
def bitLength (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

/-- All digits of `n`, the last of which is below `limit`. If `flip` is 127, those of `n`'s complement. -/
def pushShort (limit : UInt64) (positive : 0 < limit) (flip : UInt8) (n : UInt64) (bs : ByteArray) : ByteArray :=
  if n < limit then bs.push (n.toUInt8 ^^^ flip)
  else pushShort limit positive flip (n >>> 7) (bs.push ((n.toUInt8 ^^^ flip) ||| 128))
termination_by n.toNat
decreasing_by simp_all [UInt64.lt_iff_toNat_lt, Nat.shiftRight_eq_div_pow]; omega

/-- Unsigned LEB128. -/
def pushNat (n : Nat) (bs : ByteArray) : ByteArray :=
  let low := n.toUInt64
  if low.toNat = n then pushShort 128 (by decide) 0 low bs else pushDigits n (n.log2 / 7 + 1) true bs

/-- Signed LEB128. -/
def pushInt (i : Int) (bs : ByteArray) : ByteArray :=
  match i with
  | .ofNat n =>
    let low := n.toUInt64
    if low.toNat = n then pushShort 64 (by decide) 0 low bs else pushDigits n (bitLength n / 7 + 1) true bs
  -- `-(m + 1)` is the complement of `m`.
  | .negSucc m =>
    let low := m.toUInt64
    if low.toNat = m then pushShort 64 (by decide) 127 low bs
    else
      let count := bitLength m / 7 + 1
      pushDigits (1 <<< (7 * count) - 1 - m) count true bs

def pushUInt16 (n : UInt16) (bs : ByteArray) : ByteArray := (bs.push n.toUInt8).push (n >>> 8).toUInt8

def pushUInt32 (n : UInt32) (bs : ByteArray) : ByteArray :=
  (((bs.push n.toUInt8).push (n >>> 8).toUInt8).push (n >>> 16).toUInt8).push (n >>> 24).toUInt8

def pushUInt64 (n : UInt64) (bs : ByteArray) : ByteArray :=
  pushUInt32 (n >>> 32).toUInt32 (pushUInt32 n.toUInt32 bs)

def pushBlob (data : ByteArray) (bs : ByteArray) : ByteArray := pushNat data.size bs ++ data

def pushText (text : String) (bs : ByteArray) : ByteArray := pushBlob text.toUTF8 bs

def pushPrincipal (p : Principal) (bs : ByteArray) : ByteArray := pushBlob p.bytes (bs.push 1)

/-- Appends each element. `Array.foldl` would be a loop in the copies that the compiler makes of this function for each `element`
that it knows. But it does not see into every instance (see `CandidType.via.missing`). Then this function itself runs, and in it
`foldl` would call itself once for each element, through the closures of a monad. -/
@[specialize] def pushEach (element : α → ByteArray → ByteArray) (xs : Array α) (bs : ByteArray) : ByteArray := go 0 bs
where
  @[specialize] go (i : USize) (bs : ByteArray) : ByteArray :=
    if h : i < xs.usize then
      go (i + 1) (element (xs.uget i (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.1 h) (by simp [Array.usize, Nat.mod_le]))) bs)
    else bs
  termination_by xs.usize.toNat - i.toNat
  decreasing_by
    have h := USize.lt_iff_toNat_lt.1 h
    rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h xs.usize.toNat_lt_size)]; omega

/-- A size, then the elements. -/
@[specialize] def pushArray (element : α → ByteArray → ByteArray) (xs : Array α) (bs : ByteArray) : ByteArray :=
  pushEach element xs (pushNat xs.size bs)

@[specialize] def pushList (element : α → ByteArray → ByteArray) (xs : List α) (bs : ByteArray) : ByteArray :=
  xs.foldl (fun bs x => element x bs) (pushNat xs.length bs)

end IC.Candid

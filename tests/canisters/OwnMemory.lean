import IC
open IC

/-! A canister without `state`, whose stable memory is not divided into regions. -/

/-- Each call takes one page more. -/
@[update] def put (data : ByteArray) : Update Unit := do
  discard <| System.stableGrow 1
  System.stableWrite 0 data 0 data.size.toUInt64

@[query] def look (size : UInt64) : Query ByteArray := System.stableRead 0 size

export_canister

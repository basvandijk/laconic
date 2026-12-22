import IC
open IC

/-! A canister without `state`, whose stable memory is not divided into regions. -/

@[update] def put (data : ByteArray) : Update Unit := do
  if (← System.stableSize) == 0 then discard <| System.stableGrow 1
  System.stableWrite 0 data 0 data.size.toUInt64

@[query] def look (size : UInt64) : Query ByteArray := System.stableRead 0 size

export_canister

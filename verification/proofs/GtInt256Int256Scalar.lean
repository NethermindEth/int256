import Extracted
import Nethermind.Int256.Refinement
import Nethermind.Int256.Signed
import Nethermind.Int256.Steps
import UInt256.Methods.Equality.WideEquality

namespace Int256Proof.Compare.GtInt256Int256
open CIL.Safety UInt256Model.Safety UInt256Proof.WideEquality

bind_entry entry (memory : Memory) (left right : Reference) (formed : memory.WellFormed) :=
  Extracted.method1 with [.reference (.address left), .reference (.address right)] from memory allocating formed

set_option maxHeartbeats 1000000 in
theorem lessThan_correctness : (readOnlyPair (fun a b => .i32 (if a.toInt < b.toInt then 1 else 0)) Extracted.program).Holds
    Extracted.program 1 := by
  int256_signed_ladder

/-- `x > y` calls `y < x`; finite return and caller memory unchanged. -/
theorem scalar_correctness : (readOnlyPair (fun a b => .i32 (if a.toInt > b.toInt then 1 else 0)) Extracted.program).Holds
    Extracted.program 0 := by
  wide_forward lessThan_correctness

/-- The published `Nethermind.Int256.Contracts.signedGreaterThan`. -/
theorem export_correctness : Nethermind.Int256.Contracts.signedGreaterThan.Holds Extracted.program 0 :=
  Nethermind.Int256.Refinement.predicate (by decide +kernel) scalar_correctness

end Int256Proof.Compare.GtInt256Int256

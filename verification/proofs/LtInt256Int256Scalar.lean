import Extracted
import Nethermind.Int256.Refinement
import Nethermind.Int256.Signed
import Nethermind.Int256.Steps
import UInt256.Methods.Equality.WideEquality

namespace Int256Proof.Compare.LtInt256Int256
open CIL.Safety UInt256Model.Safety

bind_entry entry (memory : Memory) (left right : Reference) (formed : memory.WellFormed) :=
  Extracted.method0 with [.reference (.address left), .reference (.address right)] from memory allocating formed

set_option maxHeartbeats 1000000 in
/-- Signed `Int256 < Int256`: the top limbs compare as `long` and the rest unsigned, which is
    two's-complement order; finite return and caller memory unchanged. -/
theorem scalar_correctness : (readOnlyPair (fun a b => .i32 (if a.toInt < b.toInt then 1 else 0)) Extracted.program).Holds
    Extracted.program 0 := by
  int256_signed_ladder

/-- The published `Nethermind.Int256.Contracts.signedLessThan`. -/
theorem export_correctness : Nethermind.Int256.Contracts.signedLessThan.Holds Extracted.program 0 :=
  Nethermind.Int256.Refinement.predicate (by decide +kernel) scalar_correctness

end Int256Proof.Compare.LtInt256Int256

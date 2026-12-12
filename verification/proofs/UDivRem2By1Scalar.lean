import Extracted
import UInt256.Safety.DivisionKernels

namespace Int256Proof.UDivRem2By1
open CIL.Safety UInt256Model.Safety UInt256Proof.Multiply UInt256Proof.Division Nethermind.Int256.Division

bind_method mul64 mul64Body := "System.UInt64 Nethermind.Int256.UInt256::Multiply64(System.UInt64,System.UInt64,System.UInt64&)"

theorem mul64_holds : multiply64.Holds Extracted.program mul64 := by
  rintro ⟨a, b, low⟩ m ⟨formed, writable⟩
  cil_contract_steps []
  cil_contract_returns

bind_entry entry (memory : Memory) (uh v d ul : BitVec 64) (rem : Reference) (wellFormed : memory.WellFormed) :=
  Extracted.method0 with [.scalar (.i64 uh), .scalar (.i64 v), .scalar (.i64 d), .scalar (.i64 ul),
    .reference (.address rem)] from memory allocating wellFormed

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
/-- For a normalised divisor above `uh` and its reciprocal, `UDivRem2By1` returns the quotient of
    `uh·2^64 + ul` and stores the remainder to `rem`. -/
theorem scalar_correctness : udivRem2By1.Holds Extracted.program 0 := by
  udiv_proof entry mul64_holds

end Int256Proof.UDivRem2By1

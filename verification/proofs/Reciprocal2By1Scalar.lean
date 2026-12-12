import Extracted
import UInt256.Safety.ReciprocalKernel

namespace Int256Proof.Reciprocal2By1
open CIL.Safety UInt256Model.Safety UInt256Proof.Multiply UInt256Proof.Division Nethermind.Int256.Division

/-- `reciprocal2By1`'s precondition is met by a normalised divisor in a memory with no statics yet. -/
example : (reciprocal2By1 Extracted.program).pre 0x8000000000000001#64 (fixtureMemory 8 []) :=
  ⟨fixtureMemory_wellFormed 8 _, fixtureMemory_staticWorld_compatible 8 _ _, by decide⟩

bind_method mul64 mul64Body := "System.UInt64 Nethermind.Int256.UInt256::Multiply64(System.UInt64,System.UInt64,System.UInt64&)"

theorem mul64_holds : multiply64.Holds Extracted.program mul64 := by
  rintro ⟨a, b, low⟩ m ⟨formed, writable⟩
  cil_contract_steps []
  cil_contract_returns

reciprocal_proofs 0 Extracted.method0

theorem scalar_correctness : (reciprocal2By1 Extracted.program).Holds Extracted.program 0 := recip_holds

end Int256Proof.Reciprocal2By1

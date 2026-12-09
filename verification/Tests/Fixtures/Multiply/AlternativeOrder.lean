import Extracted
import UInt256.Safety.MultiplyMethodContract

namespace UInt256Proof.Multiply.FixtureAlternative
open CIL.Safety UInt256Model.Safety UInt256Proof.Multiply
set_option maxHeartbeats 1000000

multiply_proofs product4x4_swap

theorem correctness : (wrappingBinary (· * ·) Extracted.program).Holds Extracted.program 0 :=
  multiply_holds

end UInt256Proof.Multiply.FixtureAlternative

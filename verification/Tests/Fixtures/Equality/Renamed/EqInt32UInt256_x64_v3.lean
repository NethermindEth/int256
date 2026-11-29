import Extracted
import UInt256.Methods.Equality.PrimitiveSteps

namespace EqualityFixture
open CIL.Safety UInt256Model.Safety

prim_eq_vector_route "System.Boolean Nethermind.Int256.UInt256::RewrittenEquals(Nethermind.Int256.UInt256&,System.UInt32)"
  "System.Boolean Nethermind.Int256.UInt256::RewrittenVector(Nethermind.Int256.UInt256&,System.UInt32)" CIL.Value.i32 32
prim_eq_forwarded "System.Boolean Nethermind.Int256.UInt256::Equals(System.UInt32)" CIL.Value.i32 core_holds
prim_eq_signed "System.Boolean Nethermind.Int256.UInt256::Equals(System.Int32)" CIL.Value.i32 forward_holds

/-- Renamed fixture for EqInt32UInt256 on x64-v3, stated with the production contract. -/
theorem correct : (readOnlyScalar true CIL.Value.i32
      (fun input word => .i32 (if (!decide (word.toInt < 0) && decide (input = BitVec.ofNat 256 word.toNat)) != false then 1 else 0))
    Extracted.program).Holds Extracted.program 0 := by
  prim_eq_forward equals_holds

end EqualityFixture

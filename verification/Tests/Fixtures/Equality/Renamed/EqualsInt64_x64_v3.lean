import Extracted
import UInt256.Methods.Equality.PrimitiveSteps

namespace EqualityFixture
open CIL.Safety UInt256Model.Safety

equality_vector_route "System.Boolean Nethermind.Int256.UInt256::RewrittenEquals(Nethermind.Int256.UInt256&,System.UInt64)"
  "System.Boolean Nethermind.Int256.UInt256::RewrittenVector(Nethermind.Int256.UInt256&,System.UInt64)" CIL.Value.i64 64
equality_forwarded "System.Boolean Nethermind.Int256.UInt256::Equals(System.UInt64)" CIL.Value.i64 core_holds
equality_signed "System.Boolean Nethermind.Int256.UInt256::Equals(System.Int64)" CIL.Value.i64 forward_holds

/-- Renamed fixture for EqualsInt64 on x64-v3, stated with the production contract. -/
theorem correct : (readOnlyScalar false CIL.Value.i64
      (fun input word => .i32 (if (!decide (word.toInt < 0) && decide (input = BitVec.ofNat 256 word.toNat)) != false then 1 else 0))
    Extracted.program).Holds Extracted.program 0 :=
  equals_holds

end EqualityFixture

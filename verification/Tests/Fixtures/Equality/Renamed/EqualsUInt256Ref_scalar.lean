import Extracted
import UInt256.Methods.Equality.PrimitiveSteps
import UInt256.Methods.Equality.WideEquality

namespace EqualityFixture
open CIL.Safety UInt256Model.Safety

/-- The xor-or limb reduction is zero exactly when the two values are equal. -/
theorem method2_correctness : (readOnlyPair (fun a b => .i32 (if a = b then 1 else 0)) Extracted.program).Holds
    Extracted.program 2 := by
  prim_eq_scalar_leaf

theorem method1_correctness : (readOnlyPair (fun a b => .i32 (if a = b then 1 else 0)) Extracted.program).Holds
    Extracted.program 1 := by
  wide_forward method2_correctness

/-- Renamed equality helpers meet the production contract: reference equality, finite return, caller memory unchanged. -/
theorem correct : (readOnlyPair (fun a b => .i32 (if a = b then 1 else 0)) Extracted.program).Holds
    Extracted.program 0 := by
  wide_forward method1_correctness

end EqualityFixture

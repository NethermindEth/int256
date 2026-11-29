import Extracted
import UInt256.Methods.Equality.PrimitiveSteps
import UInt256.Methods.Equality.WideEquality

namespace UInt256Proof.Equality
open CIL.Safety UInt256Model.Safety

/-- The xor-or limb reduction is zero exactly when the two values are equal. -/
theorem InequalityScalar.method3_correctness : (readOnlyPair (fun a b => .i32 (if a = b then 1 else 0)) Extracted.program).Holds
    Extracted.program 3 := by
  prim_eq_scalar_leaf

theorem InequalityScalar.method2_correctness : (readOnlyPair (fun a b => .i32 (if a = b then 1 else 0)) Extracted.program).Holds
    Extracted.program 2 := by
  wide_forward InequalityScalar.method3_correctness

theorem InequalityScalar.method1_correctness : (readOnlyPair (fun a b => .i32 (if a = b then 1 else 0)) Extracted.program).Holds
    Extracted.program 1 := by
  wide_forward InequalityScalar.method2_correctness

/-- Reference inequality of the initial UInt256 values, with finite return and caller memory unchanged. -/
theorem scalar_inequality_correctness : (readOnlyPair (fun a b => .i32 (if a ≠ b then 1 else 0)) Extracted.program).Holds
    Extracted.program 0 := by
  wide_forward InequalityScalar.method1_correctness

end UInt256Proof.Equality

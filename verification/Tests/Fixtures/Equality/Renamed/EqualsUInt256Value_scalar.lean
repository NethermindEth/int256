import Extracted
import UInt256.Methods.Equality.PrimitiveSteps
import UInt256.Methods.Equality.WideEquality

namespace EqualityFixture
open CIL.Safety UInt256Model.Safety

/-- The xor-or limb reduction is zero exactly when the two values are equal. -/
theorem method3_correctness : (readOnlyPair (fun a b => .i32 (if a = b then 1 else 0)) Extracted.program).Holds
    Extracted.program 3 := by
  prim_eq_scalar_leaf

theorem method2_correctness : (readOnlyPair (fun a b => .i32 (if a = b then 1 else 0)) Extracted.program).Holds
    Extracted.program 2 := by
  wide_forward method3_correctness

theorem method1_correctness : (readOnlyPair (fun a b => .i32 (if a = b then 1 else 0)) Extracted.program).Holds
    Extracted.program 1 := by
  wide_forward method2_correctness

bind_entry valueEntry (memory : Memory) (this : Reference) (v : BitVec 256) (formed : memory.WellFormed) :=
  Extracted.method0 with [.reference (.address this), .scalar (valueEncoding v)] from memory allocating formed

/-- Renamed by-value equality helpers meet the production contract: receiver equality, finite return, caller memory unchanged. -/
theorem correct : (readOnlyScalar false valueEncoding (fun a b => .i32 (if a = b then 1 else 0)) Extracted.program).Holds
    Extracted.program 0 := by
  wide_value method1_correctness

end EqualityFixture

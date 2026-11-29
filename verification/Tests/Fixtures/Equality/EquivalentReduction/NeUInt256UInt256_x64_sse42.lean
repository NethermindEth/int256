import Extracted
import UInt256.Methods.Equality.WideEquality

namespace EqualityFixture
open CIL.Safety UInt256Model.Safety UInt256Proof.WideComparison

bind_entry leafEntry (memory : Memory) (left right : Reference) (formed : memory.WellFormed) :=
  Extracted.method3 with [.reference (.address left), .reference (.address right)] from memory allocating formed

theorem leaf : (readOnlyPair (fun a b => .i32 (if a = b then 1 else 0)) Extracted.program).Holds
    Extracted.program 3 := by
  wide_sse_leaf

theorem equals : (readOnlyPair (fun a b => .i32 (if a = b then 1 else 0)) Extracted.program).Holds
    Extracted.program 2 := by
  wide_forward leaf

theorem equality : (readOnlyPair (fun a b => .i32 (if a = b then 1 else 0)) Extracted.program).Holds
    Extracted.program 1 := by
  wide_forward equals

/-- The equivalent reduction meet the production contract on x64-sse42: the operation's flag, finite return, caller memory unchanged. -/
theorem correct : (readOnlyPair (fun a b => .i32 (if a ≠ b then 1 else 0)) Extracted.program).Holds Extracted.program 0 := by
  wide_forward equality

end EqualityFixture

import Extracted
import UInt256.Methods.Equality.WideEquality

namespace EqualityFixture
open CIL.Safety UInt256Model.Safety UInt256Proof.WideComparison

bind_entry leafEntry (memory : Memory) (left right : Reference) (formed : memory.WellFormed) :=
  Extracted.method1 with [.reference (.address left), .reference (.address right)] from memory allocating formed

theorem leaf : (readOnlyPair (fun a b => .i32 (if a = b then 1 else 0)) Extracted.program).Holds
    Extracted.program 1 := by
  wide_vector_leaf

/-- The equivalent reduction meet the production contract on x64-v3: the operation's flag, finite return, caller memory unchanged. -/
theorem correct : (readOnlyPair (fun a b => .i32 (if a = b then 1 else 0)) Extracted.program).Holds Extracted.program 0 := by
  wide_forward leaf

end EqualityFixture

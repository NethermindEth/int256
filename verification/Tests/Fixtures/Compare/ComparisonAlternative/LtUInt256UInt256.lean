import Extracted
import UInt256.Methods.Equality.WideEquality

namespace CompareFixture
open CIL.Safety UInt256Model.Safety

/-- The strict-less then strict-greater limb ladder is unsigned 256-bit less-than. -/
theorem method3_correctness : (readOnlyPair (fun a b => .i32 (if a.toNat < b.toNat then 1 else 0)) Extracted.program).Holds
    Extracted.program 3 := by
  wide_ladder

theorem method2_correctness : (readOnlyPair (fun a b => .i32 (if a.toNat < b.toNat then 1 else 0)) Extracted.program).Holds
    Extracted.program 2 := by
  wide_forward method3_correctness

bind_entry helperEntry (memory : Memory) (left right : Reference) (formed : memory.WellFormed) :=
  Extracted.method1 with [.reference (.address left), .reference (.address right)] from memory allocating formed

/-- The helper's vector locals are allocated and retired, so caller memory is unchanged. -/
theorem method1_correctness : (readOnlyPair (fun a b => .i32 (if b.toNat < a.toNat then 1 else 0)) Extracted.program).Holds
    Extracted.program 1 := by
  wide_helper method2_correctness

/-- The production contract holds for the alternative ladder: unsigned less-than, finite return, caller memory unchanged. -/
theorem correct : (readOnlyPair (fun a b => .i32 (if a.toNat < b.toNat then 1 else 0)) Extracted.program).Holds
    Extracted.program 0 := by
  wide_forward method1_correctness

end CompareFixture

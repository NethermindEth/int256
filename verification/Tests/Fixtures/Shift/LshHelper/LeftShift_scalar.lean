import Extracted
import UInt256.Methods.Shift.MethodSteps

namespace UInt256Proof.Shift.Fixture
open CIL.Safety UInt256Model.Safety UInt256Proof.Shift.Safety

theorem word_count_holds : wordCountContract.Holds Extracted.program 3 := by
  shift_word_count

theorem word_holds : wordContract.Holds Extracted.program 2 := by
  limbs_store_scalar

bind_entry entry (memory : Memory) (input output : Reference) (count : BitVec 32)
    (wellFormed : memory.WellFormed) := Extracted.method1
  with [.reference (.address input), .scalar (.i32 count), .reference (.address output)] from memory
  allocating wellFormed

theorem shift_holds : (shiftOut .left Extracted.program).Holds Extracted.program 1 := by
  shift_out_counted .left

/-- The whole-limb count is a call to a compiled `count >> 6` helper. -/
theorem correctness : (shiftOut .left Extracted.program).Holds Extracted.program 0 := by
  shift_forward .left shift_holds

end UInt256Proof.Shift.Fixture

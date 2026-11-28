import Extracted
import UInt256.Methods.Shift.MethodSteps

namespace UInt256Proof.Shift.Fixture
open CIL.Safety UInt256Model.Safety UInt256Proof.Shift.Safety

theorem word_count_holds : wordCountContract.Holds Extracted.program 2 := by
  shift_word_count

theorem word_holds : wordContract.Holds Extracted.program 1 := by
  shift_store_scalar

bind_entry entry (memory : Memory) (input output : Reference) (count : BitVec 32)
    (wellFormed : memory.WellFormed) := Extracted.method0
  with [.reference (.address input), .scalar (.i32 count), .reference (.address output)] from memory
  allocating wellFormed

/-- The whole-limb count is a call to a compiled `count >> 6` helper. -/
theorem correctness : (shiftOut .left Extracted.program).Holds Extracted.program 0 := by
  shift_out_counted .left

end UInt256Proof.Shift.Fixture

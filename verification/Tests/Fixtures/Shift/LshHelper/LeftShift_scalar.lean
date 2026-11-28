import Extracted
import UInt256.Methods.Shift.MethodSteps
import CIL.Safety.Forwarders

namespace UInt256Proof.Shift.Fixture
open CIL.Safety UInt256Model.Safety UInt256Proof.Shift.Safety

theorem word_count_holds : wordCountContract.Holds Extracted.program 3 := by
  shift_word_count

theorem word_holds : wordContract.Holds Extracted.program 2 := by
  shift_store_scalar

bind_entry entry (memory : Memory) (input output : Reference) (count : BitVec 32)
    (wellFormed : memory.WellFormed) := Extracted.method1
  with [.reference (.address input), .scalar (.i32 count), .reference (.address output)] from memory
  allocating wellFormed

theorem shift_holds : (shiftOut .left Extracted.program).Holds Extracted.program 1 := by
  shift_out_counted .left

/-- The whole-limb count is a call to a compiled `count >> 6` helper. -/
theorem correctness : (shiftOut .left Extracted.program).Holds Extracted.program 0 :=
  shift_holds.forward (forwarded := (shiftOut .left Extracted.program).args) (loads := [0, 1, 2]) rfl rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ => rfl) (fun _ _ _ => plainLoads_unchanged (by decide) _)
    (fun _ _ _ _ member => .inl member) (fun _ _ _ => rfl) (fun _ _ _ _ _ => trivial)

end UInt256Proof.Shift.Fixture

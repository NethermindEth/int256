import Extracted
import UInt256.Methods.Subtract.VectorMethodSteps

namespace UInt256Proof.Fixture.Reporting.SubtractUnderflow_x64_v3_EquivalentMask
open CIL.Safety UInt256Model.Safety UInt256Proof.SubtractVector

bind_callee implIndex implBody := call 3 from Extracted.method0
bind_callee lookupIndex lookupBody := call 0 from implBody

theorem lookup_holds : (lookupContract cascadeTable Extracted.program).Holds Extracted.program lookupIndex := by
  subtract_lookup

bind_entry entry (memory : Memory) (left right output : Reference) (wellFormed : memory.WellFormed) := implBody
  with [.reference (.address left), .reference (.address right), .reference (.address output)] from memory
  allocating wellFormed

-- `BitVec.ofInt_natCast` (cil_side) normalizes the `Unsafe.Add` offset out of the form `table_row` states.
attribute [-cil_side] BitVec.ofInt_natCast in
set_option maxHeartbeats 1000000 in
theorem impl_holds : (reportingBinary (· - ·) (fun l r => decide (l.toNat < r.toNat)) Extracted.program).Holds
    Extracted.program implIndex := by
  subtract_impl [blend_incoming] [blend_incoming'] []

/-- The incoming borrows come from a zero blend instead of an and-mask; the body is five instructions shorter. -/
theorem correctness : (reportingBinary (· - ·) (fun left right => decide (left.toNat < right.toNat))
    Extracted.program).Holds Extracted.program 0 := by
  subtract_report

end UInt256Proof.Fixture.Reporting.SubtractUnderflow_x64_v3_EquivalentMask

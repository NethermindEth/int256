import Extracted
import UInt256.Methods.AddSubtract.VectorAdd

namespace UInt256Proof.Fixture.Reporting.AddOverflow_x64_v3_EquivalentMask
open CIL.Safety CIL.Vector UInt256Model.Safety UInt256Proof.Add.Safety UInt256Proof.Add.Vector256 UInt256Proof.SubtractVector
  UInt256Proof.AddVector

bind_callee prepareIndex prepareBody := call 7 from Extracted.method0
bind_callee finishIndex finishBody := call 4 from Extracted.method0
bind_callee lookupIndex lookupBody := call 0 from finishBody

theorem lookup_holds : (lookupContract cascadeTable Extracted.program).Holds Extracted.program lookupIndex := by
  subtract_lookup

bind_entry prepareEntry (memory : Memory) (left right output result mask incoming full : Reference)
    (wellFormed : memory.WellFormed) :=
  prepareBody with [.reference (.address left), .reference (.address right), .reference (.address output),
    .reference (.address result), .reference (.address mask), .reference (.address incoming), .reference (.address full)]
  from memory allocating wellFormed

set_option maxHeartbeats 4000000 in
theorem prepare_holds : prepareContract.Holds Extracted.program prepareIndex := by
  add_prepare [masked_carry, generatedCarry, incomingCarry]

bind_entry finishEntry (memory : Memory) (result mask full : BitVec 256) (output : Reference)
    (wellFormed : memory.WellFormed) :=
  finishBody with [.scalar (.v256 result), .scalar (.v256 mask), .scalar (.v256 full), .reference (.address output)]
  from memory allocating wellFormed

-- `BitVec.ofInt_natCast` (cil_side) normalizes the `Unsafe.Add` offset out of the form `table_row` states.
attribute [-cil_side] BitVec.ofInt_natCast in
theorem finish_holds : (finishContract Extracted.program).Holds Extracted.program finishIndex := by
  add_finish

bind_entry entry (memory : Memory) (left right output : Reference) (wellFormed : memory.WellFormed) :=
  Extracted.method0 with [.reference (.address left), .reference (.address right), .reference (.address output)]
  from memory allocating wellFormed

set_option maxHeartbeats 4000000 in
/-- PrepareAdd masks the permuted carries with a constant lane vector instead of a zero blend. -/
theorem correctness : (reportingBinary (· + ·) (fun left right => decide (2^256 ≤ left.toNat + right.toNat))
    Extracted.program).Holds Extracted.program 0 := by
  add_reporting

end UInt256Proof.Fixture.Reporting.AddOverflow_x64_v3_EquivalentMask

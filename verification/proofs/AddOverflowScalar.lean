import Extracted
import UInt256.Methods.AddSubtract.ScalarSteps

namespace UInt256Proof.Add
open CIL.Safety UInt256Model.Safety UInt256Proof.AddSubtractScalar

bind_callee scalarIndex scalarBody := call 4 from Extracted.method0
bind_callee carryIndex carryBody := call 4 from scalarBody [0]
bind_callee operandIndex operandBody := call 3 from scalarBody [0]
bind_callee storeIndex storeBody := call 5 from scalarBody

bind_entry carryEntry (memory : Memory) (x y : BitVec 64) (carry sum : Reference) (wellFormed : memory.WellFormed) :=
  carryBody with [.scalar (.i64 x), .scalar (.i64 y), .reference (.address carry), .reference (.address sum)]
  from memory allocating wellFormed
bind_entry operandEntry (memory : Memory) (source : Reference) (word : BitVec 64) (output : Reference)
    (wellFormed : memory.WellFormed) :=
  operandBody with [.reference (.address source), .scalar (.i64 word), .reference (.address output)]
  from memory allocating wellFormed
bind_entry scalarEntry (memory : Memory) (left right output : Reference) (detect : BitVec 32) (wellFormed : memory.WellFormed) :=
  scalarBody with [.reference (.address left), .reference (.address right), .reference (.address output), .scalar (.i32 detect)]
  from memory allocating wellFormed simplifying [makeLocal_reference_null]
-- The ExpandedHardware variant puts several hundred dead instructions in front of the call.
set_option maxRecDepth 100000 in
bind_entry entry (memory : Memory) (left right output : Reference) (wellFormed : memory.WellFormed) :=
  Extracted.method0 with [.reference (.address left), .reference (.address right), .reference (.address output)]
  from memory allocating wellFormed

theorem carry_holds : (stepContract (fun x y c => x + y + c) carryOut).Holds Extracted.program carryIndex := by
  add_carry []

theorem store_holds : (limbStore (storesLastFirst storeBody)).Holds Extracted.program storeIndex := by
  limb_store

set_option maxHeartbeats 1000000 in
theorem operand_holds : (operandContract (· + ·) addFlag).Holds Extracted.program operandIndex := by
  add_operand

set_option maxHeartbeats 4000000 in
theorem scalar_holds (detect : BitVec 32) : (binaryHelper (· + ·) addFlag (some detect)).Holds Extracted.program scalarIndex := by
  add_scalar

set_option maxHeartbeats 1000000 in
/-- Scalar `AddOverflow`: the exact unsigned carry and the wrapping sum of the initial operands. -/
theorem overflow_scalar_correctness : (reportingBinary (fun left right => left + right)
    (fun left right => decide (2^256 ≤ left.toNat + right.toNat)) Extracted.program).Holds Extracted.program 0 := by
  scalar_entry scalar_holds 1

end UInt256Proof.Add

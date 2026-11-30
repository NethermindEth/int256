import Extracted
import UInt256.Methods.AddSubtract.ScalarSteps

namespace UInt256Proof.Subtract
open CIL.Safety UInt256Model.Safety UInt256Proof.AddSubtractScalar

bind_callee implIndex implBody := call 3 from Extracted.method0
bind_callee scalarIndex scalarBody := call 3 from implBody
bind_callee borrowIndex borrowBody := call 4 from scalarBody [0]
bind_callee operandIndex operandBody := call 3 from scalarBody [0]
bind_callee storeIndex storeBody := call 5 from scalarBody

bind_entry operandEntry (memory : Memory) (source : Reference) (word : BitVec 64) (output : Reference)
    (wellFormed : memory.WellFormed) :=
  operandBody with [.reference (.address source), .scalar (.i64 word), .reference (.address output)]
  from memory allocating wellFormed
bind_entry scalarEntry (memory : Memory) (left right output : Reference) (wellFormed : memory.WellFormed) :=
  scalarBody with [.reference (.address left), .reference (.address right), .reference (.address output)]
  from memory allocating wellFormed
bind_entry implEntry (memory : Memory) (left right output : Reference) (wellFormed : memory.WellFormed) :=
  implBody with [.reference (.address left), .reference (.address right), .reference (.address output)]
  from memory allocating wellFormed
bind_entry entry (memory : Memory) (left right output : Reference) (wellFormed : memory.WellFormed) :=
  Extracted.method0 with [.reference (.address left), .reference (.address right), .reference (.address output)]
  from memory allocating wellFormed

theorem borrow_holds : (stepContract (fun x y b => x - y - b) borrowOut).Holds Extracted.program borrowIndex := by
  sub_borrow []

theorem store_holds : (limbStore (storesLastFirst storeBody)).Holds Extracted.program storeIndex := by
  limb_store

set_option maxHeartbeats 1000000 in
theorem operand_holds : (operandContract (· - ·) subFlag).Holds Extracted.program operandIndex := by
  sub_operand

set_option maxHeartbeats 4000000 in
theorem scalar_holds : (binaryHelper (· - ·) subFlag none).Holds Extracted.program scalarIndex := by
  sub_scalar

theorem impl_holds : (binaryHelper (· - ·) subFlag none).Holds Extracted.program implIndex := by
  scalar_impl

set_option maxHeartbeats 1000000 in
/-- Scalar `SubtractUnderflow`: the exact unsigned borrow and the wrapping difference of the initial operands. -/
theorem underflow_scalar_correctness : (reportingBinary (fun left right => left - right)
    (fun left right => decide (left.toNat < right.toNat)) Extracted.program).Holds Extracted.program 0 := by
  scalar_entry impl_holds

end UInt256Proof.Subtract

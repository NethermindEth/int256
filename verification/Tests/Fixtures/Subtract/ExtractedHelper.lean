import Extracted
import UInt256.Methods.AddSubtract.ScalarSteps

namespace UInt256Proof.Subtract.FixtureExtractedHelper
open CIL.Safety UInt256Model.Safety UInt256Proof.AddSubtractScalar

bind_callee implIndex implBody := call 3 from Extracted.method0
bind_callee scalarIndex scalarBody := call 3 from implBody
bind_callee borrowIndex borrowBody := call 4 from scalarBody [0]
bind_callee operandIndex operandBody := call 3 from scalarBody [0]
bind_callee storeIndex storeBody := call 5 from scalarBody
bind_callee pairIndex pairBody := call 2 from borrowBody

/-- `DifferencePair` returns the wrapping word difference and leaves memory as it was. -/
def pairContract : MethodContract (BitVec 64 × BitVec 64) (BitVec 64) where
  args i := [.scalar (.i64 i.1), .scalar (.i64 i.2)]
  results v := [.scalar (.i64 v)]
  pre _ m := m.WellFormed
  footprint _ := []
  post i m final v := v = i.1 - i.2 ∧ final = m

theorem pair_holds : pairContract.Holds Extracted.program pairIndex := by
  rintro ⟨x, y⟩ memory formed
  cil_contract_steps []
  exact ⟨Confined.refl _ _, _, rfl, rfl, rfl⟩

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
  sub_borrow [pair_holds]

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
/-- The borrow helper's difference is a call to a private pure helper. -/
theorem correctness : (wrappingBinary (· - ·) Extracted.program).Holds Extracted.program 0 := by
  scalar_entry impl_holds

end UInt256Proof.Subtract.FixtureExtractedHelper

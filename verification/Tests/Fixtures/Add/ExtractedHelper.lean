import Extracted
import UInt256.Methods.AddSubtract.ScalarSteps

namespace UInt256Proof.Add.FixtureExtractedHelper
open CIL.Safety UInt256Model.Safety UInt256Proof.AddSubtractScalar

bind_callee scalarIndex scalarBody := call 4 from Extracted.method0
bind_callee carryIndex carryBody := call 4 from scalarBody [0]
bind_callee operandIndex operandBody := call 3 from scalarBody [0]
bind_callee storeIndex storeBody := call 5 from scalarBody
bind_callee pairIndex pairBody := call 2 from carryBody

/-- `AddPair` returns the wrapping word sum and touches no memory. -/
def pairContract : MethodContract (BitVec 64 × BitVec 64) (BitVec 64) where
  args i := [.scalar (.i64 i.1), .scalar (.i64 i.2)]
  results v := [.scalar (.i64 v)]
  pre _ m := m.WellFormed
  footprint _ := []
  post i _ _ v := v = i.1 + i.2

theorem pair_holds : pairContract.Holds Extracted.program pairIndex := by
  rintro ⟨x, y⟩ memory formed
  cil_contract_steps []
  exact ⟨Confined.refl _ _, _, rfl, rfl⟩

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
bind_entry entry (memory : Memory) (left right output : Reference) (wellFormed : memory.WellFormed) :=
  Extracted.method0 with [.reference (.address left), .reference (.address right), .reference (.address output)]
  from memory allocating wellFormed

theorem carry_holds : (stepContract (fun x y c => x + y + c) carryOut).Holds Extracted.program carryIndex := by
  add_carry [pair_holds]

theorem store_holds : (limbStore (storesLastFirst storeBody)).Holds Extracted.program storeIndex := by
  limb_store

set_option maxHeartbeats 1000000 in
theorem operand_holds : (operandContract (· + ·) addFlag).Holds Extracted.program operandIndex := by
  add_operand

set_option maxHeartbeats 4000000 in
theorem scalar_holds (detect : BitVec 32) : (binaryHelper (· + ·) addFlag (some detect)).Holds Extracted.program scalarIndex := by
  add_scalar

set_option maxHeartbeats 1000000 in
/-- The carry helper's first sum is a call to a private pure helper. -/
theorem correctness : (wrappingBinary (· + ·) Extracted.program).Holds Extracted.program 0 := by
  scalar_entry scalar_holds 0

end UInt256Proof.Add.FixtureExtractedHelper

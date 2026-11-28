import Extracted
import UInt256.Methods.Shift.MethodSteps
import CIL.Safety.Forwarders

namespace UInt256Proof.Shift.Fixture
open CIL.Safety UInt256Model.Safety UInt256Proof.Shift.Safety

theorem word_count_holds : wordCountContract.Holds Extracted.program 4 := by
  shift_word_count

theorem word_holds : wordContract.Holds Extracted.program 3 := by
  shift_store_vector

bind_entry entry (memory : Memory) (input output : Reference) (count : BitVec 32)
    (wellFormed : memory.WellFormed) := Extracted.method2
  with [.reference (.address input), .scalar (.i32 count), .reference (.address output)] from memory
  allocating wellFormed

theorem shift_holds : (shiftOut .left Extracted.program).Holds Extracted.program 2 := by
  shift_out_counted .left

theorem wrapper_holds : (shiftOut .left Extracted.program).Holds Extracted.program 1 :=
  shift_holds.forward (forwarded := (shiftOut .left Extracted.program).args) (loads := [0, 1, 2]) rfl rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ => rfl) (fun _ _ _ => plainLoads_unchanged (by decide) _)
    (fun _ _ _ _ member => .inl member) (fun _ _ _ => rfl) (fun _ _ _ _ _ => trivial)

bind_entry operatorEntry (memory : Memory) (input : Reference) (count : BitVec 32)
    (wellFormed : memory.WellFormed) := Extracted.method0
  with [.reference (.address input), .scalar (.i32 count)] from memory allocating wellFormed

/-- The whole-limb count is a call to a compiled `count >> 6` helper. -/
theorem correctness : (shiftValue .left Extracted.program).Holds Extracted.program 0 := by
  intro input memory ⟨valid, world⟩
  simp only [List.map, wordView] at valid
  obtain ⟨home, entered, enter⟩ := operatorEntry.checked memory input.input input.count valid.wellFormed
  have context := enter.frame []
  have formedInput := valid.input_formed ⟨input.input, 32⟩ (by simp)
  have checked : [Value.reference (.address input.input), .scalar (.i32 input.count)].mapM (checkedValue memory) =
      .ok [.reference (.address input.input), .scalar (.i32 input.count)] := by
    refine checkedValues_of_valid (fun value member => ?_) (by simp [Value.isHome])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact formedInput
    · first | trivial | rfl | simp [Value.Valid]
  dsimp only [shiftValue]
  apply WP.enter (by rfl) checked enter.setup
  have validEntered := valid.after_enterFrame enter.setup
  have enteredInput := validEntered.input_formed ⟨input.input, 32⟩ (by simp)
  have same := shift_inputValue_below enter.entryMemory.kept input.input
    (valid.input_bound (input := ⟨input.input, 32⟩) (by simp))
  have permitted : (shiftOut .left Extracted.program).pre ⟨input.input, input.count, home⟩ entered :=
    ⟨⟨validEntered.wellFormed, validEntered.readable, fun output member => by
        simp only [List.map, wordView, List.mem_singleton] at member
        subst member
        exact context.homes.writable_at (index := 0) rfl⟩,
      enterFrame_preserves_static_world _ _ _ _ _ _ valid.wellFormed world enter.setup⟩
  cil_contract_steps [operatorEntry.frame, enteredInput]
  apply WP.exists_execution
  apply WP.local_call context wrapper_holds ⟨input.input, input.count, home⟩ rfl rfl
    (by cil_checked_step [operatorEntry.frame, context.form_home 0 (by rfl), enteredInput])
    permitted 0 (.aggregate 32) home rfl rfl
    (fun _ => .aggregate (numberBytes (UInt256Proof.Shift.result .left (inputValue memory input.input) input.count).toNat 32))
    (fun _ => (UInt256Proof.Shift.result .left (inputValue memory input.input) input.count).toNat)
    (fun _ => shift_localNumber _)
    (fun _ _ post => by simp only [shiftOut, same] at post; exact post)
  intro final output returned updated
  have loaded := updated.snapshots.load (index := 0)
    (.aggregate (numberBytes (UInt256Proof.Shift.result .left (inputValue memory input.input) input.count).toNat 32)) rfl
    (body := Extracted.method0) (pc := 4)
    (args := [.reference (.address input.input), .scalar (.i32 input.count)]) (stack := [])
  cil_contract_steps [loaded, operatorEntry.frame]
  exact ⟨(updated.leave enter.setup).1, _, rfl, rfl⟩

end UInt256Proof.Shift.Fixture

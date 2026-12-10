import Extracted
import UInt256.Methods.Shift.MethodSteps
import Nethermind.Int256.Refinement
import Nethermind.Int256.Steps
import Nethermind.Int256.Sar

namespace Int256Proof.Sar
open CIL.Safety UInt256Model.Safety UInt256Proof.Shift.Safety UInt256Proof.Shift Nethermind.Int256.Sar

theorem limbs_holds : wordContract.Holds Extracted.program 3 := by
  limbs_store_scalar

theorem word_holds : wordContract.Holds Extracted.program 2 := by
  rintro ⟨this, u0, u1, u2, u3⟩ m ⟨formed, writable⟩
  have valid : ValidCall m [] [⟨this, 32⟩] := ⟨formed, by simp, by simpa using writable⟩
  cil_contract_steps [limbs_holds, wordContract]
  exact ⟨call.framed, (), rfl, call.post⟩

set_option hygiene false in
/-- Closes a route that stored its limbs through `SetLimbs`: the readback is the signed shift. -/
macro "sar_finish" whole:num sel:term:max : tactic => `(tactic| (
  refine ⟨frameConfined, (), rfl, frameReadback.trans (congrArg _ ?_)⟩
  rw [inputValue_words]
  exact sarLimbs_result $whole (by decide) _ _ _ _ count (by simpa using $sel)))

set_option hygiene false in
/-- Closes a route that stored the sign in every limb. -/
macro "sar_fill_finish" none:term:max : tactic => `(tactic| (
  refine ⟨frameConfined, (), rfl, frameReadback.trans (congrArg _ ?_)⟩
  rw [inputValue_words]
  exact sarFill_result _ _ _ _ count $none))

bind_entry entry (memory : Memory) (input output : Reference) (count : BitVec 32)
    (wellFormed : memory.WellFormed) := Extracted.method1
  with [.reference (.address input), .scalar (.i32 count), .reference (.address output)] from memory
  allocating wellFormed

theorem rsh_correctness : (sarOut Extracted.program).Holds Extracted.program 1 := by
  rintro ⟨input, count, output⟩ memory ⟨valid, world⟩
  simp only [List.map, wordView] at valid
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, entered, enter⟩ :=
    entry.checked memory input output count valid.wellFormed
  have frame := enter.frame [(output, 32)]
  cil_contract_steps (snapshots := frame.snapshots) [enter.setup, Nethermind.Int256.Steps.add_zero_of_form]
  by_cases small : count.sshiftRight 6 < 4#32
  · rw [if_pos small]
    cil_contract_steps (snapshots := frame.snapshots) [word_holds, wordContract]
    have sel := shift_selected_count count _ small (Or.inl rfl)
    by_cases zero : count.sshiftRight 6 = 0#32
    · rw [zero] at sel
      rw [if_neg (not_not_intro zero)]
      cil_contract_steps (snapshots := frame.snapshots) [word_holds, wordContract]
      sar_finish 0 sel
    · rw [if_pos zero]
      cil_contract_steps (snapshots := frame.snapshots) [word_holds, wordContract]
      by_cases one : count.sshiftRight 6 = 1#32
      · rw [one] at sel
        rw [if_pos one]
        cil_contract_steps (snapshots := frame.snapshots) [word_holds, wordContract]
        sar_finish 1 sel
      · rw [if_neg one]
        cil_contract_steps (snapshots := frame.snapshots) [word_holds, wordContract]
        by_cases two : count.sshiftRight 6 = 2#32
        · rw [two] at sel
          rw [if_pos two]
          cil_contract_steps (snapshots := frame.snapshots) [word_holds, wordContract]
          sar_finish 2 sel
        · have three : count.sshiftRight 6 = 3#32 := by bv_omega
          rw [three] at sel
          rw [if_neg two]
          cil_contract_steps (snapshots := frame.snapshots) [word_holds, wordContract]
          sar_finish 3 sel
  · rw [if_neg small]
    cil_contract_steps (snapshots := frame.snapshots) [word_holds, wordContract]
    by_cases nonnegative : 0 ≤ (count.sshiftRight 6).toInt
    · rw [if_pos nonnegative]
      cil_contract_steps (snapshots := frame.snapshots) [word_holds, wordContract]
      have none := shift_zero_count count small (Or.inl nonnegative)
      sar_fill_finish none
    · rw [if_neg nonnegative]
      cil_contract_steps (snapshots := frame.snapshots) [word_holds, wordContract]
      by_cases multiple : count &&& 63#32 = 0#32
      · rw [if_neg (not_not_intro multiple)]
        cil_contract_steps (snapshots := frame.snapshots) [word_holds, wordContract]
        have none := shift_zero_count count small (Or.inr multiple)
        sar_fill_finish none
      · rw [if_pos multiple]
        have sel := shift_selected_count count 0#32 (by decide)
          (Or.inr ⟨rfl, Int.lt_of_not_ge nonnegative, multiple⟩)
        cil_contract_steps (snapshots := frame.snapshots) [word_holds, wordContract]
        sar_finish 0 sel

/-- `RightShift` passes its three arguments unchanged to `Rsh`. -/
theorem scalar_correctness : (sarOut Extracted.program).Holds Extracted.program 0 :=
  rsh_correctness.forward (forwarded := (sarOut Extracted.program).args) (loads := [0, 1, 2]) rfl rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ => rfl) (fun _ _ _ => plainLoads_unchanged (by decide) _)
    (fun _ _ _ _ member => .inl member) (fun _ _ _ => rfl) (fun _ _ _ _ _ => trivial)

/-- The published `Nethermind.Int256.Contracts.sar`. -/
theorem export_correctness : Nethermind.Int256.Contracts.sar.Holds Extracted.program 0 :=
  Nethermind.Int256.Sar.refines (by decide +kernel) scalar_correctness

end Int256Proof.Sar

import Extracted
import UInt256.Safety.ScalarResultContract

namespace EqualityFixture
open CIL.Safety UInt256Model.Safety

/-- The xor-or limb reduction is zero exactly when the two values are equal. -/
theorem method4_correctness : (readOnlyPair (fun a b => .i32 (if a = b then 1 else 0)) Extracted.program).Holds
    Extracted.program 4 := by
  intro input memory ⟨valid, world⟩
  simp only [List.map, wordView] at valid
  cil_contract_steps []
  refine ⟨Confined.refl _ _, _, rfl, ?_⟩
  show _ = _
  rw [inputValue_words memory input.left, inputValue_words memory input.right]
  simp only [extend_flag']
  simp only [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, words_eq_iff, and_assoc]
  all_goals rfl

theorem method3_correctness : (readOnlyPair (fun a b => .i32 (if a = b then 1 else 0)) Extracted.program).Holds
    Extracted.program 3 := by
  intro input memory call
  have swapped := CallingConditions.swap call
  obtain ⟨valid, world⟩ := call
  simp only [List.map, wordView] at valid
  cil_contract_steps [method4_correctness, swapped]
  have post := call.post
  simp only [readOnlyPair] at post
  subst post
  cil_contract_steps []
  refine ⟨call.framed, _, rfl, ?_⟩
  show _ = _
  generalize inputValue memory input.left = a at *
  generalize inputValue memory input.right = b at *
  try simp only [extend_flag, extend_flag', flag_eq_zero, CIL.Value.i32.injEq, ↓reduceIte]
  all_goals ((repeat' split) <;> first | rfl | (exfalso; simp_all))

theorem method2_correctness : (readOnlyPair (fun a b => .i32 (if a = b then 1 else 0)) Extracted.program).Holds
    Extracted.program 2 := by
  intro input memory call
  have swapped := CallingConditions.swap call
  obtain ⟨valid, world⟩ := call
  simp only [List.map, wordView] at valid
  cil_contract_steps [method3_correctness, swapped]
  have post := call.post
  simp only [readOnlyPair] at post
  subst post
  cil_contract_steps []
  refine ⟨call.framed, _, rfl, ?_⟩
  show _ = _
  generalize inputValue memory input.left = a at *
  generalize inputValue memory input.right = b at *
  try simp only [extend_flag, extend_flag', flag_eq_zero, CIL.Value.i32.injEq, ↓reduceIte]
  all_goals ((repeat' split) <;> first | rfl | (exfalso; simp_all))

theorem method1_correctness : (readOnlyPair (fun a b => .i32 (if a = b then 1 else 0)) Extracted.program).Holds
    Extracted.program 1 := by
  intro input memory call
  have swapped := CallingConditions.swap call
  obtain ⟨valid, world⟩ := call
  simp only [List.map, wordView] at valid
  cil_contract_steps [method2_correctness, swapped]
  have post := call.post
  simp only [readOnlyPair] at post
  subst post
  cil_contract_steps []
  refine ⟨call.framed, _, rfl, ?_⟩
  show _ = _
  generalize inputValue memory input.left = a at *
  generalize inputValue memory input.right = b at *
  try simp only [extend_flag, extend_flag', flag_eq_zero, CIL.Value.i32.injEq, ↓reduceIte]
  all_goals ((repeat' split) <;> first | rfl | (exfalso; simp_all))

/-- Renamed equality helpers meet the production contract: reference inequality, finite return, caller memory unchanged. -/
theorem correct : (readOnlyPair (fun a b => .i32 (if a ≠ b then 1 else 0)) Extracted.program).Holds
    Extracted.program 0 := by
  intro input memory call
  have swapped := CallingConditions.swap call
  obtain ⟨valid, world⟩ := call
  simp only [List.map, wordView] at valid
  cil_contract_steps [method1_correctness, swapped]
  have post := call.post
  simp only [readOnlyPair] at post
  subst post
  cil_contract_steps []
  refine ⟨call.framed, _, rfl, ?_⟩
  show _ = _
  generalize inputValue memory input.left = a at *
  generalize inputValue memory input.right = b at *
  try simp only [extend_flag, extend_flag', flag_eq_zero, CIL.Value.i32.injEq, ↓reduceIte]
  all_goals ((repeat' split) <;> first | rfl | (exfalso; simp_all))

end EqualityFixture

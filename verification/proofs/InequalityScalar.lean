import Extracted
import UInt256.Safety.ScalarResultContract

namespace UInt256Proof.Equality
open CIL.Safety UInt256Model.Safety

/-- The xor-or limb reduction is zero exactly when the two values are equal. -/
theorem InequalityScalar.method3_correctness : (readOnlyPair (fun a b => .i32 (if a = b then 1 else 0)) Extracted.program).Holds
    Extracted.program 3 := by
  intro input memory ⟨valid, world⟩
  simp only [List.map, wordView] at valid
  cil_contract_steps []
  refine ⟨Confined.refl _ _, _, rfl, ?_⟩
  show _ = _
  rw [inputValue_words memory input.left, inputValue_words memory input.right]
  simp only [extend_flag']
  simp only [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, words_eq_iff, and_assoc]
  all_goals rfl

theorem InequalityScalar.method2_correctness : (readOnlyPair (fun a b => .i32 (if a = b then 1 else 0)) Extracted.program).Holds
    Extracted.program 2 := by
  intro input memory call
  have swapped := CallingConditions.swap call
  obtain ⟨valid, world⟩ := call
  simp only [List.map, wordView] at valid
  cil_contract_steps [InequalityScalar.method3_correctness, swapped]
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

theorem InequalityScalar.method1_correctness : (readOnlyPair (fun a b => .i32 (if a = b then 1 else 0)) Extracted.program).Holds
    Extracted.program 1 := by
  intro input memory call
  have swapped := CallingConditions.swap call
  obtain ⟨valid, world⟩ := call
  simp only [List.map, wordView] at valid
  cil_contract_steps [InequalityScalar.method2_correctness, swapped]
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

/-- Reference inequality of the initial UInt256 values, with finite return and caller memory unchanged. -/
theorem scalar_inequality_correctness : (readOnlyPair (fun a b => .i32 (if a ≠ b then 1 else 0)) Extracted.program).Holds
    Extracted.program 0 := by
  intro input memory call
  have swapped := CallingConditions.swap call
  obtain ⟨valid, world⟩ := call
  simp only [List.map, wordView] at valid
  cil_contract_steps [InequalityScalar.method1_correctness, swapped]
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

end UInt256Proof.Equality

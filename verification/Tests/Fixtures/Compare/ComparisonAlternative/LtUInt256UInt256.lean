import Extracted
import CIL.Safety.LoopScaffold
import UInt256.Safety.ScalarResultContract

namespace CompareFixture
open CIL.Safety UInt256Model.Safety

/-- The strict-less then strict-greater limb ladder is unsigned 256-bit less-than. -/
theorem method3_correctness : (readOnlyPair (fun a b => .i32 (if a.toNat < b.toNat then 1 else 0)) Extracted.program).Holds
    Extracted.program 3 := by
  intro input memory ⟨valid, world⟩
  simp only [List.map, wordView] at valid
  cil_contract_steps []
  all_goals (try (split <;> cil_contract_steps []))
  all_goals (try (split <;> cil_contract_steps []))
  all_goals (try (split <;> cil_contract_steps []))
  all_goals (try (split <;> cil_contract_steps []))
  all_goals (try (split <;> cil_contract_steps []))
  all_goals (try (split <;> cil_contract_steps []))
  all_goals (try (split <;> cil_contract_steps []))
  all_goals (try (split <;> cil_contract_steps []))
  all_goals
    refine ⟨Confined.refl _ _, _, rfl, ?_⟩
    show _ = _
    rw [inputValue_words memory input.left, inputValue_words memory input.right]
    generalize ({ reference := input.left, width := 32 } : ArgumentView).word memory 0 = a0 at *
    generalize ({ reference := input.left, width := 32 } : ArgumentView).word memory 8 = a1 at *
    generalize ({ reference := input.left, width := 32 } : ArgumentView).word memory 16 = a2 at *
    generalize ({ reference := input.left, width := 32 } : ArgumentView).word memory 24 = a3 at *
    generalize ({ reference := input.right, width := 32 } : ArgumentView).word memory 0 = b0 at *
    generalize ({ reference := input.right, width := 32 } : ArgumentView).word memory 8 = b1 at *
    generalize ({ reference := input.right, width := 32 } : ArgumentView).word memory 16 = b2 at *
    generalize ({ reference := input.right, width := 32 } : ArgumentView).word memory 24 = b3 at *
    have := a0.isLt; have := a1.isLt; have := a2.isLt; have := a3.isLt
    have := b0.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt
    simp only [extend_flag, extend_flag', CIL.Value.i32.injEq, words_toNat, BitVec.lt_def, BitVec.le_def, ← BitVec.toNat_inj] at *
    (repeat' split) <;> first | rfl | (exfalso; omega)

theorem method2_correctness : (readOnlyPair (fun a b => .i32 (if a.toNat < b.toNat then 1 else 0)) Extracted.program).Holds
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
  exact ⟨call.framed, _, rfl, by simp only [extend_flag, readOnlyPair]⟩

bind_entry helperEntry (memory : Memory) (left right : Reference) (formed : memory.WellFormed) :=
  Extracted.method1 with [.reference (.address left), .reference (.address right)] from memory allocating formed

/-- The helper's vector locals are allocated and retired, so caller memory is unchanged. -/
theorem method1_correctness : (readOnlyPair (fun a b => .i32 (if b.toNat < a.toNat then 1 else 0)) Extracted.program).Holds
    Extracted.program 1 := by
  intro input memory call
  obtain ⟨valid, world⟩ := call
  obtain ⟨h0, h1, h2, entered, enter⟩ := helperEntry.checked memory input.left input.right valid.wellFormed
  have enteredCall : CallingConditions Extracted.program entered [input.left, input.right] [] :=
    ⟨valid.after_enterFrame enter.setup, enterFrame_preserves_static_world _ _ _ _ _ _ valid.wellFormed world enter.setup⟩
  have enteredSwapped := CallingConditions.swap enteredCall
  have fl : form memory input.left = .ok input.left := valid.input_formed (wordView input.left) (by simp)
  have fr : form memory input.right = .ok input.right := valid.input_formed (wordView input.right) (by simp)
  have el : form entered input.left = .ok input.left := enteredCall.input_formed (by simp)
  have er : form entered input.right = .ok input.right := enteredCall.input_formed (by simp)
  apply WP.enter (by rfl)
    (by simp [checkedValue, formValue, checkedAt, Except.mapError, fl, fr, Bind.bind, Except.bind, Pure.pure, Except.pure])
    enter.setup
  cil_contract_steps [method2_correctness, enteredCall, enteredSwapped, helperEntry.frame, el, er] with middle value called
  have post := called.post
  simp only [readOnlyPair] at post
  subst post
  cil_contract_steps []
  have below := enterFrame_preserves_caller_memory _ _ _ _ _ enter.setup
  refine ⟨Confined.frame_round_trip enter.setup
    (called.framed.nil_memoryBelow.weaken (enterFrame_fresh _ _ _ _ _ enter.setup).1.1) called.framed.grows, _, rfl, ?_⟩
  show _ = _
  have l : inputValue entered input.left = inputValue memory input.left :=
    inputValue_below below (valid.input_bound (input := wordView input.left) (by simp))
  have r : inputValue entered input.right = inputValue memory input.right :=
    inputValue_below below (valid.input_bound (input := wordView input.right) (by simp))
  simp only [l, r]
  all_goals
    generalize inputValue memory input.left = a at *
    generalize inputValue memory input.right = b at *
    try simp only [extend_flag, extend_flag', flag_eq_zero, CIL.Value.i32.injEq, Nat.not_lt, ↓reduceIte]
    all_goals ((repeat' split) <;> first | rfl | (exfalso; omega))

/-- The production contract holds for the alternative ladder: unsigned less-than, finite return, caller memory unchanged. -/
theorem correct : (readOnlyPair (fun a b => .i32 (if a.toNat < b.toNat then 1 else 0)) Extracted.program).Holds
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
  exact ⟨call.framed, _, rfl, by simp only [extend_flag, readOnlyPair]⟩

end CompareFixture

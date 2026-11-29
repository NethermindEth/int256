import UInt256.Safety.WideComparison

/-! Stepping tactics shared by the UInt256 equality and comparison proofs; the SSE leaf and by-value macros keep
    hygiene off to see a proof's `leafEntry` and `valueEntry` bindings. -/

namespace UInt256Proof.WideEquality
open CIL.Safety UInt256Model.Safety UInt256Proof.WideComparison

/-- A wrapper returning its callee's flag, or the flag's negation, keeps the callee's guarantees. -/
macro "wide_forward " callee:term : tactic => `(tactic| (
  intro input memory call
  have swapped := CallingConditions.swap call
  obtain ⟨valid, world⟩ := call
  simp only [List.map, wordView] at valid
  cil_contract_steps [$callee:term, swapped] with middle value called
  have post := called.post
  simp only [readOnlyPair] at post
  subst post
  cil_contract_steps []
  refine ⟨called.framed, _, rfl, ?_⟩
  show _ = _
  generalize inputValue memory input.left = a at *
  generalize inputValue memory input.right = b at *
  try simp only [extend_flag, extend_flag', flag_eq_zero, CIL.Value.i32.injEq, ↓reduceIte]
  all_goals ((repeat' split) <;> first | rfl | (exfalso; simp_all))))

/-- One 256-bit compare of the two loaded vectors decides equality; no memory is written. -/
macro "wide_vector_leaf" : tactic => `(tactic| (
  intro input memory ⟨valid, world⟩
  simp only [List.map, wordView] at valid
  have leftRead := valid.input_snapshot ⟨input.left, 32⟩ (by simp)
  have rightRead := valid.input_snapshot ⟨input.right, 32⟩ (by simp)
  cil_contract_steps [leftRead, rightRead]
  refine ⟨Confined.refl _ _, _, rfl, ?_⟩
  show _ = _
  simp only [xor_eq_zero, inputValue_byteNumber]))

set_option hygiene false in
/-- The xor/or of the two 128-bit halves is zero exactly on equality; the reference locals write no memory. -/
macro "wide_sse_leaf" : tactic => `(tactic| (
  intro input memory ⟨valid, world⟩
  obtain ⟨entered, enter⟩ := leafEntry.checked memory input.left input.right valid.wellFormed
  have evalid := valid.after_enterFrame enter.setup
  simp only [List.map, wordView] at valid evalid
  have fl := valid.input_formed ⟨input.left, 32⟩ (by simp)
  have fr := valid.input_formed ⟨input.right, 32⟩ (by simp)
  apply WP.enter (by rfl)
    (by simp [checkedValue, formValue, checkedAt, Except.mapError, fl, fr, Bind.bind, Except.bind, Pure.pure, Except.pure])
    enter.setup
  have leftRead := evalid.input_snapshot ⟨input.left, 32⟩ (by simp)
  have rightRead := evalid.input_snapshot ⟨input.right, 32⟩ (by simp)
  cil_contract_steps [leafEntry.frame, leftRead, rightRead]
  refine ⟨Confined.frame_round_trip enter.setup (MemoryBelow.refl _ _) (Nat.le_refl _), _, rfl, ?_⟩
  have below := enterFrame_preserves_caller_memory _ _ _ _ _ enter.setup
  show _ = _
  simp only [halves_eq (ArgumentView.bytes ⟨input.left, 32⟩ entered) (ArgumentView.bytes ⟨input.right, 32⟩ entered)
      (by simp) (by simp), halves_eq' (ArgumentView.bytes ⟨input.left, 32⟩ entered)
      (ArgumentView.bytes ⟨input.right, 32⟩ entered) (by simp) (by simp), ← inputValue_byteNumber,
    inputValue_below below (valid.input_bound (input := ⟨input.left, 32⟩) (by simp)),
    inputValue_below below (valid.input_bound (input := ⟨input.right, 32⟩) (by simp))]))

set_option hygiene false in
/-- The by-value operand is copied to a parameter home and compared by reference; the home is retired on return. -/
macro "wide_value " callee:term : tactic => `(tactic| (
  intro ⟨this, v⟩ memory ⟨valid, world⟩
  obtain ⟨copy, entered, enter⟩ := valueEntry.checked memory this v valid.wellFormed
  have loaded : read entered copy 32 1 = .ok (numberBytes v.toNat 32) := by
    have home := enter.numeric0.loaded; simp only [localWidth, byteNumber_numberBytes, Nat.mod_eq_of_lt v.isLt] at home; exact home
  have ft : form memory this = .ok this := valid.input_formed (wordView this) (by simp)
  apply WP.enter (by rfl)
    (by simp [checkedValue, numericValue, formValue, checkedAt, Except.mapError, ft, Bind.bind, Except.bind,
      Pure.pure, Except.pure, valueEncoding])
    enter.setup
  cil_contract_steps [valueEntry.frame, $callee:term, read_reference_valid _ _ _ _ _ loaded] with middle value called
  case precondition =>
    exact CallingConditions.with_readable_input (inputs := [this])
      ⟨valid.after_enterFrame enter.setup, enterFrame_preserves_static_world _ _ _ _ _ _ valid.wellFormed world enter.setup⟩ loaded
  have post := called.post
  simp only [readOnlyPair] at post
  subst post
  cil_contract_steps []
  refine ⟨Confined.frame_round_trip enter.setup
    (called.framed.nil_memoryBelow.weaken (enterFrame_fresh _ _ _ _ _ enter.setup).1.1) called.framed.grows, _, rfl, ?_⟩
  show _ = _
  have thisValue : inputValue entered this = inputValue memory this :=
    inputValue_below enter.entryMemory.kept (valid.input_bound (input := wordView this) (by simp))
  rw [thisValue, inputValue_of_encoded_read loaded]))

end UInt256Proof.WideEquality

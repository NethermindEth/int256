import UInt256.Safety.WideComparison
import UInt256.Methods.Compare.Contract

/-! Stepping tactics shared by the UInt256 equality and comparison proofs; the SSE leaf, helper and by-value macros
    keep hygiene off to see a proof's `leafEntry`, `helperEntry` and `valueEntry` bindings. -/

namespace UInt256Proof.WideEquality
open CIL.Safety UInt256Model.Safety UInt256Proof.WideComparison

/-- A wrapper returning its callee's flag, or the flag's negation, keeps the callee's guarantees. -/
macro "wide_forward " callee:term : tactic => `(tactic| (
  intro input memory call
  have swapped := CallingConditions.swap call
  obtain ⟨valid, world⟩ := call
  cil_contract_steps [$callee:term, swapped] with middle value called
  refine ⟨called.framed, _, rfl, ?_⟩
  show _ = _
  try simp only [extend_flag, extend_flag', flag_eq_zero, CIL.Value.i32.injEq, ↓reduceIte]
  all_goals ((repeat' split) <;> first | rfl | (exfalso; simp_all))))

/-- One 256-bit compare of the two loaded vectors decides equality; no memory is written. -/
macro "wide_vector_leaf" : tactic => `(tactic| (
  intro input memory ⟨valid, world⟩
  simp only [List.map, wordView] at valid
  cil_contract_steps []
  refine ⟨Confined.refl _ _, _, rfl, ?_⟩
  show _ = _
  simp only [xor_eq_zero, inputValue_byteNumber]))

set_option hygiene false in
/-- The xor/or of the two 128-bit halves is zero exactly on equality; the reference locals write no memory. -/
macro "wide_sse_leaf" : tactic => `(tactic| (
  intro input memory ⟨valid, world⟩
  obtain ⟨entered, enter⟩ := leafEntry.checked memory input.left input.right valid.wellFormed
  simp only [List.map, wordView] at valid
  have fl := valid.input_formed ⟨input.left, 32⟩ (by simp)
  have fr := valid.input_formed ⟨input.right, 32⟩ (by simp)
  apply WP.enter (by rfl)
    (by simp [checkedValue, formValue, checkedAt, Except.mapError, fl, fr, Bind.bind, Except.bind, Pure.pure, Except.pure])
    enter.setup
  cil_contract_steps [leafEntry.frame]
  refine ⟨Confined.frame_round_trip enter.setup (MemoryBelow.refl _ _) (Nat.le_refl _), _, rfl, ?_⟩
  show _ = _
  simp only [halves_eq (ArgumentView.bytes ⟨input.left, 32⟩ memory) (ArgumentView.bytes ⟨input.right, 32⟩ memory)
      (by simp) (by simp), halves_eq' (ArgumentView.bytes ⟨input.left, 32⟩ memory)
      (ArgumentView.bytes ⟨input.right, 32⟩ memory) (by simp) (by simp), ← inputValue_byteNumber]))

set_option hygiene false in
/-- The by-value operand is copied to a parameter home and compared by reference; the home is retired on return. -/
macro "wide_value " callee:term : tactic => `(tactic| (
  intro ⟨this, v⟩ memory ⟨valid, world⟩
  obtain ⟨copy, entered, enter⟩ := valueEntry.checked memory this v valid.wellFormed
  have ft : form memory this = .ok this := valid.input_formed (wordView this) (by simp)
  apply WP.enter (by rfl)
    (by simp [checkedValue, numericValue, formValue, checkedAt, Except.mapError, ft, Bind.bind, Except.bind,
      Pure.pure, Except.pure, valueEncoding])
    enter.setup
  cil_contract_steps (snapshots := (enter.frame []).snapshots) [valueEntry.frame, $callee:term]
  refine ⟨frameConfined, _, rfl, ?_⟩
  show _ = _
  simp only [extend_flag]
  have loaded := enter.numeric0.loaded; simp only [localWidth, byteNumber_numberBytes, Nat.mod_eq_of_lt v.isLt] at loaded
  rw [inputValue_of_encoded_read loaded]))

/-- `EqualsScalar` ors the four limb xors; zero exactly when the operands are equal. -/
macro "wide_scalar_leaf" : tactic => `(tactic| (
  intro input memory ⟨valid, world⟩
  cil_contract_steps []
  refine ⟨Confined.refl _ _, _, rfl, ?_⟩
  show _ = _
  rw [inputValue_words memory input.left, inputValue_words memory input.right]
  simp only [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, words_eq_iff, and_assoc]
  rfl))

/-- Walks a two-operand limb ladder to each return; the eight limbs then decide the returned word. -/
macro "wide_ladder" : tactic => `(tactic| (
  intro input memory ⟨valid, world⟩
  cil_contract_steps []
  iterate 8 all_goals (try (split <;> cil_contract_steps []))
  all_goals
    refine ⟨Confined.refl _ _, _, rfl, ?_⟩
    show _ = _
    rw [inputValue_words memory input.left, inputValue_words memory input.right]
    simp only [UInt256Model.Compare.compareWord, extend_flag, extend_flag', CIL.Value.i32.injEq, words_toNat,
      BitVec.lt_def, BitVec.le_def, ← BitVec.toNat_inj] at *
    (repeat' split) <;> first | rfl | (exfalso; omega)))

/-- Walks a one-operand limb ladder against a 64-bit word; `operand` unfolds the leaf's reading of the word. -/
macro "scalar_ladder " operand:ident : tactic => `(tactic| (
  intro input memory ⟨valid, world⟩
  cil_contract_steps []
  iterate 5 all_goals (try (split <;> cil_contract_steps []))
  all_goals
    refine ⟨Confined.refl _ _, _, rfl, ?_⟩
    show _ = _
    rw [inputValue_words memory input.input]
    rcases Nat.lt_or_ge (2 * input.scalar.toNat) (2 ^ 64) with sign | sign <;>
    simp only [$operand:ident, extend_flag', CIL.Value.i32.injEq, words_toNat, BitVec.lt_def, ← BitVec.toNat_inj,
      BitVec.toNat_ofNat, BitVec.toInt_eq_toNat_cond, sign, Nat.zero_mod, Nat.not_lt, ↓reduceIte] at * <;>
    (repeat' split) <;> first | rfl | (exfalso; omega)))

set_option hygiene false in
/-- A helper entering `helperEntry`'s vector frame returns `callee`'s flag; the frame is retired on return. -/
macro "wide_helper " callee:term : tactic => `(tactic| (
  intro input memory ⟨valid, world⟩
  obtain ⟨h0, h1, h2, entered, enter⟩ := helperEntry.checked memory input.left input.right valid.wellFormed
  have fl : form memory input.left = .ok input.left := valid.input_formed (wordView input.left) (by simp)
  have fr : form memory input.right = .ok input.right := valid.input_formed (wordView input.right) (by simp)
  apply WP.enter (by rfl)
    (by simp [checkedValue, formValue, checkedAt, Except.mapError, fl, fr, Bind.bind, Except.bind, Pure.pure, Except.pure])
    enter.setup
  cil_contract_steps (snapshots := (enter.frame []).snapshots) [$callee:term, helperEntry.frame]
  refine ⟨frameConfined, _, rfl, ?_⟩
  show _ = _
  try simp only [extend_flag, extend_flag', flag_eq_zero, CIL.Value.i32.injEq, Nat.not_lt, ↓reduceIte]
  all_goals ((repeat' split) <;> first | rfl | (exfalso; omega))))

end UInt256Proof.WideEquality

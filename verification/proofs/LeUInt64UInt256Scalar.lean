import Extracted
import UInt256.Safety.ScalarResultContract
import CIL.Safety.AggregateHomeValues

namespace UInt256Proof.Compare.LeUInt64UInt256
open CIL.Safety UInt256Model.Safety

/-- The leaf's view of its 64-bit operand: signed for the int64 overload. -/
abbrev leafOperand (word : BitVec 64) : Int := (word.toNat : Int)

/-- The int64 or uint64 leaf compares exactly and leaves caller memory unchanged. -/
theorem leaf_correctness : (readOnlyScalar false CIL.Value.i64
    (fun input word => .i32 (if (input.toNat : Int) < leafOperand word then 1 else 0)) Extracted.program).Holds
    Extracted.program 1 := by
  intro input memory ⟨valid, world⟩
  simp only [List.map, wordView] at valid
  cil_contract_steps []
  all_goals (try (split <;> cil_contract_steps []))
  all_goals (try (split <;> cil_contract_steps []))
  all_goals (try (split <;> cil_contract_steps []))
  all_goals (try (split <;> cil_contract_steps []))
  all_goals (try (split <;> cil_contract_steps []))
  all_goals
    refine ⟨Confined.refl _ _, _, rfl, ?_⟩
    show _ = _
    rw [inputValue_words memory input.input]
    generalize ({ reference := input.input, width := 32 } : ArgumentView).word memory 0 = a0 at *
    generalize ({ reference := input.input, width := 32 } : ArgumentView).word memory 8 = a1 at *
    generalize ({ reference := input.input, width := 32 } : ArgumentView).word memory 16 = a2 at *
    generalize ({ reference := input.input, width := 32 } : ArgumentView).word memory 24 = a3 at *
    generalize input.scalar = w at *
    have := a0.isLt; have := a1.isLt; have := a2.isLt; have := a3.isLt; have := w.isLt
    rcases Nat.lt_or_ge (2 * w.toNat) (2 ^ 64) with sign | sign <;>
    simp only [leafOperand, extend_flag', CIL.Value.i32.injEq, words_toNat, BitVec.lt_def, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
      BitVec.toInt_eq_toNat_cond, sign, Nat.zero_mod, Nat.not_lt, ↓reduceIte] at * <;>
    (repeat' split) <;> first | rfl | (exfalso; omega)


/-- Exact comparison of the uint64 operand with the by-value UInt256, with finite return and caller memory unchanged. -/
theorem scalar_correctness : (scalarValue CIL.Value.i64 (fun word value => .i32 (if word.toNat ≤ value.toNat then 1 else 0))
    Extracted.program).Holds Extracted.program 0 := by
  intro ⟨w, v⟩ memory ⟨valid, world⟩
  obtain ⟨copy, entered, made, loaded, writable, before, fresh⟩ :=
    make_parameter_home_aggregate memory memory.nextIdentity 1
      [.scalar (.i64 w), .scalar (.aggregate (numberBytes v.toNat 32))] (32 : Fin (2 ^ 64))
      (numberBytes v.toNat 32) (by simp [numberBytes_length]; rfl) valid.wellFormed rfl
  have setup : enterFrame Extracted.method0
      [.scalar (.i64 w), .scalar (.aggregate (numberBytes v.toNat 32))] memory =
      .ok ({ activation := memory.nextIdentity, locals := [.bytes (.aggregate 32) copy], owned := [copy.allocation] }, entered) := by
    simp [enterFrame, makeSelectedLocals, makeLocals, makeParameterHomes, Extracted.method0, made,
      checkedAt, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
  have kept : CallingConditions Extracted.program entered [] [] :=
    ⟨valid.after_enterFrame setup, enterFrame_preserves_static_world _ _ _ _ _ _ valid.wellFormed world setup⟩
  have copyCall : CallingConditions Extracted.program entered [copy] [] := by
    simpa using kept.with_readable_input loaded
  have copyValue : inputValue entered copy = v := inputValue_of_encoded_read loaded
  have cf : form entered copy = .ok copy := copyCall.input_formed (by simp)
  apply WP.enter (by rfl) (by simp [checkedValue, numericValue, Bind.bind, Except.bind, Pure.pure, Except.pure]) setup
  cil_contract_steps [leaf_correctness, copyCall, cf] with middle value called
  have post := called.post
  simp only [readOnlyScalar] at post
  subst post
  cil_contract_steps []
  refine ⟨Confined.frame_round_trip setup
    (called.framed.nil_memoryBelow.weaken (enterFrame_fresh _ _ _ _ _ setup).1.1) called.framed.grows, _, rfl, ?_⟩
  show _ = _
  rw [copyValue]
  have := v.isLt; have := w.isLt
  simp only [leafOperand, extend_flag, extend_flag', flag_eq_zero, CIL.Value.i32.injEq, Nat.not_lt, ↓reduceIte]
  all_goals ((repeat' split) <;> first | rfl | (exfalso; omega))
theorem scalar_family (profile : CIL.FeatureProfile) :
    (scalarValue CIL.Value.i64 (fun word value => .i32 (if word.toNat ≤ value.toNat then 1 else 0))
      (CIL.reprofile Extracted.program profile)).Holds (CIL.reprofile Extracted.program profile) 0 := by
  have reads : Extracted.program.profileReads = [] := by decide +kernel
  exact scalarValue_reprofile Extracted.profile (by decide +kernel)
    (CIL.Program.ProfileAgreement.of_flags _ _ _ fun feature read => by simp [reads] at read) scalar_correctness

end UInt256Proof.Compare.LeUInt64UInt256

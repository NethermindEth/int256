import Extracted
import UInt256.Safety.ScalarResultContract
import CIL.Safety.AggregateHomeValues
import UInt256.Methods.Compare.Contract

namespace UInt256Proof.Compare.CompareToUInt256Value
open CIL.Safety UInt256Model.Safety

theorem method1_correctness : (readOnlyPair (fun a b => .i32 (UInt256Model.Compare.compareWord a.toNat b.toNat))
    Extracted.program).Holds Extracted.program 1 := by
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
    simp only [UInt256Model.Compare.compareWord, CIL.Value.i32.injEq, words_toNat, BitVec.lt_def,
      ← BitVec.toNat_inj] at *
    repeat' split
    all_goals first | rfl | (exfalso; omega)


/-- Three-way comparison of the receiver with the by-value operand, with finite return and caller memory unchanged. -/
theorem scalar_correctness : (readOnlyScalar false valueEncoding (fun a b => .i32 (UInt256Model.Compare.compareWord a.toNat b.toNat)) Extracted.program).Holds
    Extracted.program 0 := by
  intro ⟨this, v⟩ memory ⟨valid, world⟩
  obtain ⟨copy, entered, made, loaded, writable, before, fresh⟩ :=
    make_parameter_home_aggregate memory memory.nextIdentity 1
      [.reference (.address this), .scalar (.aggregate (numberBytes v.toNat 32))] (32 : Fin (2 ^ 64))
      (numberBytes v.toNat 32) (by simp [numberBytes_length]; rfl) valid.wellFormed rfl
  have setup : enterFrame Extracted.method0
      [.reference (.address this), .scalar (.aggregate (numberBytes v.toNat 32))] memory =
      .ok ({ activation := memory.nextIdentity, locals := [.bytes (.aggregate 32) copy], owned := [copy.allocation] },
        entered) := by
    simp [enterFrame, makeSelectedLocals, makeLocals, Extracted.method0, made, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
  have kept : CallingConditions Extracted.program entered [this] [] :=
    ⟨valid.after_enterFrame setup, enterFrame_preserves_static_world _ _ _ _ _ _ valid.wellFormed world setup⟩
  have pairCall : CallingConditions Extracted.program entered [this, copy] [] := by
    simpa using kept.with_readable_input loaded
  have copyValue : inputValue entered copy = v := inputValue_of_encoded_read loaded
  have thisValue : inputValue entered this = inputValue memory this :=
    inputValue_below before (valid.input_bound (input := wordView this) (by simp))
  have ft : form memory this = .ok this := valid.input_formed (wordView this) (by simp)
  have et : form entered this = .ok this := pairCall.input_formed (by simp)
  have ec : form entered copy = .ok copy := pairCall.input_formed (by simp)
  apply WP.enter (by rfl)
    (by simp [checkedValue, numericValue, formValue, checkedAt, Except.mapError, ft, Bind.bind, Except.bind,
      Pure.pure, Except.pure])
    setup
  cil_contract_steps [method1_correctness, pairCall, et, ec] with middle value called
  have post := called.post
  simp only [readOnlyPair] at post
  subst post
  cil_contract_steps []
  refine ⟨Confined.frame_round_trip setup
    (called.framed.nil_memoryBelow.weaken (enterFrame_fresh _ _ _ _ _ setup).1.1) called.framed.grows, _, rfl, ?_⟩
  show _ = _
  rw [thisValue, copyValue]
  try simp only [extend_flag, extend_flag', CIL.Value.i32.injEq]

/-- The program reads no feature flag, so the certificate holds under every profile. -/
theorem scalar_family (profile : CIL.FeatureProfile) :
    (readOnlyScalar false valueEncoding (fun a b => .i32 (UInt256Model.Compare.compareWord a.toNat b.toNat))
      (CIL.reprofile Extracted.program profile)).Holds (CIL.reprofile Extracted.program profile) 0 := by
  have reads : Extracted.program.profileReads = [] := by decide +kernel
  exact readOnlyScalar_reprofile Extracted.profile (by decide +kernel)
    (CIL.Program.ProfileAgreement.of_flags _ _ _ fun feature read => by simp [reads] at read) scalar_correctness

end UInt256Proof.Compare.CompareToUInt256Value

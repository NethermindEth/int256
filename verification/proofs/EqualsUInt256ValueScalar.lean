import Extracted
import UInt256.Safety.ScalarResultContract
import CIL.Safety.AggregateHomeValues

namespace UInt256Proof.Equality.EqualsUInt256Value
open CIL.Safety UInt256Model.Safety

/-- The xor-or limb reduction is zero exactly when the two values are equal. -/
theorem method2_correctness : (readOnlyPair (fun a b => .i32 (if a = b then 1 else 0)) Extracted.program).Holds
    Extracted.program 2 := by
  intro input memory ⟨valid, world⟩
  simp only [List.map, wordView] at valid
  cil_contract_steps []
  refine ⟨Confined.refl _ _, _, rfl, ?_⟩
  show _ = _
  rw [inputValue_words memory input.left, inputValue_words memory input.right]
  simp only [extend_flag']
  simp only [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, words_eq_iff, and_assoc]
  all_goals rfl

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

/-- Equality of the receiver with the by-value operand, with finite return and caller memory unchanged. -/
theorem scalar_correctness : (readOnlyScalar false valueEncoding (fun a b => .i32 (if a = b then 1 else 0)) Extracted.program).Holds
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

/-- The certificate carries to every profile that answers the program's feature reads as the extraction does. -/
theorem scalar_family (profile : CIL.FeatureProfile)
    (vector : Extracted.profile.vector256Accelerated = profile.vector256Accelerated)
    (sse : Extracted.profile.vector256Accelerated = false → Extracted.profile.sse41 = profile.sse41) :
    (readOnlyScalar false valueEncoding (fun a b => .i32 (if a = b then 1 else 0))
      (CIL.reprofile Extracted.program profile)).Holds (CIL.reprofile Extracted.program profile) 0 := by
  have reads : ∀ feature ∈ Extracted.program.profileReads,
      feature ∈ [CIL.Feature.vector256Accelerated, .sse41] := by decide +kernel
  refine readOnlyScalar_reprofile Extracted.profile (by decide +kernel)
    (CIL.Program.ProfileAgreement.of_flags _ _ _ fun feature listed => ?_) scalar_correctness
  rcases List.mem_cons.mp (reads feature listed) with rfl | read
  · simpa [CIL.FeatureProfile.evaluate] using vector
  rcases List.mem_cons.mp read with rfl | read
  · simp_all [CIL.FeatureProfile.evaluate, Extracted.profile]
  · simp at read

end UInt256Proof.Equality.EqualsUInt256Value

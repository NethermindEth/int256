import Extracted
import UInt256.Methods.Equality.WideEquality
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

bind_entry valueEntry (memory : Memory) (this : Reference) (v : BitVec 256) (formed : memory.WellFormed) :=
  Extracted.method0 with [.reference (.address this), .scalar (valueEncoding v)] from memory allocating formed

/-- Three-way comparison of the receiver with the by-value operand, with finite return and caller memory unchanged. -/
theorem scalar_correctness : (readOnlyScalar false valueEncoding (fun a b => .i32 (UInt256Model.Compare.compareWord a.toNat b.toNat)) Extracted.program).Holds
    Extracted.program 0 := by
  wide_value method1_correctness

/-- The program reads no feature flag, so the certificate holds under every profile. -/
theorem scalar_family (profile : CIL.FeatureProfile) :
    (readOnlyScalar false valueEncoding (fun a b => .i32 (UInt256Model.Compare.compareWord a.toNat b.toNat))
      (CIL.reprofile Extracted.program profile)).Holds (CIL.reprofile Extracted.program profile) 0 := by
  have reads : Extracted.program.profileReads = [] := by decide +kernel
  exact readOnlyScalar_reprofile Extracted.profile (by decide +kernel)
    (CIL.Program.ProfileAgreement.of_flags _ _ _ fun feature read => by simp [reads] at read) scalar_correctness

end UInt256Proof.Compare.CompareToUInt256Value

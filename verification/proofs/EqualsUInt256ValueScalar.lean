import Extracted
import UInt256.Methods.Equality.PrimitiveSteps
import UInt256.Methods.Equality.WideEquality

namespace UInt256Proof.Equality.EqualsUInt256Value
open CIL.Safety UInt256Model.Safety

/-- The xor-or limb reduction is zero exactly when the two values are equal. -/
theorem method2_correctness : (readOnlyPair (fun a b => .i32 (if a = b then 1 else 0)) Extracted.program).Holds
    Extracted.program 2 := by
  prim_eq_scalar_leaf

theorem method1_correctness : (readOnlyPair (fun a b => .i32 (if a = b then 1 else 0)) Extracted.program).Holds
    Extracted.program 1 := by
  wide_forward method2_correctness

bind_entry valueEntry (memory : Memory) (this : Reference) (v : BitVec 256) (formed : memory.WellFormed) :=
  Extracted.method0 with [.reference (.address this), .scalar (valueEncoding v)] from memory allocating formed

/-- Equality of the receiver with the by-value operand, with finite return and caller memory unchanged. -/
theorem scalar_correctness : (readOnlyScalar false valueEncoding (fun a b => .i32 (if a = b then 1 else 0)) Extracted.program).Holds
    Extracted.program 0 := by
  wide_value method1_correctness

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

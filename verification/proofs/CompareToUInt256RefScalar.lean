import Extracted
import UInt256.Methods.Equality.WideEquality

namespace UInt256Proof.Compare.CompareToUInt256Ref
open CIL.Safety UInt256Model.Safety

/-- The exact -1/0/1 ordering of the initial operands, with overlap allowed, finite return and
    no change to caller memory. -/
theorem scalar_correctness : (readOnlyPair (fun a b => .i32 (UInt256Model.Compare.compareWord a.toNat b.toNat))
    Extracted.program).Holds Extracted.program 0 := by
  wide_ladder

theorem scalar_family (profile : CIL.FeatureProfile) :
    (readOnlyPair (fun a b => .i32 (UInt256Model.Compare.compareWord a.toNat b.toNat))
      (CIL.reprofile Extracted.program profile)).Holds (CIL.reprofile Extracted.program profile) 0 := by
  have reads : Extracted.program.profileReads = [] := by decide +kernel
  exact readOnlyPair_reprofile Extracted.profile (by decide +kernel)
    (CIL.Program.ProfileAgreement.of_flags _ _ _ fun feature read => by simp [reads] at read) scalar_correctness

end UInt256Proof.Compare.CompareToUInt256Ref

import Extracted
import UInt256.Methods.Equality.WideEquality

namespace UInt256Proof.Compare.CompareToUInt256Value
open CIL.Safety UInt256Model.Safety

theorem method1_correctness : (readOnlyPair (fun a b => .i32 (UInt256Model.Compare.compareWord a.toNat b.toNat))
    Extracted.program).Holds Extracted.program 1 := by
  wide_ladder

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

import UInt256.RepresentationLemmas
import CIL.SIMD.PackedLanes

open CIL UInt256Model
namespace UInt256Proof.Equality

theorem value_pack (a : Limbs) :
    value a = CIL.Vector.pack256 (a 0) (a 1) (a 2) (a 3) := by
  apply BitVec.eq_of_toNat_eq
  rw [UInt256Proof.value_toNat, CIL.Vector.toNat_pack256]
  omega

end UInt256Proof.Equality

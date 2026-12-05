import Std

namespace UInt256Proof.Shift

theorem right_carry (word : BitVec 64) (count : Nat) (bound : count < 64) :
    (word >>> 1) >>> (63 - count) = word >>> (64 - count) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, ← Nat.pow_add]
  congr 2
  omega

theorem left_carry (word : BitVec 64) (count : Nat) (bound : count < 64) :
    (word <<< 1) <<< (63 - count) = word <<< (64 - count) := by
  rw [← BitVec.shiftLeft_add]
  congr 1
  omega

end UInt256Proof.Shift

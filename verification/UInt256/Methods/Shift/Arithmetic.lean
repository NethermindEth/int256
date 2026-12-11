import Std

namespace UInt256Proof.Shift

theorem right_carry (word : BitVec 64) (count : Nat) (bound : count < 64) :
    (word >>> 1) >>> (63 - count) = word >>> (64 - count) := by
  rw [← BitVec.shiftRight_add]
  congr 1
  omega

theorem left_carry (word : BitVec 64) (count : Nat) (bound : count < 64) :
    (word <<< 1) <<< (63 - count) = word <<< (64 - count) := by
  rw [← BitVec.shiftLeft_add]
  congr 1
  omega

end UInt256Proof.Shift

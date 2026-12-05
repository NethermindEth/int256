import UInt256.Methods.Shift.Contract

open CIL

namespace UInt256Proof.Shift

theorem mask_count (count : W32) : (count &&& (63 : W32)).toNat = count.toNat % 64 := by
  simp only [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod count.toNat 6

theorem mask_count_bound (count : W32) : (count &&& (63 : W32)).toNat < 64 := by
  rw [mask_count]
  exact Nat.mod_lt _ (by decide)

theorem carry_count (count : W32) :
    ((63 : W32) - (count &&& 63)).toNat = 63 - count.toNat % 64 := by
  have bound := mask_count_bound count
  rw [BitVec.toNat_sub, mask_count]
  change (2^32 - count.toNat % 64 + 63) % 2^32 = 63 - count.toNat % 64
  omega

theorem word_count_signed (count : W32) : (count.sshiftRight 6).toInt = count.toInt / 64 := by
  simp [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]

theorem word_count_negative (count : W32) :
    (count.sshiftRight 6).toInt < 0 ↔ count.toInt < 0 := by
  rw [word_count_signed]
  omega

theorem count_nonnegative_cast (count : W32) (nonnegative : 0 ≤ count.toInt) :
    count.toInt = (count.toNat : Int) := by
  have bound := count.isLt
  rw [BitVec.toInt_eq_toNat_cond] at nonnegative ⊢
  split <;> omega

theorem word_count_eq (count : W32) (nonnegative : 0 ≤ count.toInt)
    (word : Nat) (small : word < 4) (selected : count.toNat / 64 = word) :
    count.sshiftRight 6 = BitVec.ofNat 32 word := by
  have wordNat : (BitVec.ofNat 32 word).toNat = word := by
    rw [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    omega
  have wordInt : (BitVec.ofNat 32 word).toInt = (word : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, wordNat]
    split <;> omega
  apply BitVec.eq_of_toInt_eq
  rw [word_count_signed, count_nonnegative_cast count nonnegative, wordInt]
  omega

theorem word_negative_unsigned (count : W32) (negative : (count.sshiftRight 6).toInt < 0) :
    ¬ (count.sshiftRight 6).toNat < 4 := by
  have bound := (count.sshiftRight 6).isLt
  rw [BitVec.toInt_eq_toNat_cond] at negative
  split at negative <;> omega

theorem mask_zero (count : W32) (multiple : count.toNat % 64 = 0) :
    count &&& (63 : W32) = (0 : W32) := by
  change count &&& (63 : W32) = BitVec.ofNat 32 0
  apply BitVec.eq_of_toNat_eq
  simpa only [mask_count, BitVec.toNat_ofNat] using multiple

end UInt256Proof.Shift

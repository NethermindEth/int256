import Nethermind.Int256.ReciprocalSteps

/-!
# The words of the reciprocal computation

The value of each intermediate word of `Reciprocal2By1`, given the bounds `ReciprocalSteps` proves
for it, so that no word operation wraps except where the algorithm intends it to. Each lemma takes
only the facts its word needs.
-/

namespace Nethermind.Int256.Division

theorem d40_toNat (d : BitVec 64) : ((d >>> 24) + 1).toNat = d.toNat / 2 ^ 24 + 1 := by
  have := d.isLt
  have one : (1 : BitVec 64).toNat = 1 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, one]
  omega

theorem v1_toNat (v0 d40 : BitVec 64) (large : v0.toNat ≤ 2045)
    (X_lt : v0.toNat * v0.toNat * d40.toNat < 2 ^ 62)
    (q_le : v0.toNat * v0.toNat * d40.toNat / 2 ^ 40 + 1 ≤ 2 ^ 11 * v0.toNat) :
    ((v0 <<< 11) - ((v0 * v0 * d40) >>> 40) - 1).toNat =
      2 ^ 11 * v0.toNat - v0.toNat * v0.toNat * d40.toNat / 2 ^ 40 - 1 := by
  have sq : v0.toNat * v0.toNat < 2 ^ 64 := by
    have := Nat.mul_le_mul large large
    omega
  have one : (1 : BitVec 64).toNat = 1 := rfl
  rw [BitVec.toNat_sub ((v0 <<< 11) - ((v0 * v0 * d40) >>> 40)) 1,
    BitVec.toNat_sub (v0 <<< 11) ((v0 * v0 * d40) >>> 40), BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    BitVec.toNat_mul (v0 * v0) d40, BitVec.toNat_mul v0 v0, Nat.mod_eq_of_lt sq,
    Nat.mod_eq_of_lt (show v0.toNat * v0.toNat * d40.toNat < 2 ^ 64 by omega), Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, one]
  omega

theorem w_toNat (v1 d40 : BitVec 64) (le : v1.toNat * d40.toNat ≤ 2 ^ 60) :
    (0x1000000000000000#64 - v1 * d40).toNat = 2 ^ 60 - v1.toNat * d40.toNat := by
  have top : (0x1000000000000000#64).toNat = 2 ^ 60 := rfl
  rw [BitVec.toNat_sub, BitVec.toNat_mul, top]
  omega

theorem v2_toNat (v1 w : BitVec 64) (v1lt : v1.toNat < 2 ^ 21) (P : v1.toNat * w.toNat < 2 ^ 64) :
    ((v1 <<< 13) + ((v1 * w) >>> 47)).toNat = 2 ^ 13 * v1.toNat + v1.toNat * w.toNat / 2 ^ 47 := by
  rw [BitVec.toNat_add (v1 <<< 13) ((v1 * w) >>> 47), BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    BitVec.toNat_mul v1 w, Nat.mod_eq_of_lt P,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

theorem d0_toNat (d : BitVec 64) : (d &&& (1 : BitVec 64)).toNat = d.toNat % 2 := by
  have one : (1 : BitVec 64).toNat = 1 := rfl
  rw [BitVec.toNat_and, one, Nat.and_one_is_mod]

theorem d63_toNat (d : BitVec 64) : ((d >>> 1) + (d &&& (1 : BitVec 64))).toNat = d.toNat / 2 + d.toNat % 2 := by
  have := d.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, d0_toNat]
  omega

/-- `e = (v2 >> 1 & -d0) - v2·d63` halves the error `2^97 - v2·d`, less its odd part. -/
theorem e_toNat (v2 d : BitVec 64) (norm : topBit ≤ d.toNat) (lo : v2.toNat * d.toNat + 1 ≤ 2 ^ 97)
    (hi : 2 ^ 97 < v2.toNat * d.toNat + d.toNat + 2 ^ 63) :
    2 * (((v2 >>> 1) &&& ((0 : BitVec 64) - (d &&& (1 : BitVec 64)))) - v2 * ((d >>> 1) + (d &&& (1 : BitVec 64)))).toNat +
      v2.toNat % 2 * (d.toNat % 2) = 2 ^ 97 - v2.toNat * d.toNat := by
  rw [topBit_eq] at norm
  have dlt := d.isLt
  have zero : (0 : BitVec 64).toNat = 0 := rfl
  have halves := mul_halves v2.toNat d.toNat
  rw [BitVec.toNat_sub ((v2 >>> 1) &&& ((0 : BitVec 64) - (d &&& (1 : BitVec 64)))) (v2 * ((d >>> 1) + (d &&& (1 : BitVec 64)))),
    BitVec.toNat_and (v2 >>> 1) ((0 : BitVec 64) - (d &&& (1 : BitVec 64))), BitVec.toNat_mul v2 ((d >>> 1) + (d &&& (1 : BitVec 64))),
    BitVec.toNat_ushiftRight, d63_toNat, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one d.toNat with h | h
  · have mask : ((0 : BitVec 64) - (d &&& (1 : BitVec 64))).toNat = 0 := by
      rw [BitVec.toNat_sub, d0_toNat, zero, h]
    rw [mask, Nat.and_zero, h]
    rw [h] at halves
    simp only [Nat.add_zero, Nat.mul_zero] at halves ⊢
    omega
  · have mask : ((0 : BitVec 64) - (d &&& (1 : BitVec 64))).toNat = 2 ^ 64 - 1 := by
      rw [BitVec.toNat_sub, d0_toNat, zero, h]
    rw [mask, Nat.and_two_pow_sub_one_eq_mod, h, Nat.mul_add v2.toNat (d.toNat / 2) 1]
    rw [h] at halves
    simp only [Nat.mul_one] at halves ⊢
    omega

theorem v3_toNat (v2 e : BitVec 64) (u : Nat) (hu : 2 ^ 31 * v2.toNat + v2.toNat * e.toNat / 2 ^ 65 = u)
    (u64 : 2 ^ 64 ≤ u) (u65 : u < 2 ^ 65) :
    ((CIL.WideMultiply.high64 v2 e >>> 1) + (v2 <<< 31)).toNat = u - 2 ^ 64 := by
  have := v2.isLt
  rw [BitVec.toNat_add (CIL.WideMultiply.high64 v2 e >>> 1) (v2 <<< 31), BitVec.toNat_ushiftRight,
    BitVec.toNat_shiftLeft, high64_toNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  omega

/-- The last step adds one exactly when the remainder `ε3` exceeds `d`. -/
theorem v4_toNat (v3 d : BitVec 64) (u : Nat) (norm : topBit ≤ d.toNat) (v3v : v3.toNat = u - 2 ^ 64)
    (u64 : 2 ^ 64 ≤ u) (u65 : u < 2 ^ 65)
    (final : (u - 2 ^ 64 + 2 ^ 64 * 2 ^ 64 - ((u - 2 ^ 64) * d.toNat + d.toNat) / 2 ^ 64 - d.toNat) % 2 ^ 64 =
      (2 ^ 128 - 1) / d.toNat - 2 ^ 64) :
    (v3 - (CIL.WideMultiply.high64 v3 d + (if ~~~d < v3 * d then 1 else 0)) - d).toNat =
      (2 ^ 128 - 1) / d.toNat - 2 ^ 64 := by
  rw [topBit_eq] at norm
  have dlt := d.isLt
  have one : (1 : BitVec 64).toNat = 1 := rfl
  have zero : (0 : BitVec 64).toNat = 0 := rfl
  have hi := high64_toNat v3 d
  rw [v3v] at hi
  have lo : (v3 * d).toNat = (u - 2 ^ 64) * d.toNat % 2 ^ 64 := by rw [BitVec.toNat_mul, v3v]
  have notd : (~~~d).toNat = 2 ^ 64 - 1 - d.toNat := by rw [BitVec.toNat_not]
  have below : (u - 2 ^ 64) * d.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' (by omega) dlt
  generalize hP : (u - 2 ^ 64) * d.toNat = P at hi lo below final
  by_cases c : ~~~d < v3 * d
  · have c' := (BitVec.lt_def).1 c
    rw [notd, lo] at c'
    rw [if_pos c, BitVec.toNat_sub (v3 - (CIL.WideMultiply.high64 v3 d + 1)) d,
      BitVec.toNat_sub v3 (CIL.WideMultiply.high64 v3 d + 1), BitVec.toNat_add, hi, v3v, one]
    omega
  · have c' := Nat.le_of_not_lt (fun h => c ((BitVec.lt_def).2 h))
    rw [notd, lo] at c'
    rw [if_neg c, BitVec.toNat_sub (v3 - (CIL.WideMultiply.high64 v3 d + 0)) d,
      BitVec.toNat_sub v3 (CIL.WideMultiply.high64 v3 d + 0), BitVec.toNat_add, hi, v3v, zero]
    omega

end Nethermind.Int256.Division

import CIL.ScalarIntrinsics
import Nethermind.Int256.DivRem2By1

/-!
# Leading and trailing zero counts

`DivideBy64Bits` normalises its divisor by its leading zero count, and `DivideFull` recognises a
power-of-two divisor limb by `y &&& (y - 1) = 0` and divides it out by its trailing zero count.
-/

namespace Nethermind.Int256.Division

/-- The length of the longest prefix of `0, 1, …, w - 1` satisfying `p`: every index below it
    satisfies `p`, and the index at it, if any, does not. -/
theorem takeWhile_range (w : Nat) (p : Nat → Bool) :
    ((List.range w).takeWhile p).length ≤ w ∧
      (∀ i, i < ((List.range w).takeWhile p).length → p i = true) ∧
      (((List.range w).takeWhile p).length < w → p ((List.range w).takeWhile p).length = false) := by
  rw [List.takeWhile_eq_take_findIdx_not, List.length_take, List.length_range]
  have le : (List.range w).findIdx (fun a => !p a) ≤ w := by
    have := List.findIdx_le_length (p := fun a => !p a) (xs := List.range w)
    simpa using this
  rw [Nat.min_eq_left le]
  refine ⟨le, fun i hi => ?_, fun hk => ?_⟩
  · have := List.not_of_lt_findIdx hi
    simpa using this
  · have := List.findIdx_getElem (xs := List.range w) (p := fun a => !p a) (w := by simpa using hk)
    simpa using this

/-- A positive number whose lowest set bit is `t` and that shares no bit with its predecessor is `2^t`. -/
theorem pow_of_and_pred (n t : Nat) (zeroBelow : ∀ i, i < t → n.testBit i = false)
    (bit : n.testBit t = true) (andZero : n &&& (n - 1) = 0) : n = 2 ^ t := by
  have low : n % 2 ^ t = 0 := Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases h : i < t
    · simp [h, zeroBelow i h]
    · simp [h]
  have split : n = 2 ^ t * (n / 2 ^ t) := by
    have := Nat.div_add_mod n (2 ^ t)
    omega
  generalize hm : n / 2 ^ t = m at split
  have odd : m % 2 = 1 := by
    have := Nat.testBit_div_two_pow (n := t) n 0
    rw [hm, Nat.zero_add, bit, Nat.testBit_zero] at this
    simpa using this
  by_cases one : m = 1
  · rw [split, one, Nat.mul_one]
  · exfalso
    have k_ne : m - 1 ≠ 0 := by omega
    obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero k_ne
    have j_pos : j ≠ 0 := by
      rintro rfl
      rw [Nat.testBit_zero] at hj
      simp at hj
      omega
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have halves : m / 2 ^ 1 = (m - 1) / 2 ^ 1 := by
      simp only [Nat.pow_one]
      omega
    have same : m.testBit (i + 1) = (m - 1).testBit (i + 1) := by
      rw [← Nat.testBit_div_two_pow (n := 1) m, ← Nat.testBit_div_two_pow (n := 1) (m - 1), halves]
    have nBit : n.testBit (i + 1 + t) = true := by
      rw [← Nat.testBit_div_two_pow, hm, same]
      exact hj
    have predEq : n - 1 = 2 ^ t * (m - 1) + (2 ^ t - 1) := by
      have p := Nat.two_pow_pos t
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [split, Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one]
      omega
    have predBit : (n - 1).testBit (i + 1 + t) = true := by
      rw [predEq, Nat.testBit_two_pow_mul_add _ (Nat.sub_lt (Nat.two_pow_pos t) Nat.one_pos), if_neg (by omega),
        show i + 1 + t - t = i + 1 by omega]
      exact hj
    have := congrArg (fun v => v.testBit (i + 1 + t)) andZero
    simp [Nat.testBit_and, nBit, predBit] at this

/-- A nonzero word sharing no bit with its predecessor is two to the power of its trailing zero count. -/
theorem trailingZeros_pow (y : BitVec 64) (nz : y ≠ 0) (single : y &&& (y - 1) = 0) :
    CIL.trailingZeros y < 64 ∧ y.toNat = 2 ^ CIL.trailingZeros y := by
  obtain ⟨_, below, stop⟩ : CIL.trailingZeros y ≤ 64 ∧
      (∀ i, i < CIL.trailingZeros y → (!y.getLsbD i) = true) ∧
      (CIL.trailingZeros y < 64 → (!y.getLsbD (CIL.trailingZeros y)) = false) :=
    takeWhile_range 64 (fun i => !y.getLsbD i)
  generalize CIL.trailingZeros y = t at below stop ⊢
  have below' : ∀ i, i < t → y.getLsbD i = false := fun i hi => by
    have := below i hi
    simpa using this
  have tlt : t < 64 := by
    rcases Nat.lt_or_ge t 64 with h | h
    · exact h
    · exfalso
      apply nz
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [below' i (by omega)]
  refine ⟨tlt, ?_⟩
  have bit : y.toNat.testBit t = true := by
    have := stop tlt
    rw [BitVec.testBit_toNat]
    simpa using this
  have pred : (y - 1).toNat = y.toNat - 1 := by
    have pos : y.toNat ≠ 0 := by
      intro h
      exact nz (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    have one : (1 : BitVec 64).toNat = 1 := rfl
    have := y.isLt
    rw [BitVec.toNat_sub, one]
    omega
  have andZero : y.toNat &&& (y.toNat - 1) = 0 := by
    have := congrArg BitVec.toNat single
    rw [BitVec.toNat_and, pred] at this
    exact this
  exact pow_of_and_pred y.toNat t (fun i hi => by rw [BitVec.testBit_toNat]; exact below' i hi) bit andZero

/-- Shifting a nonzero word left by its leading zero count sets its top bit without overflow. -/
theorem leadingZeros_norm (y : BitVec 64) (nz : y ≠ 0) :
    CIL.leadingZeros y < 64 ∧ topBit ≤ y.toNat * 2 ^ CIL.leadingZeros y ∧
      y.toNat * 2 ^ CIL.leadingZeros y < 2 ^ 64 := by
  rw [topBit_eq]
  obtain ⟨_, below, stop⟩ : CIL.leadingZeros y ≤ 64 ∧
      (∀ i, i < CIL.leadingZeros y → (!y.getLsbD (64 - 1 - i)) = true) ∧
      (CIL.leadingZeros y < 64 → (!y.getLsbD (64 - 1 - CIL.leadingZeros y)) = false) :=
    takeWhile_range 64 (fun i => !y.getLsbD (64 - 1 - i))
  generalize CIL.leadingZeros y = s at below stop ⊢
  have below' : ∀ i, i < s → y.getLsbD (63 - i) = false := fun i hi => by
    have := below i hi
    simpa using this
  have clear : ∀ i, 64 - s ≤ i → y.toNat.testBit i = false := fun i hi => by
    rw [BitVec.testBit_toNat]
    rcases Nat.lt_or_ge i 64 with h | h
    · have := below' (63 - i) (by omega)
      rwa [show 63 - (63 - i) = i by omega] at this
    · exact BitVec.getLsbD_of_ge y i h
  have slt : s < 64 := by
    rcases Nat.lt_or_ge s 64 with h | h
    · exact h
    · exfalso
      apply nz
      apply BitVec.eq_of_toNat_eq
      have := Nat.lt_pow_two_of_testBit y.toNat (n := 0) fun i _ => clear i (by omega)
      rw [Nat.pow_zero] at this
      rw [show y.toNat = 0 by omega]
      rfl
  have top : y.toNat.testBit (63 - s) = true := by
    have := stop slt
    rw [BitVec.testBit_toNat]
    simpa using this
  have lt := Nat.lt_pow_two_of_testBit y.toNat clear
  have ge := Nat.ge_two_pow_of_testBit top
  refine ⟨slt, ?_, ?_⟩
  · have := Nat.mul_le_mul_right (2 ^ s) ge
    rwa [← Nat.pow_add, show 63 - s + s = 63 by omega] at this
  · have := Nat.mul_lt_mul_of_pos_right lt (Nat.two_pow_pos s)
    rwa [← Nat.pow_add, show 64 - s + s = 64 by omega] at this

end Nethermind.Int256.Division

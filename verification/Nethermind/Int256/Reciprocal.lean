import Nethermind.Int256.ReciprocalSteps

/-!
# The reciprocal of a normalised word

`UInt256.Reciprocal2By1` computes `reciprocal d = ⌊(2^128 - 1) / d⌋ - 2^64` for `2^63 ≤ d` by a table
seed and three Newton refinements (Möller and Granlund, "Improved division by invariant integers",
Algorithm 2). `reciprocalSteps_eq` shows the code's word arithmetic returns it exactly.

Each step is bounded by an exact integer identity for its error:

* `v0`, the seed `⌊523520 / d9⌋` for `d9 = ⌊d / 2^55⌋`, has `|2^50 - v0·d40| ≤ 5·2^39`
  (`seed_bounds`, checked for all 256 table entries) with `d40 = ⌊d / 2^24⌋ + 1`;
* `e1 = 2^60 - v1·d40` has `2^40·e1 = ρ² + d40·(2^40 - X mod 2^40)`, so `1 ≤ e1 ≤ 29·2^38`;
* `e2 = 2^97 - v2·d` has `2^47·e2 = 2^24·e1² + v1·e1·δ + 2^60·v1·δ + (P mod 2^47)·d` with
  `δ = 2^24·d40 - d`, so `1 ≤ e2 < d + 2^63`;
* `ε3 = 2^128 - (2^64 + v3)·d` has `2^66·ε3 = e2² + s·(2^97 - e2) + 2·m·d`, so `1 ≤ ε3 < 2d`;
* the last step adds one exactly when `ε3 > d`.
-/

namespace Nethermind.Int256.Division

/-- `Reciprocal2By1(d)` with the table entry `v0` it read, in its own word arithmetic. -/
def reciprocalSteps (d v0 : BitVec 64) : BitVec 64 :=
  let d40 := (d >>> 24) + 1
  let v1 := (v0 <<< 11) - ((v0 * v0 * d40) >>> 40) - 1
  let v2 := (v1 <<< 13) + ((v1 * (0x1000000000000000#64 - v1 * d40)) >>> 47)
  let d0 := d &&& 1
  let d63 := (d >>> 1) + d0
  let e := ((v2 >>> 1) &&& (0 - d0)) - v2 * d63
  let v3 := (CIL.WideMultiply.high64 v2 e >>> 1) + (v2 <<< 31)
  let prodHi := CIL.WideMultiply.high64 v3 d + (if ~~~d < v3 * d then 1 else 0)
  v3 - prodHi - d

/-- `Reciprocal2By1`'s word arithmetic, fed the table entry for `d`, returns `reciprocal d`. -/
theorem reciprocalSteps_eq (d v0 : BitVec 64) (norm : 2 ^ 63 ≤ d.toNat) (hv0 : v0.toNat = seed (d.toNat / 2 ^ 55)) :
    reciprocalSteps d v0 = reciprocal d := by
  apply BitVec.eq_of_toNat_eq
  rw [reciprocal_toNat d norm]
  have dlt := d.isLt
  have one : (1 : BitVec 64).toNat = 1 := rfl
  have zero : (0 : BitVec 64).toNat = 0 := rfl
  obtain ⟨rlo, rhi, s1, s2⟩ := rho_bounds d.toNat norm dlt
  rw [← hv0] at rlo rhi s1 s2
  obtain ⟨X_lt, q_le, p_le, e1_le⟩ := step1 v0.toNat (d.toNat / 2 ^ 24 + 1) (by omega) (by omega) s1 s2 rlo rhi
  have sq : v0.toNat * v0.toNat < 2 ^ 64 := by
    have := Nat.mul_le_mul s2 s2
    omega
  simp only [reciprocalSteps]
  -- d40
  generalize hd40 : (d >>> 24) + 1 = d40
  have d40v : d40.toNat = d.toNat / 2 ^ 24 + 1 := by
    rw [← hd40, BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, one]
    omega
  -- v1
  generalize hv1 : (v0 <<< 11) - ((v0 * v0 * d40) >>> 40) - 1 = v1
  have v1v : v1.toNat = 2 ^ 11 * v0.toNat - v0.toNat * v0.toNat * (d.toNat / 2 ^ 24 + 1) / 2 ^ 40 - 1 := by
    rw [← hv1]
    simp only [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_mul, d40v,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, one]
    rw [Nat.mod_eq_of_lt sq, Nat.mod_eq_of_lt (show v0.toNat * v0.toNat * (d.toNat / 2 ^ 24 + 1) < 2 ^ 64 by omega)]
    omega
  rw [← v1v] at p_le e1_le
  -- e1 and v2
  generalize hw : 0x1000000000000000#64 - v1 * d40 = w
  have wv : w.toNat = 2 ^ 60 - v1.toNat * (d.toNat / 2 ^ 24 + 1) := by
    rw [← hw, BitVec.toNat_sub, BitVec.toNat_mul, d40v]
    have : (0x1000000000000000#64).toNat = 2 ^ 60 := rfl
    rw [this]
    omega
  generalize hE1 : 2 ^ 60 - v1.toNat * (d.toNat / 2 ^ 24 + 1) = E1 at wv e1_le
  obtain ⟨v1lt, Plt, v2lo, v2hi⟩ := step2 v1.toNat E1 d.toNat norm dlt (by omega) (by omega) e1_le
  generalize hv2 : (v1 <<< 13) + ((v1 * w) >>> 47) = v2
  have v2v : v2.toNat = 2 ^ 13 * v1.toNat + v1.toNat * E1 / 2 ^ 47 := by
    rw [← hv2]
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_mul, wv,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  rw [← v2v] at v2lo v2hi
  -- d0, d63 and e
  generalize hd0 : d &&& 1 = d0
  have d0v : d0.toNat = d.toNat % 2 := by
    rw [← hd0, BitVec.toNat_and, one, Nat.and_one_is_mod]
  generalize hd63 : (d >>> 1) + d0 = d63
  have d63v : d63.toNat = d.toNat / 2 + d.toNat % 2 := by
    rw [← hd63, BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, d0v]
    omega
  have halves := mul_halves v2.toNat d.toNat
  generalize he : ((v2 >>> 1) &&& (0 - d0)) - v2 * d63 = e
  have ev : 2 * e.toNat + v2.toNat % 2 * (d.toNat % 2) = 2 ^ 97 - v2.toNat * d.toNat := by
    rw [← he, BitVec.toNat_sub, BitVec.toNat_and, BitVec.toNat_mul, BitVec.toNat_ushiftRight, d63v,
      Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one d.toNat with h | h
    · have mask : (0 - d0).toNat = 0 := by rw [BitVec.toNat_sub, d0v, zero, h]; omega
      simp only [mask, Nat.and_zero, h, Nat.add_zero, Nat.mul_zero]
      simp only [h, Nat.mul_zero, Nat.add_zero] at halves
      omega
    · have mask : (0 - d0).toNat = 2 ^ 64 - 1 := by rw [BitVec.toNat_sub, d0v, zero, h]; omega
      simp only [mask, Nat.and_two_pow_sub_one_eq_mod, h, Nat.mul_add, Nat.mul_one]
      simp only [h, Nat.mul_one] at halves
      omega
  -- v3
  obtain ⟨ulo, uhi⟩ := step3 v2.toNat e.toNat (2 ^ 97 - v2.toNat * d.toNat) (v2.toNat % 2 * (d.toNat % 2)) d.toNat
    norm dlt (by omega) (by omega) (by omega) ev (by
      rcases Nat.mod_two_eq_zero_or_one d.toNat with h | h <;> rw [h] <;> omega)
  generalize hv3 : (CIL.WideMultiply.high64 v2 e >>> 1) + (v2 <<< 31) = v3
  generalize hu : 2 ^ 31 * v2.toNat + v2.toNat * e.toNat / 2 ^ 65 = u at ulo uhi
  obtain ⟨u64, u65, final⟩ := step4 u d.toNat norm dlt ulo uhi
  have v3v : v3.toNat = u - 2 ^ 64 := by
    rw [← hv3]
    simp only [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, high64_toNat,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  -- v4
  have hi := high64_toNat v3 d
  rw [v3v] at hi
  have lo : (v3 * d).toNat = (u - 2 ^ 64) * d.toNat % 2 ^ 64 := by rw [BitVec.toNat_mul, v3v]
  have notd : (~~~d).toNat = 2 ^ 64 - 1 - d.toNat := by rw [BitVec.toNat_not]
  have below : (u - 2 ^ 64) * d.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' (by omega) dlt
  by_cases c : ~~~d < v3 * d
  · have c' := (BitVec.lt_def).1 c
    rw [notd, lo] at c'
    simp only [c, ↓reduceIte, BitVec.toNat_sub, BitVec.toNat_add, hi, v3v, one]
    omega
  · have c' := Nat.le_of_not_lt (fun h => c ((BitVec.lt_def).2 h))
    rw [notd, lo] at c'
    simp only [c, ↓reduceIte, BitVec.toNat_sub, BitVec.toNat_add, hi, v3v, zero]
    omega

end Nethermind.Int256.Division

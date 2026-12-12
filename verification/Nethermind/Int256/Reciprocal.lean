import Nethermind.Int256.ReciprocalWords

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
theorem reciprocalSteps_eq (d v0 : BitVec 64) (norm : topBit ≤ d.toNat) (hv0 : v0.toNat = seed (seedIndex d.toNat)) :
    reciprocalSteps d v0 = reciprocal d := by
  rw [topBit_eq] at norm
  apply BitVec.eq_of_toNat_eq
  rw [reciprocal_toNat d norm]
  have dlt := d.isLt
  obtain ⟨rlo, rhi, s1, s2⟩ := rho_bounds d.toNat norm dlt
  rw [← hv0] at rlo rhi s1 s2
  have d40v := d40_toNat d
  obtain ⟨X_lt, q_le, p_le, e1_le⟩ :=
    step1 v0.toNat (d.toNat / 2 ^ 24 + 1) (by omega) (by omega) s1 s2 rlo rhi
  simp only [reciprocalSteps]
  generalize (d >>> 24) + 1 = d40 at d40v ⊢
  rw [← d40v] at X_lt q_le p_le e1_le
  have v1v := v1_toNat v0 d40 s2 X_lt q_le
  generalize (v0 <<< 11) - ((v0 * v0 * d40) >>> 40) - 1 = v1 at v1v ⊢
  rw [← v1v] at p_le e1_le
  have wv := w_toNat v1 d40 (by omega)
  generalize 0x1000000000000000#64 - v1 * d40 = w at wv ⊢
  obtain ⟨v1lt, Plt, v2lo, v2hi⟩ := step2 v1.toNat w.toNat d.toNat norm dlt
    (by rw [wv, ← d40v]; omega) (by rw [wv]; omega) (by rw [wv]; omega)
  have v2v := v2_toNat v1 w v1lt Plt
  generalize (v1 <<< 13) + ((v1 * w) >>> 47) = v2 at v2v ⊢
  rw [← v2v] at v2lo v2hi
  have ev := e_toNat v2 d norm v2lo v2hi
  generalize ((v2 >>> 1) &&& ((0 : BitVec 64) - (d &&& (1 : BitVec 64)))) - v2 * ((d >>> 1) + (d &&& (1 : BitVec 64))) = e at ev ⊢
  obtain ⟨ulo, uhi⟩ := step3 v2.toNat e.toNat (2 ^ 97 - v2.toNat * d.toNat) (v2.toNat % 2 * (d.toNat % 2)) d.toNat
    norm dlt (by omega) (by omega) (by omega) ev (by
      rcases Nat.mod_two_eq_zero_or_one d.toNat with h | h <;> rw [h] <;> omega)
  generalize hu : 2 ^ 31 * v2.toNat + v2.toNat * e.toNat / 2 ^ 65 = u at ulo uhi
  obtain ⟨u64, u65, final⟩ := step4 u d.toNat norm dlt ulo uhi
  have v3v := v3_toNat v2 e u hu u64 u65
  generalize (CIL.WideMultiply.high64 v2 e >>> 1) + (v2 <<< 31) = v3 at v3v ⊢
  exact v4_toNat v3 d u norm v3v u64 u65 final

end Nethermind.Int256.Division

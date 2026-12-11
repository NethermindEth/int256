import Nethermind.Int256.DivRem2By1

/-!
# One step of Knuth's Algorithm D

A step of schoolbook division by a two-limb normalised divisor `V = v1·B + v0` estimates the next
quotient digit of `U = (u4·B + u3)·B + u2` from the top limbs alone (Knuth, TAOCP vol. 2, 4.3.1,
Algorithm D and Theorem B): `q̂ = ⌊(u4·B + u3) / v1⌋`, capped at `B - 1`. The estimate is never below
the true digit and, for `v1 ≥ B/2`, at most two above it; the test `q̂·v0 > r̂·B + u2` is exactly
`q̂·V > U`.
-/

namespace Nethermind.Int256.Division

/-- The true digit is below `B` while the top two limbs are below the divisor. -/
theorem knuth_digit_lt (B v1 v0 T u2 : Nat) (u2lt : u2 < B) (top : T < v1 * B + v0) :
    (T * B + u2) / (v1 * B + v0) < B := by
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  have := Nat.mul_le_mul_right B (show T + 1 ≤ v1 * B + v0 by omega)
  rw [Nat.add_mul, Nat.one_mul] at this
  rw [Nat.mul_comm B]
  omega

/-- The estimate from the top limbs is never below the true digit. -/
theorem knuth_digit_le (B v1 v0 T u2 : Nat) (pos : 0 < v1) (u2lt : u2 < B) :
    (T * B + u2) / (v1 * B + v0) ≤ T / v1 := by
  have Bpos : 0 < B := by omega
  calc (T * B + u2) / (v1 * B + v0) ≤ (T * B + u2) / (v1 * B) :=
        Nat.div_le_div_left (Nat.le_add_right _ _) (Nat.mul_pos pos Bpos)
    _ = (T * B + u2) / B / v1 := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm v1 B]
    _ = T / v1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ Bpos, Nat.div_eq_of_lt u2lt, Nat.zero_add]

/-- For a normalised top limb `v1 ≥ B/2`, any digit `t < B` with `t·v1 ≤ T` is at most two above the true
digit; this covers both the estimate `⌊T / v1⌋` and its cap `B - 1`. -/
theorem knuth_estimate_le (B v1 v0 T u2 t : Nat) (hB : B ≤ 2 * v1) (v0lt : v0 < B) (tlt : t < B)
    (tv : t * v1 ≤ T) :
    t ≤ (T * B + u2) / (v1 * B + v0) + 2 := by
  have pos : 0 < v1 * B + v0 := by
    have := Nat.mul_pos (show 0 < v1 by omega) (show 0 < B by omega)
    omega
  suffices h : (t - 2) * (v1 * B + v0) ≤ T * B + u2 by
    have := (Nat.le_div_iff_mul_le pos).2 h
    omega
  rcases Nat.lt_or_ge t 2 with small | big
  · rw [show t - 2 = 0 by omega, Nat.zero_mul]
    exact Nat.zero_le _
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
    rw [Nat.add_sub_cancel]
    rw [Nat.add_mul] at tv
    have a2 : s * v0 ≤ B * B := Nat.mul_le_mul (by omega) (by omega)
    have a3 : B * B ≤ 2 * v1 * B := Nat.mul_le_mul_right B hB
    have a4 : (s * v1 + 2 * v1) * B ≤ T * B := Nat.mul_le_mul_right B tv
    have e : s * (v1 * B + v0) = s * v1 * B + s * v0 := by grind
    have e2 : (s * v1 + 2 * v1) * B = s * v1 * B + 2 * v1 * B := Nat.add_mul _ _ _
    rw [e]
    omega

/-- A remainder estimate that has carried past `B` always passes the test. -/
theorem knuth_test_carry (B v0 rh u2 qh : Nat) (qlt : qh < B) (v0lt : v0 < B) (carry : B ≤ rh) :
    qh * v0 ≤ rh * B + u2 := by
  have := Nat.mul_le_mul (Nat.le_of_lt qlt) (Nat.le_of_lt v0lt)
  have := Nat.mul_le_mul_right B carry
  omega

/-- Up to two exact corrections bring an estimate at most two above the true digit down to it. -/
theorem knuth_corrected (V U qh : Nat) (lo : U / V ≤ qh) (hi : qh ≤ U / V + 2) (pos : 0 < V) :
    ∀ q1, q1 = (if U < qh * V then qh - 1 else qh) →
      (if U < q1 * V then q1 - 1 else q1) = U / V := by
  have below : ∀ t, U / V < t → U < t * V := fun t h => by
    have := (Nat.div_lt_iff_lt_mul pos).1 h
    exact this
  have above : ∀ t, t ≤ U / V → ¬ U < t * V := fun t h => by
    have := (Nat.le_div_iff_mul_le pos).1 h
    omega
  intro q1 hq
  subst hq
  rcases (show qh = U / V ∨ qh = U / V + 1 ∨ qh = U / V + 2 by omega) with e | e | e <;> subst e
  · rw [if_neg (above (U / V) (Nat.le_refl _)), if_neg (above (U / V) (Nat.le_refl _))]
  · rw [if_pos (below (U / V + 1) (by omega)), show U / V + 1 - 1 = U / V by omega,
      if_neg (above (U / V) (Nat.le_refl _))]
  · rw [if_pos (below (U / V + 2) (by omega)), show U / V + 2 - 1 = U / V + 1 by omega,
      if_pos (below (U / V + 1) (by omega))] <;>
      omega

/-- With `q̂·v1 ≤ T` and `r̂ = T - q̂·v1`, the test against the next limb is the test against `U`. -/
theorem knuth_test (B v1 v0 T u2 qh : Nat) (le : qh * v1 ≤ T) :
    qh * (v1 * B + v0) ≤ T * B + u2 ↔ qh * v0 ≤ (T - qh * v1) * B + u2 := by
  have e1 : qh * (v1 * B + v0) = qh * v1 * B + qh * v0 := by grind
  have e2 : T * B = (T - qh * v1) * B + qh * v1 * B := by
    rw [← Nat.add_mul, Nat.sub_add_cancel le]
  rw [e1, e2]
  omega

end Nethermind.Int256.Division

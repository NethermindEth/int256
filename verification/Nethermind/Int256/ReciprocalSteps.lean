import Nethermind.Int256.ReciprocalSeed

/-! The error bound of each refinement step of `Reciprocal2By1`, in exact integer arithmetic. -/

namespace Nethermind.Int256.Division

theorem square_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

/-- The seed's error `ρ = 2^50 - v0·d40` is at most `5·2^39`. -/
theorem rho_bounds (D : Nat) (lo : topBit ≤ D) (hi : D < 2 ^ 64) :
    2 ^ 50 - 5 * 2 ^ 39 ≤ seed (seedIndex D) * (D / 2 ^ 24 + 1) ∧
      seed (seedIndex D) * (D / 2 ^ 24 + 1) ≤ 2 ^ 50 + 5 * 2 ^ 39 ∧
      1024 ≤ seed (seedIndex D) ∧ seed (seedIndex D) ≤ 2045 := by
  rw [seedIndex_eq]
  rw [topBit_eq] at lo
  have index : D / 2 ^ 55 - 256 < 256 := by omega
  obtain ⟨below, above⟩ := seed_bounds _ index
  obtain ⟨small, large⟩ := seed_range _ index
  have e1 : 256 + (D / 2 ^ 55 - 256) = D / 2 ^ 55 := by omega
  have e2 : 257 + (D / 2 ^ 55 - 256) = D / 2 ^ 55 + 1 := by omega
  rw [e1] at below small large
  rw [e1, e2] at above
  have l : D / 2 ^ 55 * 2 ^ 31 + 1 ≤ D / 2 ^ 24 + 1 := by omega
  have h : D / 2 ^ 24 + 1 ≤ (D / 2 ^ 55 + 1) * 2 ^ 31 := by omega
  exact ⟨Nat.le_trans below (Nat.mul_le_mul_left _ l), Nat.le_trans (Nat.mul_le_mul_left _ h) above, small, large⟩

/-- The first Newton step: `e1 = 2^60 - v1·d40` lies in `[1, 29·2^38]`. -/
theorem step1 (v0 d40 : Nat) (lo : 2 ^ 39 < d40) (hi : d40 ≤ 2 ^ 40) (small : 1024 ≤ v0) (large : v0 ≤ 2045)
    (below : 2 ^ 50 - 5 * 2 ^ 39 ≤ v0 * d40) (above : v0 * d40 ≤ 2 ^ 50 + 5 * 2 ^ 39) :
    v0 * v0 * d40 < 2 ^ 62 ∧ v0 * v0 * d40 / 2 ^ 40 + 1 ≤ 2 ^ 11 * v0 ∧
      (2 ^ 11 * v0 - v0 * v0 * d40 / 2 ^ 40 - 1) * d40 + 1 ≤ 2 ^ 60 ∧
      2 ^ 60 - (2 ^ 11 * v0 - v0 * v0 * d40 / 2 ^ 40 - 1) * d40 ≤ 29 * 2 ^ 38 := by
  have assoc : v0 * v0 * d40 = v0 * (v0 * d40) := Nat.mul_assoc _ _ _
  have upper : v0 * (v0 * d40) ≤ v0 * (2 ^ 50 + 5 * 2 ^ 39) := Nat.mul_le_mul_left _ above
  have lower : v0 * (2 ^ 50 - 5 * 2 ^ 39) ≤ v0 * (v0 * d40) := Nat.mul_le_mul_left _ below
  have X_lt : v0 * v0 * d40 < 2 ^ 62 := by omega
  have q_le : v0 * v0 * d40 / 2 ^ 40 + 1 ≤ 2 ^ 11 * v0 := by omega
  refine ⟨X_lt, q_le, ?_⟩
  -- 2^40·e1 = ρ² + d40·(2^40 - X mod 2^40), over the integers.
  generalize hX : v0 * v0 * d40 = X at X_lt q_le assoc ⊢
  generalize ha : v0 * d40 = a at assoc upper lower below above
  have split := Nat.div_add_mod X (2 ^ 40)
  have rest := Nat.mod_lt X (show 0 < 2 ^ 40 by decide)
  generalize hq : X / 2 ^ 40 = q at q_le split ⊢
  generalize hm : X % 2 ^ 40 = m at split rest
  have identity : (2 ^ 40 : Int) * (2 ^ 60 - (2 ^ 11 * v0 - q - 1) * d40) =
      (2 ^ 50 - a) * (2 ^ 50 - a) + d40 * (2 ^ 40 - m) := by
    have hX' : (X : Int) = (v0 : Int) * v0 * d40 := by rw [← hX]; simp
    have ha' : (a : Int) = (v0 : Int) * d40 := by rw [← ha]; simp
    have split' : (X : Int) = 2 ^ 40 * q + m := by omega
    grind
  have rho : ((2 ^ 50 : Int) - a) * (2 ^ 50 - a) ≤ (5 * 2 ^ 39) * (5 * 2 ^ 39) := by
    rcases Int.le_total (a : Int) (2 ^ 50) with h | h
    · exact Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    · have : ((2 ^ 50 : Int) - a) * (2 ^ 50 - a) = (a - 2 ^ 50) * (a - 2 ^ 50) := by grind
      rw [this]
      exact Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have slackLo : (0 : Int) ≤ (2 ^ 50 - a) * (2 ^ 50 - a) := square_nonneg _
  have slack : (d40 : Int) * (2 ^ 40 - m) ≤ 2 ^ 40 * 2 ^ 40 :=
    Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have slack' : (d40 : Int) * 1 ≤ d40 * (2 ^ 40 - m) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have product : (((2 ^ 11 * v0 - q - 1) * d40 : Nat) : Int) = ((2 ^ 11 * v0 - q - 1 : Nat) : Int) * d40 := by simp
  generalize hp : (2 ^ 11 * v0 - q - 1) * d40 = p at product ⊢
  have cast : ((2 ^ 11 * v0 - q - 1 : Nat) : Int) = 2 ^ 11 * v0 - q - 1 := by omega
  rw [cast] at product
  rw [← product] at identity
  constructor <;> omega

/-- The second Newton step: `e2 = 2^97 - v2·d` lies in `[1, d + 2^63)`, with no word overflow on the way. -/
theorem step2 (v1 e1 D : Nat) (lo : topBit ≤ D) (hi : D < 2 ^ 64)
    (error : v1 * (D / 2 ^ 24 + 1) + e1 = 2 ^ 60) (e1lo : 1 ≤ e1) (e1hi : e1 ≤ 29 * 2 ^ 38) :
    v1 < 2 ^ 21 ∧ v1 * e1 < 2 ^ 64 ∧ (2 ^ 13 * v1 + v1 * e1 / 2 ^ 47) * D + 1 ≤ 2 ^ 97 ∧
      2 ^ 97 < (2 ^ 13 * v1 + v1 * e1 / 2 ^ 47) * D + D + 2 ^ 63 := by
  rw [topBit_eq] at lo
  generalize hd : D / 2 ^ 24 + 1 = d40 at error
  have dlo : 2 ^ 39 < d40 := by omega
  have dhi : d40 ≤ 2 ^ 40 := by omega
  have v1lt : v1 < 2 ^ 21 := by
    apply Nat.lt_of_not_le
    intro h
    have := Nat.mul_le_mul_right d40 h
    omega
  have v1pos : 1 ≤ v1 := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, Nat.zero_mul] at error
    omega
  have Plt : v1 * e1 ≤ 2097151 * (29 * 2 ^ 38) := Nat.mul_le_mul (by omega) e1hi
  refine ⟨v1lt, by omega, ?_⟩
  have split := Nat.div_add_mod (v1 * e1) (2 ^ 47)
  have rest := Nat.mod_lt (v1 * e1) (show 0 < 2 ^ 47 by decide)
  generalize hq : v1 * e1 / 2 ^ 47 = q at split ⊢
  generalize hm : v1 * e1 % 2 ^ 47 = m at split rest
  -- δ = 2^24·d40 - d, so that d = 2^24·d40 - δ.
  have δlo : D + 1 ≤ 2 ^ 24 * d40 := by omega
  have δhi : 2 ^ 24 * d40 ≤ D + 2 ^ 24 := by omega
  generalize hδ : 2 ^ 24 * d40 - D = δ
  have identity : (2 ^ 47 : Int) * (2 ^ 97 - (2 ^ 13 * v1 + q) * D) =
      2 ^ 24 * (e1 * e1) + v1 * e1 * δ + 2 ^ 60 * (v1 * δ) + m * D := by
    have hD : (D : Int) = 2 ^ 24 * d40 - δ := by omega
    have herr : (v1 : Int) * d40 + e1 = 2 ^ 60 := by rw [← Int.natCast_mul]; omega
    have hP : (2 ^ 47 : Int) * q + m = v1 * e1 := by rw [← Int.natCast_mul]; omega
    rw [hD]
    grind
  have a1 : (e1 : Int) * e1 ≤ (29 * 2 ^ 38) * (29 * 2 ^ 38) := by
    have := Nat.mul_le_mul e1hi e1hi
    rw [← Int.natCast_mul]; omega
  have a2 : (v1 : Int) * e1 * δ ≤ (2097151 * (29 * 2 ^ 38)) * 2 ^ 24 := by
    have := Nat.mul_le_mul Plt (show δ ≤ 2 ^ 24 by omega)
    rw [← Int.natCast_mul, ← Int.natCast_mul]; omega
  have a3 : (v1 : Int) * δ ≤ 2 ^ 21 * 2 ^ 24 := by
    have := Nat.mul_le_mul (Nat.le_of_lt v1lt) (show δ ≤ 2 ^ 24 by omega)
    rw [← Int.natCast_mul]; omega
  have a4 : (1 : Int) ≤ v1 * δ := by
    have := Nat.mul_le_mul v1pos (show 1 ≤ δ by omega)
    rw [← Int.natCast_mul]; omega
  have a5 : (m : Int) * D ≤ 140737488355327 * D := by
    have := Nat.mul_le_mul_right D (show m ≤ 140737488355327 by omega)
    rw [← Int.natCast_mul]; omega
  have a6 : (0 : Int) ≤ v1 * e1 * δ := by
    have := Nat.zero_le (v1 * e1 * δ)
    rw [← Int.natCast_mul, ← Int.natCast_mul]; omega
  have a7 : (0 : Int) ≤ e1 * e1 := square_nonneg _
  have a8 : (0 : Int) ≤ m * D := by
    have := Nat.zero_le (m * D)
    rw [← Int.natCast_mul]; omega
  generalize hV : (2 ^ 13 * v1 + q) * D = V
  have product : (V : Int) = (2 ^ 13 * (v1 : Int) + q) * D := by rw [← hV]; simp
  rw [← product] at identity
  constructor <;> omega

/-- The third Newton step: `u = 2^31·v2 + ⌊v2·e / 2^65⌋` has `ε3 = 2^128 - u·d` in `[1, 2d)`, where
    `2e + s = e2` for `s ≤ 1`. -/
theorem step3 (v2 e e2 s D : Nat) (lo : topBit ≤ D) (hi : D < 2 ^ 64) (h97 : v2 * D + e2 = 2 ^ 97)
    (e2lo : 1 ≤ e2) (e2hi : e2 < D + 2 ^ 63) (he : 2 * e + s = e2) (hs : s ≤ 1) :
    (2 ^ 31 * v2 + v2 * e / 2 ^ 65) * D + 1 ≤ 2 ^ 128 ∧
      2 ^ 128 < (2 ^ 31 * v2 + v2 * e / 2 ^ 65) * D + 2 * D := by
  rw [topBit_eq] at lo
  have split := Nat.div_add_mod (v2 * e) (2 ^ 65)
  have rest := Nat.mod_lt (v2 * e) (show 0 < 2 ^ 65 by decide)
  generalize v2 * e / 2 ^ 65 = q at split ⊢
  generalize hm : v2 * e % 2 ^ 65 = m at split rest
  have identity : (2 ^ 66 : Int) * (2 ^ 128 - (2 ^ 31 * v2 + q) * D) =
      e2 * e2 + s * (2 ^ 97 - e2) + 2 * (m * D) := by
    have h97' : (v2 : Int) * D + e2 = 2 ^ 97 := by rw [← Int.natCast_mul]; omega
    have he' : 2 * (e : Int) + s = e2 := by omega
    have split' : (2 ^ 65 : Int) * q + m = v2 * e := by rw [← Int.natCast_mul]; omega
    grind
  have b1 : (1 : Int) ≤ e2 * e2 := by
    have := Nat.mul_le_mul e2lo e2lo
    rw [← Int.natCast_mul]; omega
  have b2 : (e2 : Int) * e2 ≤ D * D + 2 ^ 64 * D + 2 ^ 126 := by
    have := Nat.mul_le_mul (Nat.le_of_lt e2hi) (Nat.le_of_lt e2hi)
    have square : (D + 2 ^ 63) * (D + 2 ^ 63) = D * D + 2 ^ 64 * D + 2 ^ 126 := by grind
    rw [← Int.natCast_mul, ← Int.natCast_mul]; omega
  have b4 : (D : Int) * D ≤ 2 ^ 64 * D := by
    have := Nat.mul_le_mul_right D (Nat.le_of_lt hi)
    rw [← Int.natCast_mul]; omega
  have b5 : (0 : Int) ≤ s * (2 ^ 97 - e2) := Int.mul_nonneg (by omega) (by omega)
  have b6 : (s : Int) * (2 ^ 97 - e2) ≤ 2 ^ 97 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hs with h | h <;> subst h <;> simp <;> omega
  have b7 : (m : Int) * D ≤ 36893488147419103231 * D := by
    have := Nat.mul_le_mul_right D (show m ≤ 36893488147419103231 by omega)
    rw [← Int.natCast_mul]; omega
  have b8 : (0 : Int) ≤ m * D := by
    have := Nat.zero_le (m * D)
    rw [← Int.natCast_mul]; omega
  generalize hU : (2 ^ 31 * v2 + q) * D = U
  have product : (U : Int) = (2 ^ 31 * (v2 : Int) + q) * D := by rw [← hU]; simp
  rw [← product] at identity
  constructor <;> omega

/-- The final correction: from an estimate `u` with `2^128 - u·d ∈ [1, 2d)`, `w = u - 2^64` and the
    carry-corrected high word of `(w + 1)·d` give `⌊(2^128 - 1) / d⌋ - 2^64`. -/
theorem step4 (u D : Nat) (lo : topBit ≤ D) (hi : D < 2 ^ 64) (below : u * D + 1 ≤ 2 ^ 128)
    (above : 2 ^ 128 < u * D + 2 * D) :
    2 ^ 64 ≤ u ∧ u < 2 ^ 65 ∧
      (u - 2 ^ 64 + 2 ^ 64 * 2 ^ 64 - ((u - 2 ^ 64) * D + D) / 2 ^ 64 - D) % 2 ^ 64 =
        (2 ^ 128 - 1) / D - 2 ^ 64 := by
  rw [topBit_eq] at lo
  have ulo : 2 ^ 64 ≤ u := by
    apply Nat.le_of_not_lt
    intro h
    have := Nat.mul_le_mul_right D (show u ≤ 2 ^ 64 - 1 by omega)
    omega
  have uhi : u < 2 ^ 65 := by
    apply Nat.lt_of_not_le
    intro h
    have := Nat.mul_le_mul_right D h
    omega
  refine ⟨ulo, uhi, ?_⟩
  have wD : (u - 2 ^ 64) * D = u * D - 2 ^ 64 * D := Nat.sub_mul _ _ _
  have big : 2 ^ 64 * D ≤ u * D := Nat.mul_le_mul_right D ulo
  rw [wD]
  have pos : 0 < D := by omega
  have div (k : Nat) (h1 : k * D ≤ 2 ^ 128 - 1) (h2 : 2 ^ 128 - 1 < (k + 1) * D) : (2 ^ 128 - 1) / D = k :=
    Nat.le_antisymm (Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul pos).2 h2)) ((Nat.le_div_iff_mul_le pos).2 h1)
  have next : (u + 1) * D = u * D + D := by rw [Nat.add_mul, Nat.one_mul]
  have after : (u + 1 + 1) * D = u * D + D + D := by rw [Nat.add_mul, Nat.one_mul, next]
  by_cases near : 2 ^ 128 - u * D ≤ D
  · rw [div u (by omega) (by rw [next]; omega)]
    omega
  · have top : u + 1 < 2 ^ 65 := by
      apply Nat.lt_of_not_le
      intro h
      have := Nat.mul_le_mul_right D (show 2 ^ 65 - 1 ≤ u by omega)
      omega
    rw [div (u + 1) (by rw [next]; omega) (by rw [after]; omega)]
    omega

theorem mul_halves (a D : Nat) : a * D = 2 * (a * (D / 2)) + a * (D % 2) := by
  conv => lhs; rw [← Nat.div_add_mod D 2]
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc]

end Nethermind.Int256.Division

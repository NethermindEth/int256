import Nethermind.Int256.DivRem2By1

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

/-- The seed table entry for `d9 = ⌊d / 2^55⌋`, `⌊(2^19 - 3·2^8) / d9⌋`. -/
def seed (d9 : Nat) : Nat := 523520 / d9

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

/-- Every table entry's error against the `d40` range its index covers. -/
theorem seed_bounds : ∀ i, i < 256 →
    2 ^ 50 - 5 * 2 ^ 39 ≤ seed (256 + i) * ((256 + i) * 2 ^ 31 + 1) ∧
      seed (256 + i) * ((257 + i) * 2 ^ 31) ≤ 2 ^ 50 + 5 * 2 ^ 39 := by
  decide +kernel

theorem seed_range : ∀ i, i < 256 → 1024 ≤ seed (256 + i) ∧ seed (256 + i) ≤ 2045 := by
  decide +kernel

/-- The seed's error `ρ = 2^50 - v0·d40` is at most `5·2^39`. -/
theorem rho_bounds (D : Nat) (lo : 2 ^ 63 ≤ D) (hi : D < 2 ^ 64) :
    2 ^ 50 - 5 * 2 ^ 39 ≤ seed (D / 2 ^ 55) * (D / 2 ^ 24 + 1) ∧
      seed (D / 2 ^ 55) * (D / 2 ^ 24 + 1) ≤ 2 ^ 50 + 5 * 2 ^ 39 ∧
      1024 ≤ seed (D / 2 ^ 55) ∧ seed (D / 2 ^ 55) ≤ 2045 := by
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
  have slackLo : (0 : Int) ≤ (2 ^ 50 - a) * (2 ^ 50 - a) := Int.mul_self_nonneg _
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
theorem step2 (v1 e1 D : Nat) (lo : 2 ^ 63 ≤ D) (hi : D < 2 ^ 64)
    (error : v1 * (D / 2 ^ 24 + 1) + e1 = 2 ^ 60) (e1lo : 1 ≤ e1) (e1hi : e1 ≤ 29 * 2 ^ 38) :
    v1 < 2 ^ 21 ∧ v1 * e1 < 2 ^ 64 ∧ (2 ^ 13 * v1 + v1 * e1 / 2 ^ 47) * D + 1 ≤ 2 ^ 97 ∧
      2 ^ 97 < (2 ^ 13 * v1 + v1 * e1 / 2 ^ 47) * D + D + 2 ^ 63 := by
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
    have herr := congrArg (fun n : Nat => (n : Int)) error
    have hP := congrArg (fun n : Nat => (n : Int)) split
    push_cast at herr hP
    rw [hD]
    grind
  have a1 : (e1 : Int) * e1 ≤ (29 * 2 ^ 38) * (29 * 2 ^ 38) := by
    have := Nat.mul_le_mul e1hi e1hi
    exact_mod_cast this
  have a2 : (v1 : Int) * e1 * δ ≤ (2097151 * (29 * 2 ^ 38)) * 2 ^ 24 := by
    have := Nat.mul_le_mul Plt (show δ ≤ 2 ^ 24 by omega)
    exact_mod_cast this
  have a3 : (v1 : Int) * δ ≤ 2 ^ 21 * 2 ^ 24 := by
    have := Nat.mul_le_mul (Nat.le_of_lt v1lt) (show δ ≤ 2 ^ 24 by omega)
    exact_mod_cast this
  have a4 : (1 : Int) ≤ v1 * δ := by
    have := Nat.mul_le_mul v1pos (show 1 ≤ δ by omega)
    exact_mod_cast this
  have a5 : (m : Int) * D ≤ 140737488355327 * D := by
    have := Nat.mul_le_mul_right D (show m ≤ 140737488355327 by omega)
    exact_mod_cast this
  have a6 : (0 : Int) ≤ v1 * e1 * δ := by
    have := Nat.zero_le (v1 * e1 * δ)
    exact_mod_cast this
  have a7 : (0 : Int) ≤ e1 * e1 := Int.mul_self_nonneg _
  have a8 : (0 : Int) ≤ m * D := by
    have := Nat.zero_le (m * D)
    exact_mod_cast this
  generalize hV : (2 ^ 13 * v1 + q) * D = V
  have product : (V : Int) = (2 ^ 13 * (v1 : Int) + q) * D := by rw [← hV]; simp
  rw [← product] at identity
  constructor <;> omega

/-- The third Newton step: `u = 2^31·v2 + ⌊v2·e / 2^65⌋` has `ε3 = 2^128 - u·d` in `[1, 2d)`, where
    `2e + s = e2` for `s ≤ 1`. -/
theorem step3 (v2 e e2 s D : Nat) (lo : 2 ^ 63 ≤ D) (hi : D < 2 ^ 64) (h97 : v2 * D + e2 = 2 ^ 97)
    (e2lo : 1 ≤ e2) (e2hi : e2 < D + 2 ^ 63) (he : 2 * e + s = e2) (hs : s ≤ 1) :
    (2 ^ 31 * v2 + v2 * e / 2 ^ 65) * D + 1 ≤ 2 ^ 128 ∧
      2 ^ 128 < (2 ^ 31 * v2 + v2 * e / 2 ^ 65) * D + 2 * D := by
  have split := Nat.div_add_mod (v2 * e) (2 ^ 65)
  have rest := Nat.mod_lt (v2 * e) (show 0 < 2 ^ 65 by decide)
  generalize v2 * e / 2 ^ 65 = q at split ⊢
  generalize hm : v2 * e % 2 ^ 65 = m at split rest
  have identity : (2 ^ 66 : Int) * (2 ^ 128 - (2 ^ 31 * v2 + q) * D) =
      e2 * e2 + s * (2 ^ 97 - e2) + 2 * (m * D) := by
    have h97' := congrArg (fun n : Nat => (n : Int)) h97
    have he' := congrArg (fun n : Nat => (n : Int)) he
    have split' := congrArg (fun n : Nat => (n : Int)) split
    push_cast at h97' he' split'
    grind
  have b1 : (1 : Int) ≤ e2 * e2 := by
    have := Nat.mul_le_mul e2lo e2lo
    exact_mod_cast this
  have b2 : (e2 : Int) * e2 ≤ (D + 2 ^ 63) * (D + 2 ^ 63) := by
    have := Nat.mul_le_mul (Nat.le_of_lt e2hi) (Nat.le_of_lt e2hi)
    exact_mod_cast this
  have b3 : ((D : Int) + 2 ^ 63) * (D + 2 ^ 63) = D * D + 2 ^ 64 * D + 2 ^ 126 := by grind
  have b4 : (D : Int) * D ≤ 2 ^ 64 * D := by
    have := Nat.mul_le_mul_right D (Nat.le_of_lt hi)
    exact_mod_cast this
  have b5 : (0 : Int) ≤ s * (2 ^ 97 - e2) := Int.mul_nonneg (by omega) (by omega)
  have b6 : (s : Int) * (2 ^ 97 - e2) ≤ 2 ^ 97 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hs with h | h <;> subst h <;> simp <;> omega
  have b7 : (m : Int) * D ≤ 36893488147419103231 * D := by
    have := Nat.mul_le_mul_right D (show m ≤ 36893488147419103231 by omega)
    exact_mod_cast this
  have b8 : (0 : Int) ≤ m * D := by
    have := Nat.zero_le (m * D)
    exact_mod_cast this
  generalize hU : (2 ^ 31 * v2 + q) * D = U
  have product : (U : Int) = (2 ^ 31 * (v2 : Int) + q) * D := by rw [← hU]; simp
  rw [← product] at identity
  constructor <;> omega

/-- The final correction: from an estimate `u` with `2^128 - u·d ∈ [1, 2d)`, `w = u - 2^64` and the
    carry-corrected high word of `(w + 1)·d` give `⌊(2^128 - 1) / d⌋ - 2^64`. -/
theorem step4 (u D : Nat) (lo : 2 ^ 63 ≤ D) (hi : D < 2 ^ 64) (below : u * D + 1 ≤ 2 ^ 128)
    (above : 2 ^ 128 < u * D + 2 * D) :
    2 ^ 64 ≤ u ∧ u < 2 ^ 65 ∧
      (u - 2 ^ 64 + 2 ^ 64 * 2 ^ 64 - ((u - 2 ^ 64) * D + D) / 2 ^ 64 - D) % 2 ^ 64 =
        (2 ^ 128 - 1) / D - 2 ^ 64 := by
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

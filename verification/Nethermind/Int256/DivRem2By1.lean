import CIL.WideMultiply

/-!
# Two-word by one-word division with a reciprocal

`UInt256.UDivRem2By1` divides `uh·2^64 + ul` by a normalised `d` (top bit set, `uh < d`) using the
precomputed reciprocal `⌊(2^128 - 1) / d⌋ - 2^64`: Möller and Granlund, "Improved division by
invariant integers", IEEE Trans. Computers 60(2), 2011, Algorithm 4. `divRem2By1_spec` shows it
returns the exact quotient and remainder.

The proof follows the paper's Theorem 2. With `q̃` the first quotient estimate and `r̃ = U - q̃·d`,
`2^64·r̃ = uh·k + ul·(2^64 - d) + (q₀ - 2^64)·d` where `k = 2^128 - (2^64 + v)·d ∈ [1, d]`; that bounds
`r̃` tightly enough for the two corrections to land on the exact quotient.
-/

namespace Nethermind.Int256.Division

/-- A word divisor is normalised when it is at least its top bit, `2^63`. -/
abbrev topBit : Nat := 2 ^ 63

theorem topBit_eq : topBit = 2 ^ 63 := rfl

/-- The index of the seed table entry for `D`: its top nine bits, `⌊D / 2^55⌋`. -/
abbrev seedIndex (D : Nat) : Nat := D / 2 ^ 55

theorem seedIndex_eq (D : Nat) : seedIndex D = D / 2 ^ 55 := rfl

/-- The Möller–Granlund reciprocal of a normalised divisor, `⌊(2^128 - 1) / d⌋ - 2^64`. -/
def reciprocal (d : BitVec 64) : BitVec 64 := BitVec.ofNat 64 ((2 ^ 128 - 1) / d.toNat - 2 ^ 64)

/-- The two corrections after the estimate `q`: its remainder `ul - q·d` is compared with the low
    word `low` of the estimate's product, then with `d`. -/
def correct (low q d ul : BitVec 64) : BitVec 64 × BitVec 64 :=
  let r₂ := ul - q * d
  let q₃ := if low < r₂ then q - 1 else q
  let r₃ := if low < r₂ then r₂ + d else r₂
  if d ≤ r₃ then (q₃ + 1, r₃ - d) else (q₃, r₃)

/-- `UDivRem2By1(uh, v, d, ul, out rem)`: the quotient and the remainder it stores. -/
def divRem2By1 (uh v d ul : BitVec 64) : BitVec 64 × BitVec 64 :=
  let low := v * uh + ul
  let q₁ := CIL.WideMultiply.high64 v uh + uh + 1
  correct low (if low < ul then q₁ + 1 else q₁) d ul

/-- The scaled reciprocal `W = ⌊(2^128 - 1) / D⌋` lies in `[2^64, 2^65)` and brackets `2^128` by `D`. -/
theorem scaled_bounds (D : Nat) (lo : topBit ≤ D) (hi : D < 2 ^ 64) :
    2 ^ 64 ≤ (2 ^ 128 - 1) / D ∧ (2 ^ 128 - 1) / D < 2 ^ 65 ∧
      (2 ^ 128 - 1) / D * D ≤ 2 ^ 128 - 1 ∧ 2 ^ 128 - 1 < (2 ^ 128 - 1) / D * D + D := by
  rw [topBit_eq] at lo
  have pos : 0 < D := by omega
  have split := Nat.div_add_mod (2 ^ 128 - 1) D
  have rest := Nat.mod_lt (2 ^ 128 - 1) pos
  refine ⟨(Nat.le_div_iff_mul_le pos).2 (by omega), (Nat.div_lt_iff_lt_mul pos).2 (by omega),
    Nat.div_mul_le_self _ _, ?_⟩
  rw [Nat.mul_comm]
  omega

theorem reciprocal_toNat (d : BitVec 64) (lo : topBit ≤ d.toNat) :
    (reciprocal d).toNat = (2 ^ 128 - 1) / d.toNat - 2 ^ 64 := by
  rw [topBit_eq] at lo
  obtain ⟨_, below, _, _⟩ := scaled_bounds d.toNat lo d.isLt
  simp only [reciprocal, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem high64_toNat (a b : BitVec 64) : (CIL.WideMultiply.high64 a b).toNat = a.toNat * b.toNat / 2 ^ 64 := by
  have bound := Nat.mul_lt_mul'' a.isLt b.isLt
  simp only [CIL.WideMultiply.high64, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul bound)

/-- The quotient and remainder of `k·D + r` for `r < D`. -/
theorem div_mod_of (U D k r : Nat) (h : U = k * D + r) (lt : r < D) : U / D = k ∧ U % D = r := by
  subst h
  rw [Nat.mul_comm k D]
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt lt, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt lt]

/-- `2^64·r̃` in terms of the reciprocal's slack, for the estimate `q̃` with `2^64·q̃ = W·H + L + 2^64 - q₀`. -/
theorem scaled_remainder (B W D H L q0 qe : Int) (estimate : B * qe = W * H + L + B - q0) :
    B * (H * B + L - qe * D) = H * (B * B - W * D) + L * (B - D) + (q0 - B) * D := by
  have expand : B * (qe * D) = (W * H + L + B - q0) * D := by rw [← Int.mul_assoc, estimate]
  have target : B * (H * B + L - qe * D) = B * (H * B) + B * L - B * (qe * D) := by grind
  rw [target, expand]
  grind

/-- The estimate's remainder `R = U - q̃·D` satisfies Möller–Granlund's Theorem 2 bounds. -/
theorem remainder_bounds (B W D H L q0 R : Int) (base : B = 2 ^ 64) (lo : 2 ^ 63 ≤ D) (hi : D < B)
    (hH : 0 ≤ H) (below : H < D) (hL : 0 ≤ L) (hL' : L < B) (h0 : 0 ≤ q0) (h0' : q0 < B)
    (slack : 1 ≤ B * B - W * D) (slack' : B * B - W * D ≤ D)
    (scaled : B * R = H * (B * B - W * D) + L * (B - D) + (q0 - B) * D) :
    q0 - B < R ∧ -D ≤ R ∧ (B - D ≤ q0 → R < q0) ∧ (q0 < B - D → R < B - D) := by
  generalize hk : B * B - W * D = k at slack slack' scaled
  have hHk : 0 ≤ H * k := Int.mul_nonneg hH (by omega)
  have hHk' : H * k ≤ (D - 1) * D := Int.mul_le_mul (by omega) slack' (by omega) (by omega)
  have hLD : 0 ≤ L * (B - D) := Int.mul_nonneg hL (by omega)
  have hLD' : L * (B - D) ≤ (B - 1) * (B - D) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have gap : 0 < (B - q0) * (B - D) := Int.mul_pos (by omega) (by omega)
  have h0D : 0 ≤ q0 * D := Int.mul_nonneg h0 (by omega)
  have e1 : (q0 - B) * D = q0 * D - B * D := by grind
  have e2 : (B - q0) * (B - D) = B * B - B * D - B * q0 + q0 * D := by grind
  have e3 : (D - 1) * D = D * D - D := by grind
  have e4 : (B - 1) * (B - D) = B * B - B * D - B + D := by grind
  have hD : 0 < D := by omega
  have sq (high : B - D ≤ q0) : (B - D) * (B - D) ≤ q0 * (B - D) := Int.mul_le_mul_of_nonneg_right high (by omega)
  have lowD (low : q0 < B - D) : q0 * D < (B - D) * D := Int.mul_lt_mul_of_pos_right low hD
  have e5 : (B - D) * (B - D) = B * B - 2 * (B * D) + D * D := by grind
  have e6 : q0 * (B - D) = B * q0 - q0 * D := by grind
  have e7 : (B - D) * D = B * D - D * D := by grind
  subst base
  refine ⟨by omega, by omega, fun high => ?_, fun low => ?_⟩
  · have := sq high
    omega
  · have := lowD low
    omega

/-- The corrections land on the exact quotient and remainder of `U` when the estimate `qe` has a
    remainder `R` within Theorem 2's bounds. -/
theorem correct_spec (low q d ul : BitVec 64) (U qe : Nat) (R : Int)
    (norm : topBit ≤ d.toNat) (hU : U % 2 ^ 64 = ul.toNat) (hUD : U < d.toNat * 2 ^ 64)
    (hq : q.toNat = qe % 2 ^ 64) (hqe : 1 ≤ qe) (hqe' : qe ≤ 2 ^ 64)
    (hR : R = (U : Int) - ((qe * d.toNat : Nat) : Int))
    (b1 : (low.toNat : Int) - 2 ^ 64 < R) (b2 : -(d.toNat : Int) ≤ R)
    (b3 : 2 ^ 64 - (d.toNat : Int) ≤ low.toNat → R < low.toNat)
    (b4 : (low.toNat : Int) < 2 ^ 64 - d.toNat → R < 2 ^ 64 - d.toNat) :
    (correct low q d ul).1.toNat = U / d.toNat ∧ (correct low q d ul).2.toNat = U % d.toNat := by
  rw [topBit_eq] at norm
  have hD := d.isLt
  have hL := ul.isLt
  have h0 := low.isLt
  have hT : (q * d).toNat = qe * d.toNat % 2 ^ 64 := by
    rw [BitVec.toNat_mul, hq]
    rcases Nat.lt_or_ge qe (2 ^ 64) with lt | ge
    · rw [Nat.mod_eq_of_lt lt]
    · have top : qe = 2 ^ 64 := by omega
      subst top
      simp
  have TD : d.toNat ≤ qe * d.toNat := Nat.le_mul_of_pos_left _ hqe
  generalize hTd : qe * d.toNat = T at hT hR TD
  have hUsplit := Nat.div_add_mod U (2 ^ 64)
  have hr2 : (ul - q * d).toNat = (2 ^ 64 - T % 2 ^ 64 + ul.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_sub, hT]
  simp only [correct]
  generalize ul - q * d = r at hr2 ⊢
  have one : (1 : BitVec 64).toNat = 1 := rfl
  by_cases neg : R < 0
  · have rv : (r.toNat : Int) = R + 2 ^ 64 := by omega
    have c1 : low < r := by rw [BitVec.lt_def]; omega
    have rd : (r + d).toNat = (r.toNat + d.toNat) % 2 ^ 64 := BitVec.toNat_add _ _
    have c2 : ¬ d ≤ r + d := by rw [BitVec.le_def, rd]; omega
    simp only [c1, c2, ↓reduceIte]
    obtain ⟨hdiv, hmod⟩ := div_mod_of U d.toNat (qe - 1) (r + d).toNat
      (by rw [Nat.sub_mul, Nat.one_mul, hTd, rd]; omega) (by rw [rd]; omega)
    refine ⟨?_, hmod.symm⟩
    rw [hdiv, BitVec.toNat_sub, hq, one]
    omega
  · have rv : (r.toNat : Int) = R := by omega
    have below : qe < 2 ^ 64 := by
      rcases Nat.lt_or_ge qe (2 ^ 64) with lt | ge
      · exact lt
      · have top : qe = 2 ^ 64 := by omega
        subst top
        omega
    have qv : q.toNat = qe := by rw [hq, Nat.mod_eq_of_lt below]
    by_cases c1 : low < r
    · have lt := (BitVec.lt_def).1 c1
      have small : R < 2 ^ 64 - d.toNat := by
        by_cases high : 2 ^ 64 - (d.toNat : Int) ≤ low.toNat
        · have := b3 high
          omega
        · exact b4 (by omega)
      have rd : (r + d).toNat = r.toNat + d.toNat := by rw [BitVec.toNat_add]; omega
      have c2 : d ≤ r + d := by rw [BitVec.le_def, rd]; omega
      simp only [c1, c2, ↓reduceIte]
      obtain ⟨hdiv, hmod⟩ := div_mod_of U d.toNat qe r.toNat (by rw [hTd]; omega) (by omega)
      refine ⟨?_, ?_⟩
      · rw [hdiv, BitVec.toNat_add, BitVec.toNat_sub, qv, one]
        omega
      · rw [hmod, BitVec.toNat_sub, rd]
        omega
    · have ge := Nat.le_of_not_lt (fun h => c1 ((BitVec.lt_def).2 h))
      have small : R < 2 * d.toNat := by
        by_cases high : 2 ^ 64 - (d.toNat : Int) ≤ low.toNat
        · have := b3 high
          omega
        · have := b4 (by omega)
          omega
      simp only [c1, ↓reduceIte]
      by_cases c2 : d ≤ r
      · have le := (BitVec.le_def).1 c2
        simp only [c2, ↓reduceIte]
        obtain ⟨hdiv, hmod⟩ := div_mod_of U d.toNat (qe + 1) (r.toNat - d.toNat)
          (by rw [Nat.add_mul, Nat.one_mul, hTd]; omega) (by omega)
        have bound : qe + 1 < 2 ^ 64 := by
          rw [← hdiv]
          exact Nat.div_lt_of_lt_mul hUD
        refine ⟨?_, ?_⟩
        · rw [hdiv, BitVec.toNat_add, qv, one]
          omega
        · rw [hmod, BitVec.toNat_sub]
          omega
      · have lt := Nat.lt_of_not_le (fun h => c2 ((BitVec.le_def).2 h))
        simp only [c2, ↓reduceIte]
        obtain ⟨hdiv, hmod⟩ := div_mod_of U d.toNat qe r.toNat (by rw [hTd]; omega) lt
        exact ⟨by rw [qv, hdiv], hmod.symm⟩

/-- `UDivRem2By1` with the reciprocal of a normalised divisor returns the exact quotient and
    remainder of `uh·2^64 + ul`, for `uh < d`. -/
theorem divRem2By1_spec (uh d ul : BitVec 64) (norm : topBit ≤ d.toNat) (below : uh.toNat < d.toNat) :
    (divRem2By1 uh (reciprocal d) d ul).1.toNat = (uh.toNat * 2 ^ 64 + ul.toNat) / d.toNat ∧
      (divRem2By1 uh (reciprocal d) d ul).2.toNat = (uh.toNat * 2 ^ 64 + ul.toNat) % d.toNat := by
  rw [topBit_eq] at norm
  obtain ⟨W1, W2, W3, W4⟩ := scaled_bounds d.toNat norm d.isLt
  have hv := reciprocal_toNat d norm
  generalize (2 ^ 128 - 1) / d.toNat = W at W1 W2 W3 W4 hv
  have hD := d.isLt
  have hL := ul.isLt
  have p_lt : (reciprocal d).toNat * uh.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' (BitVec.isLt _) uh.isLt
  have hlow : (reciprocal d * uh + ul).toNat = ((reciprocal d).toNat * uh.toNat % 2 ^ 64 + ul.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_mul]
  have hhigh := high64_toNat (reciprocal d) uh
  have WH : W * uh.toNat = 2 ^ 64 * uh.toNat + (reciprocal d).toNat * uh.toNat := by
    have := Nat.mul_le_mul_right uh.toNat W1
    rw [hv, Nat.sub_mul]
    omega
  have WH' : W * uh.toNat ≤ W * d.toNat - W := by
    rw [← Nat.mul_sub_one]
    exact Nat.mul_le_mul_left W (by omega)
  generalize (reciprocal d).toNat * uh.toNat = p at p_lt hlow hhigh WH
  generalize hWH : W * uh.toNat = WHn at WH WH'
  generalize hWD : W * d.toNat = WD at W3 W4 WH'
  have psplit := Nat.div_add_mod p (2 ^ 64)
  simp only [divRem2By1]
  generalize hl : reciprocal d * uh + ul = low at hlow ⊢
  generalize hq₁ : CIL.WideMultiply.high64 (reciprocal d) uh + uh + 1 = q₁
  have q₁v : q₁.toNat = (p / 2 ^ 64 + uh.toNat + 1) % 2 ^ 64 := by
    rw [← hq₁, BitVec.toNat_add, BitVec.toNat_add, hhigh]
    have : (1 : BitVec 64).toNat = 1 := rfl
    rw [this]
    omega
  -- `low < ul` exactly when the low words carried.
  have carry : low < ul ↔ 2 ^ 64 ≤ p % 2 ^ 64 + ul.toNat := by
    rw [BitVec.lt_def, hlow]
    omega
  have cast (a b : Nat) : ((a * b : Nat) : Int) = (a : Int) * (b : Int) := by simp
  have slack : 1 ≤ (2 ^ 64 : Int) * 2 ^ 64 - (W : Int) * d.toNat := by
    rw [← cast W d.toNat, hWD]
    omega
  have slack' : (2 ^ 64 : Int) * 2 ^ 64 - (W : Int) * d.toNat ≤ d.toNat := by
    rw [← cast W d.toNat, hWD]
    omega
  have finish (qe : Nat) (q : BitVec 64) (hq : q.toNat = qe % 2 ^ 64) (hqe : 1 ≤ qe) (hqe' : qe ≤ 2 ^ 64)
      (estimate : 2 ^ 64 * qe + low.toNat = WHn + ul.toNat + 2 ^ 64) :
      (correct low q d ul).1.toNat = (uh.toNat * 2 ^ 64 + ul.toNat) / d.toNat ∧
        (correct low q d ul).2.toNat = (uh.toNat * 2 ^ 64 + ul.toNat) % d.toNat := by
    have scaled := scaled_remainder (2 ^ 64) W d.toNat uh.toNat ul.toNat low.toNat qe (by
      rw [← cast W uh.toNat, hWH]
      omega)
    have bounds := remainder_bounds (2 ^ 64) W d.toNat uh.toNat ul.toNat low.toNat
      ((uh.toNat * 2 ^ 64 + ul.toNat : Nat) - ((qe * d.toNat : Nat) : Int)) rfl (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by have := low.isLt; omega) slack slack'
      (by
        rw [show ((uh.toNat * 2 ^ 64 + ul.toNat : Nat) : Int) = (uh.toNat : Int) * 2 ^ 64 + ul.toNat by omega,
          cast qe d.toNat]
        exact scaled)
    obtain ⟨b1, b2, b3, b4⟩ := bounds
    exact correct_spec low q d ul _ qe _ norm (by omega) (by omega) hq hqe hqe' rfl b1 b2 b3 b4
  by_cases c : low < ul
  · simp only [c, ↓reduceIte]
    have ov := carry.1 c
    refine finish (p / 2 ^ 64 + uh.toNat + 2) (q₁ + 1) ?_ (by omega) ?_ (by rw [hlow]; omega)
    · rw [BitVec.toNat_add, q₁v]
      have : (1 : BitVec 64).toNat = 1 := rfl
      rw [this]
      omega
    · omega
  · simp only [c, ↓reduceIte]
    have ov : ¬ 2 ^ 64 ≤ p % 2 ^ 64 + ul.toNat := fun h => c (carry.2 h)
    refine finish (p / 2 ^ 64 + uh.toNat + 1) q₁ (by rw [q₁v]) (by omega) ?_ (by rw [hlow]; omega)
    omega

end Nethermind.Int256.Division

import Nethermind.Int256.DivRem2By1

/-! The seed table `Reciprocal2By1` starts from, checked entry by entry. -/

namespace Nethermind.Int256.Division

/-- The seed table entry for `d9 = ⌊d / 2^55⌋`, `⌊(2^19 - 3·2^8) / d9⌋`. -/
def seed (d9 : Nat) : Nat := 523520 / d9

/-- Every table entry's error against the `d40` range its index covers. -/
theorem seed_bounds : ∀ i, i < 256 →
    2 ^ 50 - 5 * 2 ^ 39 ≤ seed (256 + i) * ((256 + i) * 2 ^ 31 + 1) ∧
      seed (256 + i) * ((257 + i) * 2 ^ 31) ≤ 2 ^ 50 + 5 * 2 ^ 39 := by
  decide +kernel

theorem seed_range : ∀ i, i < 256 → 1024 ≤ seed (256 + i) ∧ seed (256 + i) ≤ 2045 := by
  decide +kernel

end Nethermind.Int256.Division

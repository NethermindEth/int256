import CIL
import CIL.SIMD.PackedLanes

/-! The AVX-512 compare's blended equal/order masks, read as one base-4 digit per 64-bit lane,
    order two 256-bit values by their most significant differing lane. -/

namespace UInt256Proof.Compare.NativeOrder
open CIL CIL.Vector

theorem moveMask_blend (e0 e1 e2 e3 c0 c1 c2 c3 : Bool) :
    moveMask32 (blend32 (pack256 (mask64 e0) (mask64 e1) (mask64 e2) (mask64 e3))
      (pack256 (mask64 c0) (mask64 c1) (mask64 c2) (mask64 c3)) 170#8) =
      BitVec.ofNat 32 (e0.toNat + 2 * c0.toNat + 4 * (e1.toNat + 2 * c1.toNat) +
        16 * (e2.toNat + 2 * c2.toNat) + 64 * (e3.toNat + 2 * c3.toNat)) := by
  cases e0 <;> cases e1 <;> cases e2 <;> cases e3 <;> cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> rfl

/-- Each lane pair is equal, below or above, and its flags say which. -/
theorem lane_cases (x y : W64) :
    ((x == y) = true ∧ x.ult y = false ∧ y.ult x = false ∧ x.toNat = y.toNat) ∨
    ((x == y) = false ∧ x.ult y = true ∧ y.ult x = false ∧ x.toNat < y.toNat) ∨
    ((x == y) = false ∧ x.ult y = false ∧ y.ult x = true ∧ y.toNat < x.toNat) := by
  rcases Nat.lt_trichotomy x.toNat y.toNat with h | h | h
  · exact Or.inr (Or.inl ⟨by simp [← BitVec.toNat_inj]; omega, by simp [BitVec.ult, h], by simp [BitVec.ult]; omega, h⟩)
  · exact Or.inl ⟨by simp [← BitVec.toNat_inj, h], by simp [BitVec.ult, h], by simp [BitVec.ult, h], h⟩
  · exact Or.inr (Or.inr ⟨by simp [← BitVec.toNat_inj]; omega, by simp [BitVec.ult]; omega, by simp [BitVec.ult, h], h⟩)

/-- Base-4 lane digits (equal 1, below 2, above 0) order the values by their top differing lane. -/
theorem digits_order (x0 x1 x2 x3 y0 y1 y2 y3 : W64) :
    let m := (x0 == y0).toNat + 2 * (x0.ult y0).toNat + 4 * ((x1 == y1).toNat + 2 * (x1.ult y1).toNat) +
      16 * ((x2 == y2).toNat + 2 * (x2.ult y2).toNat) + 64 * ((x3 == y3).toNat + 2 * (x3.ult y3).toNat)
    let X := x0.toNat + 2 ^ 64 * x1.toNat + 2 ^ 128 * x2.toNat + 2 ^ 192 * x3.toNat
    let Y := y0.toNat + 2 ^ 64 * y1.toNat + 2 ^ 128 * y2.toNat + 2 ^ 192 * y3.toNat
    m ≤ 170 ∧ (m < 85 ↔ Y < X) ∧ (m < 86 ↔ Y ≤ X) := by
  intro m X Y
  have := x0.isLt; have := x1.isLt; have := x2.isLt; have := x3.isLt
  have := y0.isLt; have := y1.isLt; have := y2.isLt; have := y3.isLt
  rcases lane_cases x0 y0 with ⟨e0, l0, -, c0⟩ | ⟨e0, l0, -, c0⟩ | ⟨e0, l0, -, c0⟩ <;>
  rcases lane_cases x1 y1 with ⟨e1, l1, -, c1⟩ | ⟨e1, l1, -, c1⟩ | ⟨e1, l1, -, c1⟩ <;>
  rcases lane_cases x2 y2 with ⟨e2, l2, -, c2⟩ | ⟨e2, l2, -, c2⟩ | ⟨e2, l2, -, c2⟩ <;>
  rcases lane_cases x3 y3 with ⟨e3, l3, -, c3⟩ | ⟨e3, l3, -, c3⟩ | ⟨e3, l3, -, c3⟩ <;>
  simp only [m, X, Y, e0, l0, e1, l1, e2, l2, e3, l3, Bool.toNat_true, Bool.toNat_false] <;> omega

theorem sub_negative (n bias : Nat) (bound : n ≤ 170) (small : bias ≤ 86) :
    (BitVec.ofNat 32 n - BitVec.ofNat 32 bias).toInt < 0 ↔ n < bias := by
  simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The compare's mask, biased by 85 or 86, is negative exactly when the second operand is below,
    or at most, the first. -/
theorem below (A B : V256) :
    let m := moveMask32 (blend32 (zip256 (fun x y => mask64 (x == y)) A B)
      (zip256 (fun x y => mask64 (x.ult y)) A B) 170#8)
    ((m - 85).toInt < 0 ↔ B.toNat < A.toNat) ∧ ((m - 86).toInt < 0 ↔ B.toNat ≤ A.toNat) := by
  intro m
  have hA := toNat_pack256 (lane64 A 0) (lane64 A 1) (lane64 A 2) (lane64 A 3)
  have hB := toNat_pack256 (lane64 B 0) (lane64 B 1) (lane64 B 2) (lane64 B 3)
  rw [pack256_lanes] at hA hB
  obtain ⟨bound, lt, le⟩ := digits_order (lane64 A 0) (lane64 A 1) (lane64 A 2) (lane64 A 3)
    (lane64 B 0) (lane64 B 1) (lane64 B 2) (lane64 B 3)
  simp only [m, zip256, moveMask_blend, hA, hB]
  exact ⟨(sub_negative _ 85 bound (by decide)).trans lt, (sub_negative _ 86 bound (by decide)).trans le⟩

theorem above (A B : V256) :
    let m := moveMask32 (blend32 (zip256 (fun x y => mask64 (x == y)) A B)
      (zip256 (fun x y => mask64 (y.ult x)) A B) 170#8)
    ((m - 85).toInt < 0 ↔ A.toNat < B.toNat) ∧ ((m - 86).toInt < 0 ↔ A.toNat ≤ B.toNat) := by
  have swapped := below B A
  simp only [zip256, BEq.comm (a := lane64 B _)] at swapped ⊢
  exact swapped

end UInt256Proof.Compare.NativeOrder

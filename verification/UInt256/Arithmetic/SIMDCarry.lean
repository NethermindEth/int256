import UInt256.Arithmetic.Carry
import UInt256.Arithmetic.RippleMasks
import CIL.SIMD.VectorLemmas

open CIL CIL.Vector UInt256Model

namespace UInt256Proof.SIMD

def carryBit (x y : W64) : W64 := if x + y < x then 1 else 0
def carryMask (x y : W64) : W64 := mask64 ((x + y).ult x)

theorem subtract_mask (x : W64) (p : Bool) :
    x - mask64 p = x + (if p then 1 else 0) := by
  cases p
  · simp [mask64]
  · change x - BitVec.allOnes 64 = x + 1
    rw [BitVec.sub_eq_add_neg, ← BitVec.neg_one_eq_allOnes, BitVec.neg_neg]
    rfl

theorem carryBit_bound (x y : W64) : (carryBit x y).toNat ≤ 1 := by
  unfold carryBit
  split <;> decide

theorem carry_base (x y : W64) : carry x y 0 = carryBit x y := by
  have h := carry_expression x y 0 (by decide)
  simpa [carryBit] using h.symm

theorem carry_mask_sum (x y incomingX incomingY : W64) :
    x + y - carryMask incomingX incomingY = x + y + carryBit incomingX incomingY := by
  rw [carryMask, subtract_mask]
  simp only [carryBit, BitVec.ult_eq_decide_lt, decide_eq_true_eq]

theorem bit_zero_or_one (c : W64) (h : c.toNat ≤ 1) : c = 0 ∨ c = 1 := by
  have hc : c.toNat = 0 ∨ c.toNat = 1 := by omega
  rcases hc with hc | hc
  · left; exact BitVec.eq_of_toNat_eq (by simpa using hc)
  · right; exact BitVec.eq_of_toNat_eq (by simpa using hc)

/-- A received carry creates an extra outgoing carry exactly when the speculative sum wraps. -/
theorem carry_no_propagation (x y c : W64) (hc : c.toNat ≤ 1)
    (h : c = 1 → x + y + 1 ≠ 0) : carry x y c = carryBit x y := by
  rcases bit_zero_or_one c hc with hc0 | hc1
  · subst c; exact carry_base x y
  · subst c
    have hn : ¬ x + y + 1 < x + y := by
      rw [increment_lt]
      exact h rfl
    have hh := carry_expression x y 1 (by decide)
    simp only [hn, ite_false] at hh
    exact hh.symm.trans (BitVec.add_zero (carryBit x y))

def speculative (a b : Limbs) : Limbs := fun i =>
  a i + b i + if i.val = 0 then 0 else
    carryBit (a ⟨i.val - 1, by omega⟩) (b ⟨i.val - 1, by omega⟩)

end UInt256Proof.SIMD

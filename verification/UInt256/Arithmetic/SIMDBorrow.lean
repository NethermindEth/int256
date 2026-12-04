import UInt256.Arithmetic.Borrow
import CIL.SIMD.VectorLemmas

open CIL UInt256Model CIL.Vector

namespace UInt256Proof

def independentBorrow (x y : W64) : W64 := borrow x y 0

def finalBorrow (a b : Limbs) : W64 :=
  borrow (a 3) (b 3) (borrow (a 2) (b 2) (borrow (a 1) (b 1) (borrow (a 0) (b 0) 0)))

def borrowMask (x y : W64) : W64 := mask64 (decide (x < y))

theorem borrow_mask_subtract (x y result : W64) :
    result + borrowMask x y = result - independentBorrow x y := by
  unfold borrowMask independentBorrow mask64
  rw [borrow_initial]
  by_cases h : x < y
  · have maskneg : (~~~(0 : W64)) = -(1 : W64) := by decide
    simp only [h, decide_true, ↓reduceIte, maskneg, BitVec.sub_eq_add_neg]
  · simp [h]

theorem borrow_mask_subtract_raw (x y result : W64) :
    result + mask64 (decide (x < y)) = result - independentBorrow x y :=
  borrow_mask_subtract x y result

theorem borrow_without_propagation (x y incoming : W64)
    (hc : incoming.toNat ≤ 1) (hp : x = y → incoming = 0) :
    borrow x y incoming = independentBorrow x y := by
  rw [← borrow_flags_or x y incoming hc]
  by_cases he : x = y
  · rw [hp he]
    simp [independentBorrow]
  · simp [he, independentBorrow]

/-- Fast speculation is valid precisely when an incoming borrow does not
    encounter an equal input limb. The condition includes the top limb because
    the implementation also promises its exact underflow flag. -/
def NoBorrowPropagation (a b : Limbs) : Prop :=
  (a 1 = b 1 → independentBorrow (a 0) (b 0) = 0) ∧
  (a 2 = b 2 → independentBorrow (a 1) (b 1) = 0) ∧
  (a 3 = b 3 → independentBorrow (a 2) (b 2) = 0)

def speculativeDifference (a b : Limbs) : Limbs := fun i =>
  if i.val = 0 then a 0 - b 0 else
  if i.val = 1 then a 1 - b 1 - independentBorrow (a 0) (b 0) else
  if i.val = 2 then a 2 - b 2 - independentBorrow (a 1) (b 1) else
    a 3 - b 3 - independentBorrow (a 2) (b 2)

theorem independent_borrow_chain (a b : Limbs) (hp : NoBorrowPropagation a b) :
    borrow (a 1) (b 1) (borrow (a 0) (b 0) 0) = independentBorrow (a 1) (b 1) ∧
    borrow (a 2) (b 2) (borrow (a 1) (b 1) (borrow (a 0) (b 0) 0)) =
      independentBorrow (a 2) (b 2) ∧
    borrow (a 3) (b 3)
      (borrow (a 2) (b 2) (borrow (a 1) (b 1) (borrow (a 0) (b 0) 0))) =
      independentBorrow (a 3) (b 3) := by
  have h1 := borrow_without_propagation (a 1) (b 1) (independentBorrow (a 0) (b 0))
    (borrow_bound _ _ _) hp.1
  have h2 := borrow_without_propagation (a 2) (b 2) (independentBorrow (a 1) (b 1))
    (borrow_bound _ _ _) hp.2.1
  have h3 := borrow_without_propagation (a 3) (b 3) (independentBorrow (a 2) (b 2))
    (borrow_bound _ _ _) hp.2.2
  change borrow (a 1) (b 1) (borrow (a 0) (b 0) 0) = _ at h1
  exact ⟨h1, by rw [h1]; exact h2, by rw [h1, h2]; exact h3⟩

theorem speculative_difference_words (a b : Limbs) (hp : NoBorrowPropagation a b) :
    speculativeDifference a b = differenceWords a b := by
  obtain ⟨h1, h2, _⟩ := independent_borrow_chain a b hp
  funext i
  simp only [speculativeDifference, differenceWords]
  rw [h2, h1]
  rfl

theorem speculative_difference_value (a b : Limbs) (hp : NoBorrowPropagation a b) :
    value (speculativeDifference a b) = value a - value b := by
  rw [speculative_difference_words a b hp, four_limb_difference]

end UInt256Proof

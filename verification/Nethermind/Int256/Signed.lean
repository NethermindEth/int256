import UInt256.Safety.ScalarResultContract

/-!
# Two's-complement order on limbs

An `Int256` compares its top limbs as `long` and the rest unsigned. That is the order of the
256-bit words read in two's complement.
-/

namespace Nethermind.Int256.Signed

open UInt256Model.Safety

theorem toInt_words (w0 w1 w2 w3 : BitVec 64) :
    (words w0 w1 w2 w3).toInt =
      w3.toInt * 2 ^ 192 + (w0.toNat + 2 ^ 64 * (w1.toNat + 2 ^ 64 * w2.toNat) : Nat) := by
  have := w0.isLt; have := w1.isLt; have := w2.isLt; have := w3.isLt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, words_toNat]
  split <;> split <;> omega

/-- The limb ladder of `Int256.op_LessThan` decides signed less-than. -/
theorem toInt_lt_words (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) :
    (words a0 a1 a2 a3).toInt < (words b0 b1 b2 b3).toInt ↔
      a3.toInt < b3.toInt ∨ (a3 = b3 ∧ (a2.toNat < b2.toNat ∨ (a2 = b2 ∧
        (a1.toNat < b1.toNat ∨ (a1 = b1 ∧ a0.toNat < b0.toNat))))) := by
  rw [toInt_words, toInt_words]
  have := a0.isLt; have := a1.isLt; have := a2.isLt; have := b0.isLt; have := b1.isLt; have := b2.isLt
  have a3e := BitVec.toInt_inj (x := a3) (y := b3)
  have a2e := BitVec.toNat_inj (x := a2) (y := b2)
  have a1e := BitVec.toNat_inj (x := a1) (y := b1)
  rw [← a3e, ← a2e, ← a1e]
  omega

set_option hygiene false in
/-- Walks `Int256.op_LessThan` through its two `long` locals (bound as `entry`) to each return, and
    decides the result with `toInt_lt_words`. -/
macro "int256_signed_ladder" : tactic => `(tactic| (
  intro input memory ⟨valid, world⟩
  obtain ⟨home0, home1, entered, enter⟩ := entry.checked memory input.left input.right valid.wellFormed
  cil_contract_steps (snapshots := (enter.frame []).snapshots)
    [enter.setup, entry.frame, Nethermind.Int256.Steps.add_zero_of_form]
  iterate 8 all_goals (try (split <;> cil_contract_steps (snapshots := (enter.frame []).snapshots)
    [entry.frame, Nethermind.Int256.Steps.add_zero_of_form]))
  all_goals
    cil_contract_returns
    simp only [inputValue_words memory input.left, inputValue_words memory input.right,
      Nethermind.Int256.Signed.toInt_lt_words, BitVec.lt_def]
    (repeat' split) <;> first | rfl | (exfalso; simp_all <;> omega)))

end Nethermind.Int256.Signed

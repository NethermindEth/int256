import Nethermind.Int256.Division
import UInt256.Methods.Shift.WholeShift

/-!
# Division by a power of two

`DivideFull` divides by a divisor with a single set bit by shifting the dividend's limbs right,
`DivideByPowerOfTwo64` through `DivideByPowerOfTwo256` for a bit in each limb of the divisor.
-/

namespace Nethermind.Int256.Division

open UInt256Model.Safety

theorem shift_quotient (x y : BitVec 256) (n : Nat) (hy : y.toNat = 2 ^ n) : x / y = x >>> n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, hy, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- A divisor whose only set bit is bit `c` of limb `k` is `2^(64·k + c)`. -/
theorem words_single (y : BitVec 64) (c : Nat) (hy : y.toNat = 2 ^ c) :
    (words y 0 0 0).toNat = 2 ^ c ∧ (words 0 y 0 0).toNat = 2 ^ (64 + c) ∧
      (words 0 0 y 0).toNat = 2 ^ (128 + c) ∧ (words 0 0 0 y).toNat = 2 ^ (192 + c) := by
  have zero : (0 : BitVec 64).toNat = 0 := rfl
  simp only [words_toNat, zero, hy, Nat.pow_add]
  generalize 2 ^ c = P
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

end Nethermind.Int256.Division

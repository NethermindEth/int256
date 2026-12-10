import Nethermind.Int256.DivRem2By1

/-!
# Schoolbook division by one word

`UInt256.DivideBy64Bits` normalises the divisor and the dividend by the same left shift, then divides
the five-word normalised dividend one word at a time with `UDivRem2By1`, carrying each remainder
into the next step. `digits_spec` assembles four such steps into the whole quotient and remainder,
and `normalised_spec` undoes the shift.
-/

namespace Nethermind.Int256.Division

/-- Four chained two-by-one steps divide `((((r·B + u3)·B + u2)·B + u1)·B + u0)` by `D`. -/
theorem digits_spec (D r u3 u2 u1 u0 q3 q2 q1 q0 r3 r2 r1 r0 : Nat) (pos : 0 < D)
    (s3 : r * 2 ^ 64 + u3 = q3 * D + r3) (s2 : r3 * 2 ^ 64 + u2 = q2 * D + r2)
    (s1 : r2 * 2 ^ 64 + u1 = q1 * D + r1) (s0 : r1 * 2 ^ 64 + u0 = q0 * D + r0) (lt : r0 < D) :
    (r * 2 ^ 256 + u3 * 2 ^ 192 + u2 * 2 ^ 128 + u1 * 2 ^ 64 + u0) / D =
        q3 * 2 ^ 192 + q2 * 2 ^ 128 + q1 * 2 ^ 64 + q0 ∧
      (r * 2 ^ 256 + u3 * 2 ^ 192 + u2 * 2 ^ 128 + u1 * 2 ^ 64 + u0) % D = r0 := by
  apply div_mod_of _ D _ r0 _ lt
  have whole : (q3 * 2 ^ 192 + q2 * 2 ^ 128 + q1 * 2 ^ 64 + q0) * D =
      q3 * D * 2 ^ 192 + q2 * D * 2 ^ 128 + q1 * D * 2 ^ 64 + q0 * D := by grind
  rw [whole]
  omega

/-- Shifting dividend and divisor left by the same amount keeps the quotient and scales the remainder. -/
theorem normalised_spec (X y s : Nat) (pos : 0 < y) :
    X * 2 ^ s / (y * 2 ^ s) = X / y ∧ X * 2 ^ s % (y * 2 ^ s) = X % y * 2 ^ s := by
  have p : 0 < 2 ^ s := Nat.two_pow_pos s
  exact ⟨Nat.mul_div_mul_right X y p, Nat.mul_mod_mul_right (2 ^ s) X y⟩

end Nethermind.Int256.Division

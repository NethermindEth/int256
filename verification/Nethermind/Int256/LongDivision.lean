import Nethermind.Int256.DivRem2By1

/-!
# Schoolbook division by one word

`UInt256.DivideBy64Bits` normalises the divisor and the dividend by the same left shift, then divides
the five-word normalised dividend one word at a time with `UDivRem2By1`, carrying each remainder
into the next step. `digits_spec` assembles four such steps into the whole quotient and remainder,
and `normalised_spec` undoes the shift.
-/

namespace Nethermind.Int256.Division

/-- Four chained two-by-one steps in base `B` give the whole numerator as quotient times `D` plus
    the last remainder. -/
theorem digits_eq (B D r u3 u2 u1 u0 q3 q2 q1 q0 r3 r2 r1 r0 : Nat)
    (s3 : r * B + u3 = q3 * D + r3) (s2 : r3 * B + u2 = q2 * D + r2)
    (s1 : r2 * B + u1 = q1 * D + r1) (s0 : r1 * B + u0 = q0 * D + r0) :
    r * B ^ 4 + u3 * B ^ 3 + u2 * B ^ 2 + u1 * B + u0 = (q3 * B ^ 3 + q2 * B ^ 2 + q1 * B + q0) * D + r0 := by
  calc r * B ^ 4 + u3 * B ^ 3 + u2 * B ^ 2 + u1 * B + u0
      = (r * B + u3) * B ^ 3 + u2 * B ^ 2 + u1 * B + u0 := by grind
    _ = (q3 * D + r3) * B ^ 3 + u2 * B ^ 2 + u1 * B + u0 := by rw [s3]
    _ = q3 * D * B ^ 3 + (r3 * B + u2) * B ^ 2 + u1 * B + u0 := by grind
    _ = q3 * D * B ^ 3 + (q2 * D + r2) * B ^ 2 + u1 * B + u0 := by rw [s2]
    _ = q3 * D * B ^ 3 + q2 * D * B ^ 2 + (r2 * B + u1) * B + u0 := by grind
    _ = q3 * D * B ^ 3 + q2 * D * B ^ 2 + (q1 * D + r1) * B + u0 := by rw [s1]
    _ = q3 * D * B ^ 3 + q2 * D * B ^ 2 + q1 * D * B + (r1 * B + u0) := by grind
    _ = q3 * D * B ^ 3 + q2 * D * B ^ 2 + q1 * D * B + (q0 * D + r0) := by rw [s0]
    _ = (q3 * B ^ 3 + q2 * B ^ 2 + q1 * B + q0) * D + r0 := by grind

/-- Four chained two-by-one steps divide `((((r·B + u3)·B + u2)·B + u1)·B + u0)` by `D`. -/
theorem digits_spec (D r u3 u2 u1 u0 q3 q2 q1 q0 r3 r2 r1 r0 : Nat)
    (s3 : r * 2 ^ 64 + u3 = q3 * D + r3) (s2 : r3 * 2 ^ 64 + u2 = q2 * D + r2)
    (s1 : r2 * 2 ^ 64 + u1 = q1 * D + r1) (s0 : r1 * 2 ^ 64 + u0 = q0 * D + r0) (lt : r0 < D) :
    (r * 2 ^ 256 + u3 * 2 ^ 192 + u2 * 2 ^ 128 + u1 * 2 ^ 64 + u0) / D =
        q3 * 2 ^ 192 + q2 * 2 ^ 128 + q1 * 2 ^ 64 + q0 ∧
      (r * 2 ^ 256 + u3 * 2 ^ 192 + u2 * 2 ^ 128 + u1 * 2 ^ 64 + u0) % D = r0 := by
  have e4 : (2 : Nat) ^ 256 = (2 ^ 64) ^ 4 := Nat.pow_mul 2 64 4
  have e3 : (2 : Nat) ^ 192 = (2 ^ 64) ^ 3 := Nat.pow_mul 2 64 3
  have e2 : (2 : Nat) ^ 128 = (2 ^ 64) ^ 2 := Nat.pow_mul 2 64 2
  rw [e4, e3, e2]
  exact div_mod_of _ D _ r0 (digits_eq _ D r u3 u2 u1 u0 q3 q2 q1 q0 r3 r2 r1 r0 s3 s2 s1 s0) lt

/-- Shifting dividend and divisor left by the same amount keeps the quotient and scales the remainder. -/
theorem normalised_spec (X y s : Nat) (pos : 0 < y) :
    X * 2 ^ s / (y * 2 ^ s) = X / y ∧ X * 2 ^ s % (y * 2 ^ s) = X % y * 2 ^ s := by
  have p : 0 < 2 ^ s := Nat.two_pow_pos s
  exact ⟨Nat.mul_div_mul_right X y p, Nat.mul_mod_mul_right (2 ^ s) X y⟩

end Nethermind.Int256.Division

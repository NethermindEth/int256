import Nethermind.Int256.LongDivision
import Nethermind.Int256.Division
import UInt256.Methods.Shift.WholeShift

/-!
# Division by one word

`UInt256.DivideBy64Bits` shifts divisor and dividend left until the divisor's top bit is set, divides
the five normalised limbs one digit at a time, skipping a digit whose running remainder and limb are
both zero, and shifts the last remainder back.
-/

namespace Nethermind.Int256.Division

open UInt256Model.Safety

/-- One digit of `DivideBy64Bits`: the quotient digit and the running remainder after it. -/
def digitStep (rem u dn : BitVec 64) : BitVec 64 × BitVec 64 :=
  if (rem ||| u) = 0 then (0, rem) else divRem2By1 rem (reciprocal dn) dn u

theorem digitStep_spec (rem u dn : BitVec 64) (norm : topBit ≤ dn.toNat) (below : rem.toNat < dn.toNat) :
    rem.toNat * 2 ^ 64 + u.toNat = (digitStep rem u dn).1.toNat * dn.toNat + (digitStep rem u dn).2.toNat ∧
      (digitStep rem u dn).2.toNat < dn.toNat := by
  rw [topBit_eq] at norm
  unfold digitStep
  split
  · next zero =>
    obtain ⟨r0, u0⟩ := BitVec.or_eq_zero_iff.1 zero
    subst r0 u0
    exact ⟨by simp, below⟩
  · obtain ⟨hq, hr⟩ := divRem2By1_spec rem dn u norm below
    rw [hq, hr]
    exact ⟨(Nat.div_add_mod' _ _).symm, Nat.mod_lt _ (by omega)⟩

/-- Four digit steps divide the five normalised limbs `r, u3, u2, u1, u0` by `D`. -/
theorem digits_chain (D r u3 u2 u1 u0 : BitVec 64) (norm : topBit ≤ D.toNat) (below : r.toNat < D.toNat) :
    (r.toNat * 2 ^ 256 + u3.toNat * 2 ^ 192 + u2.toNat * 2 ^ 128 + u1.toNat * 2 ^ 64 + u0.toNat) / D.toNat =
        (digitStep r u3 D).1.toNat * 2 ^ 192 + (digitStep (digitStep r u3 D).2 u2 D).1.toNat * 2 ^ 128 +
          (digitStep (digitStep (digitStep r u3 D).2 u2 D).2 u1 D).1.toNat * 2 ^ 64 +
          (digitStep (digitStep (digitStep (digitStep r u3 D).2 u2 D).2 u1 D).2 u0 D).1.toNat ∧
      (r.toNat * 2 ^ 256 + u3.toNat * 2 ^ 192 + u2.toNat * 2 ^ 128 + u1.toNat * 2 ^ 64 + u0.toNat) % D.toNat =
        (digitStep (digitStep (digitStep (digitStep r u3 D).2 u2 D).2 u1 D).2 u0 D).2.toNat := by
  rw [topBit_eq] at norm
  obtain ⟨e3, b3⟩ := digitStep_spec r u3 D norm below
  obtain ⟨e2, b2⟩ := digitStep_spec _ u2 D norm b3
  obtain ⟨e1, b1⟩ := digitStep_spec _ u1 D norm b2
  obtain ⟨e0, b0⟩ := digitStep_spec _ u0 D norm b1
  exact digits_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ e3 e2 e1 e0 b0

/-- A left shift by `s` of a four-limb value, spread over five limbs with the bits shifted out on top. -/
theorem normalise_words (x0 x1 x2 x3 : BitVec 64) (s : Nat) (lt : s < 64) :
    (x3 >>> (64 - s)).toNat * 2 ^ 256 + ((x3 <<< s) ||| (x2 >>> (64 - s))).toNat * 2 ^ 192 +
        ((x2 <<< s) ||| (x1 >>> (64 - s))).toNat * 2 ^ 128 + ((x1 <<< s) ||| (x0 >>> (64 - s))).toNat * 2 ^ 64 +
        (x0 <<< s).toNat =
      (words x0 x1 x2 x3).toNat * 2 ^ s := by
  have shifted := congrArg BitVec.toNat (UInt256Proof.Shift.left_words_zero x0 x1 x2 x3 s lt)
  have packed : ∀ a0 a1 a2 a3 : BitVec 64, UInt256Proof.Shift.pack a0 a1 a2 a3 = words a0 a1 a2 a3 :=
    fun _ _ _ _ => rfl
  rw [packed, packed, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, words_toNat, words_toNat] at shifted
  rw [words_toNat]
  generalize hx : x0.toNat + 2 ^ 64 * (x1.toNat + 2 ^ 64 * (x2.toNat + 2 ^ 64 * x3.toNat)) = X at shifted ⊢
  have split := Nat.div_add_mod' (X * 2 ^ s) (2 ^ 256)
  have top : X * 2 ^ s / 2 ^ 256 = (x3 >>> (64 - s)).toNat := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have pow : (2 : Nat) ^ 256 = 2 ^ (256 - s) * 2 ^ s := by rw [← Nat.pow_add]; congr 1; omega
    rw [pow, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos s)]
    have pow' : (2 : Nat) ^ (256 - s) = 2 ^ 192 * 2 ^ (64 - s) := by rw [← Nat.pow_add]; congr 1; omega
    rw [pow', ← Nat.div_div_eq_div_mul]
    congr 1
    apply Nat.div_eq_of_lt_le
    · rw [← hx]
      have := Nat.zero_le (x0.toNat + 2 ^ 64 * (x1.toNat + 2 ^ 64 * x2.toNat))
      generalize x3.toNat = a at *
      grind
    · rw [← hx]
      have := x0.isLt
      have := x1.isLt
      have := x2.isLt
      generalize x0.toNat = a at *
      generalize x1.toNat = b at *
      generalize x2.toNat = c at *
      generalize x3.toNat = e at *
      have hb : 2 ^ 64 * b ≤ 2 ^ 64 * (2 ^ 64 - 1) := Nat.mul_le_mul_left _ (by omega)
      have hc : 2 ^ 128 * c ≤ 2 ^ 128 * (2 ^ 64 - 1) := Nat.mul_le_mul_left _ (by omega)
      grind
  rw [top] at split
  rw [← split, shifted]
  grind

/-- With no shift the five limbs are a zero top limb over the dividend's own four. -/
theorem unshifted_words (x0 x1 x2 x3 : BitVec 64) :
    (0#64).toNat * 2 ^ 256 + x3.toNat * 2 ^ 192 + x2.toNat * 2 ^ 128 + x1.toNat * 2 ^ 64 + x0.toNat =
      (words x0 x1 x2 x3).toNat * 2 ^ 0 := by
  rw [words_toNat]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.zero_add, Nat.pow_zero, Nat.mul_one]
  omega

/-- Undoing a common shift: the quotient is unchanged and the remainder shifts back. -/
theorem unnormalise (X Y s : Nat) (pos : 0 < Y) (N D r : Nat) (hN : N = X * 2 ^ s) (hD : D = Y * 2 ^ s)
    (hr : N % D = r) : N / D = X / Y ∧ r / 2 ^ s = X % Y := by
  subst hN hD
  obtain ⟨q, m⟩ := normalised_spec X Y s pos
  refine ⟨q, ?_⟩
  rw [← hr, m, Nat.mul_div_cancel _ (Nat.two_pow_pos s)]

/-- A two-by-one step's quotient and remainder, as the step equation `steps_unnormalise` takes. -/
theorem udiv_step (N D q r : Nat) (pos : 0 < D) (hq : q = N / D) (hr : r = N % D) : N = q * D + r ∧ r < D := by
  subst hq hr
  exact ⟨(Nat.div_add_mod' N D).symm, Nat.mod_lt _ pos⟩

/-- A skipped step, whose running remainder and limb are both zero, keeps the zero remainder. -/
theorem skip_step (rem u : BitVec 64) (D : Nat) (zero : rem ||| u = 0) :
    rem.toNat * 2 ^ 64 + u.toNat = 0 * D + rem.toNat := by
  obtain ⟨r0, u0⟩ := BitVec.or_eq_zero_iff.1 zero
  subst r0 u0
  simp

/-- Four chained two-by-one steps over a dividend and divisor both shifted left by `s` give the quotient
    of the unshifted ones, and their last remainder shifted back is the unshifted remainder. -/
theorem steps_unnormalise (X Y s : Nat) (pos : 0 < Y) (D r u3 u2 u1 u0 q3 q2 q1 q0 r3 r2 r1 r0 : Nat)
    (s3 : r * 2 ^ 64 + u3 = q3 * D + r3) (s2 : r3 * 2 ^ 64 + u2 = q2 * D + r2)
    (s1 : r2 * 2 ^ 64 + u1 = q1 * D + r1) (s0 : r1 * 2 ^ 64 + u0 = q0 * D + r0) (lt : r0 < D)
    (hN : r * 2 ^ 256 + u3 * 2 ^ 192 + u2 * 2 ^ 128 + u1 * 2 ^ 64 + u0 = X * 2 ^ s) (hD : D = Y * 2 ^ s) :
    q3 * 2 ^ 192 + q2 * 2 ^ 128 + q1 * 2 ^ 64 + q0 = X / Y ∧ r0 / 2 ^ s = X % Y := by
  obtain ⟨quotient, remainder⟩ := digits_spec D r u3 u2 u1 u0 q3 q2 q1 q0 r3 r2 r1 r0 s3 s2 s1 s0 lt
  obtain ⟨q, m⟩ := unnormalise X Y s pos _ _ _ hN hD remainder
  exact ⟨quotient.symm.trans q, m⟩

end Nethermind.Int256.Division

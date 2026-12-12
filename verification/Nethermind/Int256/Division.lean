import Nethermind.Int256.Refinement
import UInt256.Safety.ScalarResultContract

/-!
# Division contracts

`UInt256.Divide` and its helpers throw on a zero divisor, so their contracts take a nonzero right
operand. `DivideFull` is reached only once the dividend exceeds the divisor, which its shortcut for a
divisor of 2^255 or more relies on.
-/

namespace Nethermind.Int256.Division

open CIL.Safety UInt256Model.Safety

/-- `wrappingBinary` for a nonzero right operand. -/
def nonzeroBinary (operation : BitVec 256 → BitVec 256 → BitVec 256) (program : CIL.Program) :
    MethodContract BinaryInput Unit where
  args input := binaryArguments input.left input.right input.output
  results _ := []
  pre input memory := CallingConditions program memory [input.left, input.right] [input.output] ∧
    inputValue memory input.right ≠ 0
  footprint input := [(input.output, 32)]
  post input initial final _ := read final input.output 32 1 =
    .ok (numberBytes (operation (inputValue initial input.left) (inputValue initial input.right)).toNat 32)

/-- `DivideFull(in x, in y, out res)`: the quotient, for a nonzero divisor below the dividend. -/
def fullDivision (program : CIL.Program) : MethodContract BinaryInput Unit where
  args input := binaryArguments input.left input.right input.output
  results _ := []
  pre input memory := CallingConditions program memory [input.left, input.right] [input.output] ∧
    inputValue memory input.right ≠ 0 ∧ inputValue memory input.right < inputValue memory input.left
  footprint input := [(input.output, 32)]
  post input initial final _ := read final input.output 32 1 =
    .ok (numberBytes (inputValue initial input.left / inputValue initial input.right).toNat 32)

/-- The published `nonzeroBinary` follows from the gate's for a program with no static fields. -/
theorem refines {program : CIL.Program} {method : Nat} (statics : programStaticDescriptors program = [])
    {operation : BitVec 256 → BitVec 256 → BitVec 256} (holds : (nonzeroBinary operation program).Holds program method) :
    (Contracts.nonzeroBinary operation).Holds program method :=
  Refinement.holds_transport holds (fun i => ⟨i.left, i.right, i.output⟩) id (fun _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ _ ⟨call, nonzero⟩ => ⟨Refinement.calling statics call, by simpa only [Refinement.word_eq] using nonzero⟩)
    (fun _ => rfl)
    (fun _ _ _ _ _ post => by
      simpa only [Contracts.nonzeroBinary, nonzeroBinary, Refinement.word_eq, Refinement.wordBytes_eq] using post)

theorem words_lt_limb (w0 w1 w2 w3 : BitVec 64) :
    (words w0 w1 w2 w3).toNat < 2 ^ 64 ↔ w1 ||| w2 ||| w3 = 0 := by
  rw [words_toNat]
  have := w0.isLt
  simp only [BitVec.or_eq_zero_iff, ← BitVec.toNat_inj]
  simp
  omega

/-- `(y & ~1) == 0` leaves only the low bit. -/
theorem low_bit (y : BitVec 64) (small : y &&& 0xFFFFFFFFFFFFFFFE#64 = 0#64) : y.toNat < 2 := by
  have h := congrArg (fun v : BitVec 64 => (v >>> 1).toNat) small
  simp only [BitVec.ushiftRight_and_distrib] at h
  rw [show (0xFFFFFFFFFFFFFFFE#64) >>> 1 = BitVec.ofNat 64 (2 ^ 63 - 1) by decide, BitVec.toNat_and,
    BitVec.toNat_ofNat, show (2 ^ 63 - 1) % 2 ^ 64 = 2 ^ 63 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.zero_shiftRight, Nat.zero_mod] at h
  have := y.isLt
  omega

/-- A nonzero divisor below 2 is one, so the quotient is the dividend. -/
theorem quotient_of_small (x : BitVec 256) (y0 y1 y2 y3 : BitVec 64)
    (small : y0 &&& 0xFFFFFFFFFFFFFFFE#64 = 0#64) (fits : (words y0 y1 y2 y3).toNat < 2 ^ 64)
    (nonzero : words y0 y1 y2 y3 ≠ 0) : x / words y0 y1 y2 y3 = x := by
  have one : words y0 y1 y2 y3 = 1#256 := by
    have low := low_bit y0 small
    have ne : (words y0 y1 y2 y3).toNat ≠ 0 := fun h => nonzero (BitVec.eq_of_toNat_eq (by simpa using h))
    apply BitVec.eq_of_toNat_eq
    rw [words_toNat] at fits ne ⊢
    simp only [BitVec.toNat_ofNat]
    omega
  rw [one, BitVec.udiv_one]

/-- A zero low limb of a divisor below 2^64 makes the divisor zero. -/
theorem divisor_zero (y1 y2 y3 : BitVec 64) (fits : (words 0#64 y1 y2 y3).toNat < 2 ^ 64) :
    words 0#64 y1 y2 y3 = 0 := by
  apply BitVec.eq_of_toNat_eq
  have zero : (0 : BitVec 256).toNat = 0 := rfl
  rw [words_toNat] at fits ⊢
  rw [zero]
  simp only [BitVec.toNat_ofNat] at fits ⊢
  omega

/-- The quotient's bytes for a quotient known in naturals. -/
theorem quotient_bytes (x0 x1 x2 x3 y0 y1 y2 y3 : BitVec 64) (q : Nat)
    (h : (words x0 x1 x2 x3).toNat / (words y0 y1 y2 y3).toNat = q) :
    numberBytes (words x0 x1 x2 x3 / words y0 y1 y2 y3).toNat 32 = numberBytes q 32 := by
  rw [BitVec.toNat_udiv, h]

end Nethermind.Int256.Division

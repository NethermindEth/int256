import UInt256.Safety.ShiftMethodContract
import UInt256.Safety.ScalarResultContract
import Nethermind.Int256.Refinement

/-!
# Arithmetic right shift on limbs

`Int256.RightShift` is the unsigned limb funnel of `UInt256.Rsh` with the top limb shifted
arithmetically and the vacated limbs filled with its sign. A negative word is the complement of a
nonnegative one, so both follow from the unsigned limb lemmas.
-/

namespace Nethermind.Int256.Sar

open CIL.Safety UInt256Model.Safety UInt256Proof.Shift

/-- The signed shift's result: a count the shift rejects leaves only the sign. -/
def sarResult (initial : BitVec 256) (count : BitVec 32) : BitVec 256 :=
  match effectiveCount count with
  | none => initial.sshiftRight 256
  | some n => initial.sshiftRight n

/-- From `CallingConditions` (the output may overlap the operand) the shift returns, changes only
    the output, and the output reads back the signed shift of the initial operand. -/
def sarOut (program : CIL.Program) : MethodContract ShiftInput Unit where
  args input := [.reference (.address input.input), .scalar (.i32 input.count), .reference (.address input.output)]
  results _ := []
  pre input memory := CallingConditions program memory [input.input] [input.output]
  footprint input := [(input.output, 32)]
  post input initial final _ := read final input.output 32 1 =
    .ok (numberBytes (sarResult (inputValue initial input.input) input.count).toNat 32)

theorem msb_words (x0 x1 x2 x3 : BitVec 64) : (words x0 x1 x2 x3).msb = x3.msb := by
  unfold words
  rw [BitVec.msb_append, BitVec.msb_append, BitVec.msb_append]
  simp

theorem not_words (x0 x1 x2 x3 : BitVec 64) :
    ~~~words x0 x1 x2 x3 = words (~~~x0) (~~~x1) (~~~x2) (~~~x3) := by
  unfold words
  rw [BitVec.not_append, BitVec.not_append, BitVec.not_append]

theorem not_join (low high : BitVec 64) (n : Nat) (bound : n < 64) :
    ~~~((~~~low >>> n) ||| (~~~high <<< (64 - n))) = (low >>> n) ||| (high <<< (64 - n)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i below
  simp only [BitVec.getLsbD_not, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, below,
    decide_true, Bool.true_and]
  by_cases low_bit : i < 64 - n
  · simp [low_bit, show n + i < 64 by omega]
  · have high : 64 ≤ n + i := by omega
    simp [low_bit, high, BitVec.getLsbD_of_ge low (n + i) high, BitVec.getLsbD_of_ge (~~~low) (n + i) high,
      show i - (64 - n) < 64 by omega]

theorem fill_false (x : BitVec 64) (sign : x.msb = false) : x >>> 63 = 0 := by
  have := BitVec.msb_eq_false_iff_two_mul_lt.mp sign
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_zero, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.zero_mod]
  simp only [Nat.reducePow] at *
  omega

theorem sign_false (x : BitVec 64) (n : Nat) (sign : x.msb = false) : x.sshiftRight n = x >>> n :=
  BitVec.sshiftRight_eq_of_msb_false sign

theorem sign_true (x : BitVec 64) (n : Nat) (sign : x.msb = true) : x.sshiftRight n = ~~~(~~~x >>> n) :=
  BitVec.sshiftRight_eq_of_msb_true sign

theorem not_msb (x : BitVec 64) (sign : x.msb = true) : (~~~x).msb = false := by
  simp [BitVec.msb_not, sign]

/-- The arithmetic shift by `64 * whole + n` as the four limbs the method stores. -/
def sarWords (whole : Nat) (x0 x1 x2 x3 : BitVec 64) (n : Nat) : BitVec 256 :=
  let join := fun (low high : BitVec 64) => (low >>> n) ||| (high <<< (64 - n))
  let fill := x3.sshiftRight 63
  match whole with
  | 0 => words (join x0 x1) (join x1 x2) (join x2 x3) (x3.sshiftRight n)
  | 1 => words (join x1 x2) (join x2 x3) (x3.sshiftRight n) fill
  | 2 => words (join x2 x3) (x3.sshiftRight n) fill fill
  | _ => words (x3.sshiftRight n) fill fill fill

theorem sar_words (whole : Nat) (small : whole < 4) (x0 x1 x2 x3 : BitVec 64) (n : Nat) (bound : n < 64) :
    (words x0 x1 x2 x3).sshiftRight (64 * whole + n) = sarWords whole x0 x1 x2 x3 n := by
  have cases : whole = 0 ∨ whole = 1 ∨ whole = 2 ∨ whole = 3 := by omega
  cases sign : x3.msb
  · rw [BitVec.sshiftRight_eq_of_msb_false (by rw [msb_words, sign])]
    rcases cases with rfl | rfl | rfl | rfl <;>
      simp only [sarWords, sign_false _ _ sign, fill_false _ sign, words_pack, Nat.mul_zero, Nat.zero_add,
        Nat.mul_one, Nat.reduceMul]
    · exact right_words_zero _ _ _ _ _ bound
    · exact right_words_one _ _ _ _ _ bound
    · exact right_words_two _ _ _ _ _ bound
    · exact right_words_three _ _ _ _ _ bound
  · rw [BitVec.sshiftRight_eq_of_msb_true (by rw [msb_words, sign]), not_words]
    rcases cases with rfl | rfl | rfl | rfl <;>
      simp only [sarWords, sign_true _ _ sign, fill_false _ (not_msb _ sign), words_pack, Nat.mul_zero,
        Nat.zero_add, Nat.mul_one, Nat.reduceMul]
    · rw [right_words_zero _ _ _ _ _ bound, ← words_pack, not_words, not_join _ _ _ bound,
        not_join _ _ _ bound, not_join _ _ _ bound]; rfl
    · rw [right_words_one _ _ _ _ _ bound, ← words_pack, not_words, not_join _ _ _ bound,
        not_join _ _ _ bound]; rfl
    · rw [right_words_two _ _ _ _ _ bound, ← words_pack, not_words, not_join _ _ _ bound]; rfl
    · rw [right_words_three _ _ _ _ _ bound, ← words_pack, not_words]; rfl

/-- A count the method answers with the sign alone. -/
theorem sar_fill (x0 x1 x2 x3 : BitVec 64) :
    (words x0 x1 x2 x3).sshiftRight 256 =
      words (x3.sshiftRight 63) (x3.sshiftRight 63) (x3.sshiftRight 63) (x3.sshiftRight 63) := by
  cases sign : x3.msb
  · rw [BitVec.sshiftRight_eq_of_msb_false (by rw [msb_words, sign]), sign_false _ _ sign, fill_false _ sign]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, words_toNat, BitVec.toNat_zero, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.zero_mod]
    have := x0.isLt; have := x1.isLt; have := x2.isLt; have := x3.isLt
    omega
  · rw [BitVec.sshiftRight_eq_of_msb_true (by rw [msb_words, sign]), sign_true _ _ sign,
      fill_false _ (not_msb _ sign)]
    have zero : ~~~words x0 x1 x2 x3 >>> 256 = 0 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_zero, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.zero_mod]
      have := (~~~words x0 x1 x2 x3).isLt
      omega
    rw [zero]
    decide

/-- The bytes `Int256.Rsh` stores for a shift by `64 * whole + count % 64`, limb by limb, as the
    method computes them. -/
def sarLimbs (whole : Nat) (x0 x1 x2 x3 : BitVec 64) (count : BitVec 32) : List (BitVec 8) :=
  let n := ((count &&& 63#32) &&& 63#32).toNat % 64
  let c := ((63#32 - (count &&& 63#32)) &&& 63#32).toNat % 64
  let join := fun (low high : BitVec 64) => (low >>> n) ||| ((high <<< 1) <<< c)
  let fill := x3.sshiftRight 63
  match whole with
  | 0 => limbBytes (join x0 x1) (join x1 x2) (join x2 x3) (x3.sshiftRight n)
  | 1 => limbBytes (join x1 x2) (join x2 x3) (x3.sshiftRight n) fill
  | 2 => limbBytes (join x2 x3) (x3.sshiftRight n) fill fill
  | _ => limbBytes (x3.sshiftRight n) fill fill fill

/-- The stored limbs denote the contract's result for every count the whole-limb route selects. -/
theorem sarLimbs_result (whole : Nat) (small : whole < 4) (x0 x1 x2 x3 : BitVec 64) (count : BitVec 32)
    (selected : effectiveCount count = some (64 * whole + count.toNat % 64)) :
    sarLimbs whole x0 x1 x2 x3 count = numberBytes (sarResult (words x0 x1 x2 x3) count).toNat 32 := by
  have bound := Nat.mod_lt count.toNat (show 0 < 64 by decide)
  simp only [sarResult, selected, sar_words whole small _ _ _ _ _ bound]
  have cases : whole = 0 ∨ whole = 1 ∨ whole = 2 ∨ whole = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;>
    simp only [sarLimbs, sarWords, limbBytes, masked_count, complement_count, left_carry _ _ bound]

/-- The bytes stored for a count the method answers with the sign alone. -/
theorem sarFill_result (x0 x1 x2 x3 : BitVec 64) (count : BitVec 32) (none : effectiveCount count = none) :
    limbBytes (x3.sshiftRight 63) (x3.sshiftRight 63) (x3.sshiftRight 63) (x3.sshiftRight 63) =
      numberBytes (sarResult (words x0 x1 x2 x3) count).toNat 32 := by
  simp only [sarResult, none, sar_fill, limbBytes]

/-- A run whose output denotes another value refutes `sarOut`. -/
theorem sarOut_refuted {program : CIL.Program} {method : Nat} (fuel : Nat)
    (memory : Memory) (input : Reference) (count : BitVec 32) (output : Reference) (actual : BitVec 256)
    (call : CallingConditions program memory [input] [output])
    (observed : (invoke program fuel method
      [.reference (.address input), .scalar (.i32 count), .reference (.address output)] memory).map
        (fun outcome => inputValue outcome.1 output) = .ok actual)
    (different : actual ≠ sarResult (inputValue memory input) count) :
    (sarOut program).Refuted program method := by
  cases ran : invoke program fuel method
      [.reference (.address input), .scalar (.i32 count), .reference (.address output)] memory with
  | error _ => simp [ran, Except.map] at observed
  | ok outcome =>
    simp only [ran, Except.map, Except.ok.injEq] at observed
    exact .of_return (input := ⟨input, count, output⟩) call ran
      fun ⟨_, _, _, post⟩ => different (observed ▸ inputValue_of_encoded_read post)

theorem arithmeticShiftRight_eq (value : BitVec 256) (count : BitVec 32) :
    Contracts.arithmeticShiftRight value count = sarResult value count := rfl

/-- The published `Nethermind.Int256.Contracts.sar` follows from `sarOut` for a program with no
    static fields. -/
theorem refines {program : CIL.Program} {method : Nat} (statics : programStaticDescriptors program = [])
    (holds : (sarOut program).Holds program method) : Contracts.sar.Holds program method :=
  Refinement.holds_transport holds (fun i => ⟨i.input, i.count, i.output⟩) id (fun _ => rfl)
    (fun _ _ _ _ _ => rfl) (fun _ _ call => Refinement.calling statics call) (fun _ => rfl)
    (fun _ _ _ _ _ post => by
      simpa only [Contracts.sar, Contracts.shift, sarOut, Refinement.word_eq, Refinement.wordBytes_eq,
        arithmeticShiftRight_eq] using post)

end Nethermind.Int256.Sar

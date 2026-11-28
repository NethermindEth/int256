import CIL
import UInt256.Safety.BinaryMethodContract
import UInt256.Methods.Shift.Contract
import UInt256.Methods.Shift.WholeShift
import UInt256.Methods.Shift.Arithmetic
import UInt256.Methods.Shift.SafetyCountMath

/-! The shift entry points as LeanCIL contracts: the out-parameter form of `Lsh`, `Rsh`,
    `LeftShift` and `RightShift`, and the value-returning operators. -/

namespace UInt256Model.Safety
open CIL.Safety UInt256Proof.Shift

/-- The operand reference, signed count and output reference of an out-parameter shift. -/
structure ShiftInput where
  input : Reference
  count : BitVec 32
  output : Reference

/-- From `CallingConditions` (the output may overlap the operand) the shift returns, changes
    only the output, and the output reads back the full signed-count result of the initial operand. -/
def shiftOut (direction : Direction) (program : CIL.Program) : MethodContract ShiftInput Unit where
  args input := [.reference (.address input.input), .scalar (.i32 input.count), .reference (.address input.output)]
  results _ := []
  pre input memory := CallingConditions program memory [input.input] [input.output]
  footprint input := [(input.output, 32)]
  post input initial final _ := read final input.output 32 1 =
    .ok (numberBytes (result direction (inputValue initial input.input) input.count).toNat 32)

/-- The operand reference and signed count of a shift operator. -/
structure ShiftValueInput where
  input : Reference
  count : BitVec 32

/-- The operator returns the result's 32 bytes as an aggregate and changes no caller memory. -/
def shiftValue (direction : Direction) (program : CIL.Program) :
    MethodContract ShiftValueInput (BitVec 256) where
  args input := [.reference (.address input.input), .scalar (.i32 input.count)]
  results value := [.scalar (.aggregate (numberBytes value.toNat 32))]
  pre input memory := CallingConditions program memory [input.input] []
  footprint _ := []
  post input initial _ value := value = result direction (inputValue initial input.input) input.count

/-- `words` and the shift lemmas' `pack` order limbs alike. -/
theorem words_pack (a0 a1 a2 a3 : BitVec 64) : words a0 a1 a2 a3 = pack a0 a1 a2 a3 := rfl

/-- `Vector256.Create(u0, u1, u2, u3)` holds the limbs in `words` order. -/
theorem pack256_words (u0 u1 u2 u3 : BitVec 64) : CIL.Vector.pack256 u0 u1 u2 u3 = words u0 u1 u2 u3 := by
  apply BitVec.eq_of_toNat_eq
  simp only [CIL.Vector.pack256, words, append_toNat]
  omega

theorem masked_count (count : BitVec 32) : ((count &&& 63#32) &&& 63#32).toNat % 64 = count.toNat % 64 := by
  have mask := mask_count count
  have twice := mask_count (count &&& 63#32)
  simp only [BitVec.ofNat_eq_ofNat] at *
  rw [twice, mask]
  simp

theorem complement_count (count : BitVec 32) :
    ((63#32 - (count &&& 63#32)) &&& 63#32).toNat % 64 = 63 - count.toNat % 64 := by
  have mask := mask_count (63 - (count &&& 63))
  have carry := carry_count count
  simp only [BitVec.ofNat_eq_ofNat] at *
  rw [mask, carry]
  have := Nat.mod_lt count.toNat (show 0 < 64 by decide)
  omega

/-- The bytes a left shift by `64 * whole + count % 64` stores, limb by limb, as the method computes them. -/
def leftLimbs (whole : Nat) (x0 x1 x2 x3 : BitVec 64) (count : BitVec 32) : List (BitVec 8) :=
  let n := ((count &&& 63#32) &&& 63#32).toNat % 64
  let c := ((63#32 - (count &&& 63#32)) &&& 63#32).toNat % 64
  let join := fun (high low : BitVec 64) => (high <<< n) ||| ((low >>> 1) >>> c)
  match whole with
  | 0 => limbBytes (x0 <<< n) (join x1 x0) (join x2 x1) (join x3 x2)
  | 1 => limbBytes 0 (x0 <<< n) (join x1 x0) (join x2 x1)
  | 2 => limbBytes 0 0 (x0 <<< n) (join x1 x0)
  | _ => limbBytes 0 0 0 (x0 <<< n)

def rightLimbs (whole : Nat) (x0 x1 x2 x3 : BitVec 64) (count : BitVec 32) : List (BitVec 8) :=
  let n := ((count &&& 63#32) &&& 63#32).toNat % 64
  let c := ((63#32 - (count &&& 63#32)) &&& 63#32).toNat % 64
  let join := fun (low high : BitVec 64) => (low >>> n) ||| ((high <<< 1) <<< c)
  match whole with
  | 0 => limbBytes (join x0 x1) (join x1 x2) (join x2 x3) (x3 >>> n)
  | 1 => limbBytes (join x1 x2) (join x2 x3) (x3 >>> n) 0
  | 2 => limbBytes (join x2 x3) (x3 >>> n) 0 0
  | _ => limbBytes (x3 >>> n) 0 0 0

/-- The stored limbs denote the contract's result for every count the whole-limb route selects. -/
theorem shiftLimbs_result (direction : Direction) (whole : Nat) (small : whole < 4)
    (x0 x1 x2 x3 : BitVec 64) (count : BitVec 32)
    (selected : effectiveCount count = some (64 * whole + count.toNat % 64)) :
    (match direction with
      | .left => leftLimbs whole x0 x1 x2 x3 count
      | .right => rightLimbs whole x0 x1 x2 x3 count) =
      numberBytes (result direction (words x0 x1 x2 x3) count).toNat 32 := by
  have bound := Nat.mod_lt count.toNat (show 0 < 64 by decide)
  simp only [result, selected]
  have cases : whole = 0 ∨ whole = 1 ∨ whole = 2 ∨ whole = 3 := by omega
  cases direction <;> rcases cases with rfl | rfl | rfl | rfl <;>
    simp only [leftLimbs, rightLimbs, limbBytes, masked_count, complement_count, right_carry _ _ bound,
      left_carry _ _ bound, words_pack, Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceMul]
  · rw [left_words_zero _ _ _ _ _ bound]
  · rw [left_words_one _ _ _ _ _ bound]
  · rw [left_words_two _ _ _ _ _ bound]
  · rw [left_words_three _ _ _ _ _ bound]
  · rw [right_words_zero _ _ _ _ _ bound]
  · rw [right_words_one _ _ _ _ _ bound]
  · rw [right_words_two _ _ _ _ _ bound]
  · rw [right_words_three _ _ _ _ _ bound]

/-- A count the method answers with zero denotes the contract's zero result. -/
theorem zero_result (direction : Direction) (initial : BitVec 256) (count : BitVec 32)
    (none : effectiveCount count = none) :
    List.replicate 32 0 = numberBytes (result direction initial count).toNat 32 := by
  simp only [result, none]
  decide

/-- Returning through the frame keeps the output bytes and confines the caller's memory to the output. -/
theorem shiftOut_finish {direction : Direction} {program : CIL.Program} {memory last final : Memory}
    {frame : Frame} {input output : Reference} {count : BitVec 32} {bytes : List (BitVec 8)}
    (outputOld : output.allocation < memory.nextIdentity)
    (kept : MemoryBelow memory.nextIdentity memory last) (grows : memory.nextIdentity ≤ last.nextIdentity)
    (framed : Confined [(output, 32)] last final) (readback : read final output 32 1 = .ok bytes)
    (owned : ∀ id ∈ frame.owned, memory.nextIdentity ≤ id)
    (value : bytes = numberBytes (result direction (inputValue memory input) count).toNat 32) :
    Confined [(output, 32)] memory (leaveFrame frame final) ∧
      (shiftOut direction program).Returns ⟨input, count, output⟩ memory (leaveFrame frame final) [] := by
  refine ⟨((Confined.ofMemoryBelow kept (Nat.le_refl _) grows).trans framed).after_leaveFrame owned,
    (), rfl, ?_⟩
  show read (leaveFrame frame final) output 32 1 = _
  rw [(leaveFrame_preserves_memory_below frame final _ owned).read output outputOld, readback, value]

/-- A caller operand below the watermark of kept memory denotes the same value. -/
theorem shift_inputValue_below {before after : Memory} {watermark : Nat} (kept : MemoryBelow watermark before after)
    (reference : Reference) (old : reference.allocation < watermark) :
    inputValue after reference = inputValue before reference := by
  rw [inputValue_words, inputValue_words]
  simp only [ArgumentView.word_below kept ⟨reference, 32⟩ old]

/-- A 32-byte local holding the encoding of a word denotes that word. -/
theorem shift_localNumber (value : BitVec 256) :
    localNumber (.aggregate 32) (.aggregate (numberBytes value.toNat 32)) = .ok value.toNat := by
  have small : value.toNat < 256 ^ 32 := by simpa using value.isLt
  simp [localNumber, CIL.Value.hasUnspecified, numberBytes_length, byteNumber_numberBytes, Nat.mod_eq_of_lt small]
  rfl

/-- A run whose output denotes another value refutes the out-parameter contract. -/
theorem shiftOut_refuted {direction : Direction} {program : CIL.Program} {method : Nat} (fuel : Nat)
    (memory : Memory) (input : Reference) (count : BitVec 32) (output : Reference) (actual : BitVec 256)
    (call : CallingConditions program memory [input] [output])
    (observed : (invoke program fuel method
      [.reference (.address input), .scalar (.i32 count), .reference (.address output)] memory).map
        (fun outcome => inputValue outcome.1 output) = .ok actual)
    (different : actual ≠ result direction (inputValue memory input) count) :
    (shiftOut direction program).Refuted program method := by
  cases ran : invoke program fuel method
      [.reference (.address input), .scalar (.i32 count), .reference (.address output)] memory with
  | error _ => simp [ran, Except.map] at observed
  | ok outcome =>
    simp only [ran, Except.map, Except.ok.injEq] at observed
    exact .of_return (input := ⟨input, count, output⟩) call ran
      fun ⟨_, _, _, post⟩ => different (observed ▸ inputValue_of_encoded_read post)

/-- A run returning other values refutes the operator contract. -/
theorem shiftValue_refuted {direction : Direction} {program : CIL.Program} {method : Nat} (fuel : Nat)
    (memory : Memory) (input : Reference) (count : BitVec 32) (actual : CIL.Value)
    (call : CallingConditions program memory [input] [])
    (observed : (invoke program fuel method [.reference (.address input), .scalar (.i32 count)] memory).map
      Prod.snd = .ok [.scalar actual])
    (different : actual ≠ .aggregate (numberBytes (result direction (inputValue memory input) count).toNat 32)) :
    (shiftValue direction program).Refuted program method := by
  cases ran : invoke program fuel method [.reference (.address input), .scalar (.i32 count)] memory with
  | error _ => simp [ran, Except.map] at observed
  | ok outcome =>
    obtain ⟨final, values⟩ := outcome
    simp only [ran, Except.map, Except.ok.injEq] at observed
    subst observed
    refine .of_return (input := ⟨input, count⟩) call ran fun ⟨_, value, returned, post⟩ => different ?_
    simp only [shiftValue, List.cons.injEq, Value.scalar.injEq, and_true] at returned post
    rw [returned, post]

/-- Both contracts read the program only through its static descriptors, so they follow the
    program to any profile that agrees on the flags it reads. -/
theorem shiftOut_reprofile {direction : Direction} {program : CIL.Program} {method : Nat}
    {q : CIL.FeatureProfile} (p : CIL.FeatureProfile) (uniform : ∀ body ∈ program, body.profile = p)
    (agreement : program.ProfileAgreement p q) (holds : (shiftOut direction program).Holds program method) :
    (shiftOut direction (CIL.reprofile program q)).Holds (CIL.reprofile program q) method := by
  have same : shiftOut direction (CIL.reprofile program q) = shiftOut direction program := by
    simp only [shiftOut, CallingConditions, programStaticDescriptors_reprofile]
  rw [same]
  exact holds.reprofile p uniform agreement

theorem shiftValue_reprofile {direction : Direction} {program : CIL.Program} {method : Nat}
    {q : CIL.FeatureProfile} (p : CIL.FeatureProfile) (uniform : ∀ body ∈ program, body.profile = p)
    (agreement : program.ProfileAgreement p q) (holds : (shiftValue direction program).Holds program method) :
    (shiftValue direction (CIL.reprofile program q)).Holds (CIL.reprofile program q) method := by
  have same : shiftValue direction (CIL.reprofile program q) = shiftValue direction program := by
    simp only [shiftValue, CallingConditions, programStaticDescriptors_reprofile]
  rw [same]
  exact holds.reprofile p uniform agreement

end UInt256Model.Safety

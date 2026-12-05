import UInt256.Safety.ScalarResultContract

/-! Lemmas shared by the vector UInt256 equality and ordering proofs. -/

namespace UInt256Proof.WideComparison
open CIL.Safety UInt256Model.Safety

/-- A readable 32-byte view denotes the number its bytes encode, the form vector loads produce. -/
theorem inputValue_byteNumber (memory : Memory) (reference : Reference) :
    inputValue memory reference =
      BitVec.ofNat 256 (CIL.Safety.byteNumber ((⟨reference, 32⟩ : ArgumentView).bytes memory)) := by
  simp only [inputValue, UInt256Model.byteValue, ArgumentView.bytes]
  rw [byteNumber_snapshot (fun offset => (memory.cells reference.allocation offset).bits) reference.offset 32]

/-- Two xor differences or-ed to zero means both pairs are equal. -/
theorem xor_or_xor_eq_zero {n : Nat} (x y z w : BitVec n) : x ^^^ y ||| z ^^^ w = 0 ↔ x = y ∧ z = w := by
  constructor
  · intro h
    have bit : ∀ i, (x.getLsbD i ^^ y.getLsbD i || z.getLsbD i ^^ w.getLsbD i) = false := fun i => by
      simpa using congrArg (fun v => v.getLsbD i) h
    constructor <;> refine BitVec.eq_of_getLsbD_eq fun i _ => ?_ <;> have := bit i <;>
      revert this <;> cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;>
      cases w.getLsbD i <;> decide
  · rintro ⟨rfl, rfl⟩
    simp

/-- A 32-byte number splits into the two 16-byte halves vector loads read. -/
theorem halves (c : List (BitVec 8)) (sized : c.length = 32) :
    CIL.Safety.byteNumber c = CIL.Safety.byteNumber (c.take 16) + 2 ^ 128 * CIL.Safety.byteNumber ((c.drop 16).take 16) ∧
      CIL.Safety.byteNumber (c.take 16) < 2 ^ 128 ∧ CIL.Safety.byteNumber ((c.drop 16).take 16) < 2 ^ 128 := by
  have low := CIL.Safety.byteNumber_lt (c.take 16)
  have high := CIL.Safety.byteNumber_lt ((c.drop 16).take 16)
  rw [List.take_of_length_le (by simp [sized] : (c.drop 16).length ≤ 16)] at high ⊢
  have split := CIL.Safety.byteNumber_append (c.take 16) (c.drop 16)
  rw [List.take_append_drop] at split
  simp only [List.length_take, List.length_drop, sized] at low high split
  exact ⟨split, low, high⟩

/-- The 128-bit xor/or reduction of the halves is zero exactly when the 256-bit numbers agree. -/
theorem halves_eq (a b : List (BitVec 8)) (la : a.length = 32) (lb : b.length = 32) :
    (BitVec.ofNat 128 (CIL.Safety.byteNumber (a.take 16)) ^^^ BitVec.ofNat 128 (CIL.Safety.byteNumber (b.take 16)) |||
        BitVec.ofNat 128 (CIL.Safety.byteNumber ((a.drop 16).take 16)) ^^^
          BitVec.ofNat 128 (CIL.Safety.byteNumber ((b.drop 16).take 16)) = 0) ↔
      BitVec.ofNat 256 (CIL.Safety.byteNumber a) = BitVec.ofNat 256 (CIL.Safety.byteNumber b) := by
  obtain ⟨ea, a0, a1⟩ := halves a la
  obtain ⟨eb, b0, b1⟩ := halves b lb
  rw [xor_or_xor_eq_zero, ea, eb]
  simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat]
  omega

/-- The same reduction with the high halves or-ed first. -/
theorem halves_eq' (a b : List (BitVec 8)) (la : a.length = 32) (lb : b.length = 32) :
    (BitVec.ofNat 128 (CIL.Safety.byteNumber ((a.drop 16).take 16)) ^^^
          BitVec.ofNat 128 (CIL.Safety.byteNumber ((b.drop 16).take 16)) |||
        BitVec.ofNat 128 (CIL.Safety.byteNumber (a.take 16)) ^^^ BitVec.ofNat 128 (CIL.Safety.byteNumber (b.take 16)) = 0) ↔
      BitVec.ofNat 256 (CIL.Safety.byteNumber a) = BitVec.ofNat 256 (CIL.Safety.byteNumber b) := by
  rw [BitVec.or_comm]
  exact halves_eq a b la lb

/-- A zero xor difference means the operands are equal. -/
theorem xor_eq_zero {n : Nat} (x y : BitVec n) : x ^^^ y = 0 ↔ x = y := BitVec.xor_eq_zero_iff

end UInt256Proof.WideComparison

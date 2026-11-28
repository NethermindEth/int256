import CIL
import UInt256.Safety.BinaryMethodContract

/-! Bitwise method contracts beyond `wrappingBinary`, with the byte and store lemmas their
    compiled-method proofs use. -/

namespace UInt256Model.Safety
open CIL.Safety

/-- A readable 32-byte view denotes the number its bytes encode. -/
theorem inputValue_bytes (memory : Memory) (reference : Reference) :
    inputValue memory reference =
      BitVec.ofNat 256 (CIL.Safety.byteNumber ((⟨reference, 32⟩ : ArgumentView).bytes memory)) := by
  simp only [inputValue, UInt256Model.byteValue, ArgumentView.bytes]
  rw [byteNumber_snapshot (fun offset => (memory.cells reference.allocation offset).bits) reference.offset 32]

theorem snapshotValue_known (width : Nat) (bytes : List (BitVec 8)) :
    snapshotValue (.aggregate width) (bytes.map fun b => (b, true)) = .aggregate bytes := by
  simp [snapshotValue, List.all_map, Function.comp_def]

theorem map_known (bytes : List (BitVec 8)) : bytes.map (Prod.fst ∘ fun b => (b, true)) = bytes := by
  simp [Function.comp_def]

/-- A 32-byte store into a writable output changes only that output and reads back. -/
theorem store_output {memory : Memory} {output : Reference} {bytes : List (BitVec 8)}
    (length : bytes.length = 32) (writable : access memory output 32 1 true = .ok ()) :
    ∃ stored, write memory output bytes 1 = .ok stored ∧ Confined [(output, 32)] memory stored ∧
      read stored output 32 1 = .ok bytes := by
  obtain ⟨stored, written⟩ := write_succeeds (bytes := bytes) (r := output) (alignment := 1) (by rwa [length])
  have readback := write_readback _ _ _ _ _ written
  rw [length] at readback
  exact ⟨stored, written, Confined.write written (by simp [length]), readback⟩

/-- A caller operand below the watermark of kept memory denotes the same value. -/
theorem inputValue_below {before after : Memory} {watermark : Nat} (kept : MemoryBelow watermark before after)
    (reference : Reference) (old : reference.allocation < watermark) :
    inputValue after reference = inputValue before reference := by
  rw [inputValue_bytes, inputValue_bytes, ArgumentView.bytes_below kept ⟨reference, 32⟩ old]

/-- A 32-byte local holding the encoding of a word denotes that word. -/
theorem localNumber_numberBytes (value : BitVec 256) :
    localNumber (.aggregate 32) (.aggregate (numberBytes value.toNat 32)) = .ok value.toNat := by
  have small : value.toNat < 256 ^ 32 := by simpa using value.isLt
  simp [localNumber, CIL.Value.hasUnspecified, numberBytes_length, byteNumber_numberBytes, Nat.mod_eq_of_lt small]
  rfl

theorem words_not (a0 a1 a2 a3 : BitVec 64) :
    ~~~words a0 a1 a2 a3 = words (~~~a0) (~~~a1) (~~~a2) (~~~a3) := by
  simp only [words]; rw [BitVec.not_append, BitVec.not_append, BitVec.not_append]

/-- The operand and output references of a unary UInt256 method. -/
structure UnaryInput where
  input : Reference
  output : Reference

/-- `WrappingUnaryContract` as a LeanCIL contract: from `CallingConditions` (overlap allowed) the
    method returns, writes only the output, which reads back `operation` of the initial operand. -/
def wrappingUnary (operation : BitVec 256 → BitVec 256) (program : CIL.Program) :
    MethodContract UnaryInput Unit where
  args input := [.reference (.address input.input), .reference (.address input.output)]
  results _ := []
  pre input memory := CallingConditions program memory [input.input] [input.output]
  footprint input := [(input.output, 32)]
  post input initial final _ := read final input.output 32 1 =
    .ok (numberBytes (operation (inputValue initial input.input)).toNat 32)

/-- A run whose output denotes another value refutes the contract. -/
theorem wrappingUnary_refuted {operation : BitVec 256 → BitVec 256} {program : CIL.Program}
    {method : Nat} (fuel : Nat) (memory : Memory) (input output : Reference) (actual : BitVec 256)
    (call : CallingConditions program memory [input] [output])
    (observed : (invoke program fuel method [.reference (.address input), .reference (.address output)] memory).map
      (fun outcome => inputValue outcome.1 output) = .ok actual)
    (different : actual ≠ operation (inputValue memory input)) :
    (wrappingUnary operation program).Refuted program method := by
  cases ran : invoke program fuel method [.reference (.address input), .reference (.address output)] memory with
  | error _ => simp [ran, Except.map] at observed
  | ok outcome =>
    simp only [ran, Except.map, Except.ok.injEq] at observed
    exact .of_return (input := ⟨input, output⟩) call ran
      fun ⟨_, _, _, post⟩ => different (observed ▸ inputValue_of_encoded_read post)

/-- The contract reads the program only through its static descriptors. -/
theorem wrappingUnary_reprofile {operation : BitVec 256 → BitVec 256} {program : CIL.Program}
    {method : Nat} {q : CIL.FeatureProfile} (p : CIL.FeatureProfile) (uniform : ∀ body ∈ program, body.profile = p)
    (agreement : program.ProfileAgreement p q) (holds : (wrappingUnary operation program).Holds program method) :
    (wrappingUnary operation (CIL.reprofile program q)).Holds (CIL.reprofile program q) method := by
  have same : wrappingUnary operation (CIL.reprofile program q) = wrappingUnary operation program := by
    simp only [wrappingUnary, CallingConditions, programStaticDescriptors_reprofile]
  rw [same]
  exact holds.reprofile p uniform agreement

/-- The operand references of a binary UInt256 operator. -/
structure OperandPair where
  left : Reference
  right : Reference

/-- `AggregateReturn.BinaryContract` as a LeanCIL contract: from `CallingConditions` (operands may
    overlap) the operator returns the bytes of `operation` of the initial operands and changes no
    caller memory. -/
def returningBinary (operation : BitVec 256 → BitVec 256 → BitVec 256) (program : CIL.Program) :
    MethodContract OperandPair (BitVec 256) where
  args input := [.reference (.address input.left), .reference (.address input.right)]
  results value := [.scalar (.aggregate (numberBytes value.toNat 32))]
  pre input memory := CallingConditions program memory [input.left, input.right] []
  footprint _ := []
  post input initial _ value := value = operation (inputValue initial input.left) (inputValue initial input.right)

/-- A run returning other bytes refutes the contract. -/
theorem returningBinary_refuted {operation : BitVec 256 → BitVec 256 → BitVec 256} {program : CIL.Program}
    {method : Nat} (fuel : Nat) (memory : Memory) (left right : Reference) (actual : List (BitVec 8))
    (call : CallingConditions program memory [left, right] [])
    (observed : (invoke program fuel method [.reference (.address left), .reference (.address right)] memory).map
      (fun outcome => outcome.2) = .ok [.scalar (.aggregate actual)])
    (different : actual ≠ numberBytes (operation (inputValue memory left) (inputValue memory right)).toNat 32) :
    (returningBinary operation program).Refuted program method := by
  cases ran : invoke program fuel method [.reference (.address left), .reference (.address right)] memory with
  | error _ => simp [ran, Except.map] at observed
  | ok outcome =>
    simp only [ran, Except.map, Except.ok.injEq] at observed
    obtain ⟨final, values⟩ := outcome
    subst observed
    refine .of_return (input := ⟨left, right⟩) call ran fun ⟨_, value, encoded, post⟩ => different ?_
    simp only [returningBinary, List.cons.injEq, Value.scalar.injEq, CIL.Value.aggregate.injEq, and_true] at encoded post
    rw [encoded, post]

/-- The contract reads the program only through its static descriptors. -/
theorem returningBinary_reprofile {operation : BitVec 256 → BitVec 256 → BitVec 256} {program : CIL.Program}
    {method : Nat} {q : CIL.FeatureProfile} (p : CIL.FeatureProfile) (uniform : ∀ body ∈ program, body.profile = p)
    (agreement : program.ProfileAgreement p q) (holds : (returningBinary operation program).Holds program method) :
    (returningBinary operation (CIL.reprofile program q)).Holds (CIL.reprofile program q) method := by
  have same : returningBinary operation (CIL.reprofile program q) = returningBinary operation program := by
    simp only [returningBinary, CallingConditions, programStaticDescriptors_reprofile]
  rw [same]
  exact holds.reprofile p uniform agreement

/-- `AggregateReturn.UnaryContract` as a LeanCIL contract: the operator returns the bytes of
    `operation` of the initial operand and changes no caller memory. -/
def returningUnary (operation : BitVec 256 → BitVec 256) (program : CIL.Program) :
    MethodContract Reference (BitVec 256) where
  args input := [.reference (.address input)]
  results value := [.scalar (.aggregate (numberBytes value.toNat 32))]
  pre input memory := CallingConditions program memory [input] []
  footprint _ := []
  post input initial _ value := value = operation (inputValue initial input)

/-- A run returning other bytes refutes the contract. -/
theorem returningUnary_refuted {operation : BitVec 256 → BitVec 256} {program : CIL.Program}
    {method : Nat} (fuel : Nat) (memory : Memory) (input : Reference) (actual : List (BitVec 8))
    (call : CallingConditions program memory [input] [])
    (observed : (invoke program fuel method [.reference (.address input)] memory).map
      (fun outcome => outcome.2) = .ok [.scalar (.aggregate actual)])
    (different : actual ≠ numberBytes (operation (inputValue memory input)).toNat 32) :
    (returningUnary operation program).Refuted program method := by
  cases ran : invoke program fuel method [.reference (.address input)] memory with
  | error _ => simp [ran, Except.map] at observed
  | ok outcome =>
    simp only [ran, Except.map, Except.ok.injEq] at observed
    obtain ⟨final, values⟩ := outcome
    subst observed
    refine .of_return (input := input) call ran fun ⟨_, value, encoded, post⟩ => different ?_
    simp only [returningUnary, List.cons.injEq, Value.scalar.injEq, CIL.Value.aggregate.injEq, and_true] at encoded post
    rw [encoded, post]

/-- The contract reads the program only through its static descriptors. -/
theorem returningUnary_reprofile {operation : BitVec 256 → BitVec 256} {program : CIL.Program}
    {method : Nat} {q : CIL.FeatureProfile} (p : CIL.FeatureProfile) (uniform : ∀ body ∈ program, body.profile = p)
    (agreement : program.ProfileAgreement p q) (holds : (returningUnary operation program).Holds program method) :
    (returningUnary operation (CIL.reprofile program q)).Holds (CIL.reprofile program q) method := by
  have same : returningUnary operation (CIL.reprofile program q) = returningUnary operation program := by
    simp only [returningUnary, CallingConditions, programStaticDescriptors_reprofile]
  rw [same]
  exact holds.reprofile p uniform agreement

end UInt256Model.Safety

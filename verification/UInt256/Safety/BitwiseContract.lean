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

end UInt256Model.Safety

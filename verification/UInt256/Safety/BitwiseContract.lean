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

end UInt256Model.Safety

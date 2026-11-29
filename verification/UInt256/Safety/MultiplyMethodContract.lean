import CIL
import UInt256.Safety.BinaryMethodContract

/-! The byte refutation of `wrappingBinary` that the multiply rejected fixtures state. -/

namespace UInt256Model.Safety
open CIL.Safety

/-- A run whose output byte `byteIndex` differs from the product's refutes the contract. -/
theorem wrappingBinary_byte_refuted {operation : BitVec 256 → BitVec 256 → BitVec 256} {program : CIL.Program}
    {method : Nat} (fuel : Nat) (memory : Memory) (left right output : Reference) (byteIndex : Nat) (actual : BitVec 8)
    (call : CallingConditions program memory [left, right] [output])
    (observed : (invoke program fuel method (binaryArguments left right output) memory).map
      (fun outcome => (inputValue outcome.1 output).extractLsb' (8 * byteIndex) 8) = .ok actual)
    (different : actual ≠ (operation (inputValue memory left) (inputValue memory right)).extractLsb' (8 * byteIndex) 8) :
    (wrappingBinary operation program).Refuted program method := by
  cases ran : invoke program fuel method (binaryArguments left right output) memory with
  | error _ => simp [ran, Except.map] at observed
  | ok outcome =>
    simp only [ran, Except.map, Except.ok.injEq] at observed
    exact .of_return (input := ⟨left, right, output⟩) call ran fun ⟨_, _, _, post⟩ =>
      different (observed.symm.trans (congrArg (BitVec.extractLsb' (8 * byteIndex) 8) (inputValue_of_encoded_read post)))

end UInt256Model.Safety

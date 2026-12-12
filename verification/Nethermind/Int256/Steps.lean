import CIL.Safety.Memory

/-!
# Stepping facts for the Int256 proofs

An `Int256` is a struct whose one field is its `UInt256`, so every limb read goes through
`ldflda _value` at offset 0 first.
-/

namespace Nethermind.Int256.Steps

open CIL.Safety

/-- Offsetting a formed reference by zero leaves it unchanged. -/
theorem add_zero_of_form {memory : Memory} {reference : Reference} (formed : form memory reference = .ok reference) :
    add memory reference 1 0#64 = .ok reference := by
  have small : reference.offset < 2 ^ 64 := by
    unfold form at formed
    cases allocated : liveAllocation memory reference.allocation with
    | error _ => simp [allocated, Bind.bind, Except.bind] at formed
    | ok allocation =>
      simp only [allocated, Bind.bind, Except.bind] at formed
      split at formed
      · rename_i positioned
        simp only [validPosition, nativeLimit, Bool.and_eq_true] at positioned
        exact of_decide_eq_true positioned.1
      · cases formed
  have same : (BitVec.ofNat 64 reference.offset + BitVec.ofNat 64 1 * 0#64).toNat = reference.offset := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  simp only [add, formed, same, Bind.bind, Except.bind]

end Nethermind.Int256.Steps

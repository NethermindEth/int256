import CIL.Safety.WriteEffects
import UInt256.Safety.Calling

/-! Checked UInt256 output access retains overlapping calling views through writes. -/

namespace UInt256Model.Safety

open CIL.Safety

/-- The allocation and the API output footprint are separate. -/
def OutsideOutput (output : Reference) (id offset : Nat) : Prop :=
  id ≠ output.allocation ∨ offset < output.offset ∨ output.offset + 32 ≤ offset

/-- A checked write preserves input readability and output authority, even
    with overlap. It may change input values; no initial-value equality follows. -/
theorem CallingConditions.after_write {program : CIL.Program}
    {memory result : CIL.Safety.Memory} {inputs outputs : List Reference}
    {reference : Reference} {bytes : List (BitVec 8)} {alignment : Nat}
    (call : CallingConditions program memory inputs outputs)
    (written : write memory reference bytes alignment = .ok result) :
    CallingConditions program result inputs outputs :=
  ⟨call.1.after_write written, write_preserves_static_world _ _ _ _ _ _ call.2 written⟩

theorem CallingConditions.output_limb_address {program : CIL.Program}
    {memory : CIL.Safety.Memory} {inputs outputs : List Reference}
    (call : CallingConditions program memory inputs outputs) {output : Reference}
    (member : output ∈ outputs) (index : Fin 4) :
    add memory output 1 (BitVec.ofNat 64 (8 * index.val)) =
      .ok { output with offset := output.offset + 8 * index.val } := by
  obtain ⟨allocation, ready⟩ := access_requirements
    (call.1.writable (wordView output) (List.mem_map.mpr ⟨output, member, rfl⟩))
  dsimp only [wordView] at ready
  simpa only [Nat.one_mul] using
    ready.add_slice call.1.1 1 (8 * index.val) 8 (by decide) (by omega)

theorem CallingConditions.output_limb_formed {program : CIL.Program}
    {memory : CIL.Safety.Memory} {inputs outputs : List Reference}
    (call : CallingConditions program memory inputs outputs) {output : Reference}
    (member : output ∈ outputs) (index : Fin 4) :
    form memory { output with offset := output.offset + 8 * index.val } =
      .ok { output with offset := output.offset + 8 * index.val } := by
  obtain ⟨allocation, ready⟩ := access_requirements
    (call.1.writable (wordView output) (List.mem_map.mpr ⟨output, member, rfl⟩))
  dsimp only [wordView] at ready
  exact access_reference_valid _ _ _ _ _
    (ready.slice call.1.1 (8 * index.val) 8 (by decide) (by omega)).access

theorem CallingConditions.write_output_slice {program : CIL.Program}
    {memory : CIL.Safety.Memory} {inputs outputs : List Reference}
    (call : CallingConditions program memory inputs outputs) {output : Reference}
    (member : output ∈ outputs) (start : Nat) (bytes : List (BitVec 8))
    (nonempty : 0 < bytes.length) (within : start + bytes.length ≤ 32) :
    ∃ result,
      write memory { output with offset := output.offset + start } bytes 1 = .ok result ∧
      CallingConditions program result inputs outputs ∧
      (∀ id offset, OutsideOutput output id offset → result.cells id offset = memory.cells id offset) ∧
      read result { output with offset := output.offset + start } bytes.length 1 = .ok bytes := by
  obtain ⟨allocation, ready⟩ := access_requirements
    (call.1.writable (wordView output) (List.mem_map.mpr ⟨output, member, rfl⟩))
  dsimp only [wordView] at ready
  obtain ⟨result, written⟩ := write_succeeds (ready.slice call.1.1 start bytes.length nonempty within).access
  refine ⟨result, written, call.after_write written, ?_, write_readback _ _ _ _ _ written⟩
  intro id offset outside
  apply write_outside _ _ _ _ _ _ _ written
  dsimp only
  unfold OutsideOutput at outside
  omega

end UInt256Model.Safety

import Extracted
import CIL.Safety.LoopScaffold
import UInt256.Methods.Equality.WideEquality

namespace CompareFixture
open CIL.Safety UInt256Model.Safety

/-- The strict-less then strict-greater limb ladder is unsigned 256-bit less-than. -/
theorem method3_correctness : (readOnlyPair (fun a b => .i32 (if a.toNat < b.toNat then 1 else 0)) Extracted.program).Holds
    Extracted.program 3 := by
  wide_ladder

theorem method2_correctness : (readOnlyPair (fun a b => .i32 (if a.toNat < b.toNat then 1 else 0)) Extracted.program).Holds
    Extracted.program 2 := by
  wide_forward method3_correctness

bind_entry helperEntry (memory : Memory) (left right : Reference) (formed : memory.WellFormed) :=
  Extracted.method1 with [.reference (.address left), .reference (.address right)] from memory allocating formed

/-- The helper's vector locals are allocated and retired, so caller memory is unchanged. -/
theorem method1_correctness : (readOnlyPair (fun a b => .i32 (if b.toNat < a.toNat then 1 else 0)) Extracted.program).Holds
    Extracted.program 1 := by
  intro input memory ⟨valid, world⟩
  obtain ⟨h0, h1, h2, entered, enter⟩ := helperEntry.checked memory input.left input.right valid.wellFormed
  have fl : form memory input.left = .ok input.left := valid.input_formed (wordView input.left) (by simp)
  have fr : form memory input.right = .ok input.right := valid.input_formed (wordView input.right) (by simp)
  apply WP.enter (by rfl)
    (by simp [checkedValue, formValue, checkedAt, Except.mapError, fl, fr, Bind.bind, Except.bind, Pure.pure, Except.pure])
    enter.setup
  cil_contract_steps [method2_correctness, helperEntry.frame] with middle value called
  have below := enterFrame_preserves_caller_memory _ _ _ _ _ enter.setup
  refine ⟨Confined.frame_round_trip enter.setup
    (called.framed.nil_memoryBelow.weaken (enterFrame_fresh _ _ _ _ _ enter.setup).1.1) called.framed.grows, _, rfl, ?_⟩
  show _ = _
  have l : inputValue entered input.left = inputValue memory input.left :=
    inputValue_below below (valid.input_bound (input := wordView input.left) (by simp))
  have r : inputValue entered input.right = inputValue memory input.right :=
    inputValue_below below (valid.input_bound (input := wordView input.right) (by simp))
  simp only [l, r]
  all_goals
    generalize inputValue memory input.left = a at *
    generalize inputValue memory input.right = b at *
    try simp only [extend_flag, extend_flag', flag_eq_zero, CIL.Value.i32.injEq, Nat.not_lt, ↓reduceIte]
    all_goals ((repeat' split) <;> first | rfl | (exfalso; omega))

/-- The production contract holds for the alternative ladder: unsigned less-than, finite return, caller memory unchanged. -/
theorem correct : (readOnlyPair (fun a b => .i32 (if a.toNat < b.toNat then 1 else 0)) Extracted.program).Holds
    Extracted.program 0 := by
  wide_forward method1_correctness

end CompareFixture

import CIL
import UInt256.Methods.Subtract.VectorMethodSteps
import UInt256.Methods.Add.Vector256Math

/-! The vector `Add`/`AddOverflow` against `wrappingBinary`/`reportingBinary`: `PrepareAdd` stores the
    speculative sum and its masks into five caller homes, `FinishAdd` resolves full-lane cascades through
    `BroadcastLookup`. Hygiene is off in the tactics so they see the names a proof binds (`prepareEntry`,
    `finishEntry`, `entry`, `prepare_holds`, `finish_holds`, `lookup_holds`). -/

namespace UInt256Proof.AddVector
open CIL.Vector CIL.Safety UInt256Model.Safety UInt256Proof.Add.Safety UInt256Proof.Add.Vector256

/-- `PrepareAdd`'s operands, its `res` output and its four vector outputs. -/
structure PrepareInput where
  left : Reference
  right : Reference
  output : Reference
  result : Reference
  mask : Reference
  incoming : Reference
  full : Reference

/-- From readable operands and five writable, pairwise separate outputs, `PrepareAdd` writes only those
    outputs: the lane sums, their carry mask, the incoming carries, the speculative sum and the full lanes. -/
def prepareContract : MethodContract PrepareInput Unit where
  args i := [.reference (.address i.left), .reference (.address i.right), .reference (.address i.output),
    .reference (.address i.result), .reference (.address i.mask), .reference (.address i.incoming),
    .reference (.address i.full)]
  results _ := []
  pre i m := ValidCall m [⟨i.left, 32⟩, ⟨i.right, 32⟩]
      [⟨i.output, 32⟩, ⟨i.result, 32⟩, ⟨i.mask, 32⟩, ⟨i.incoming, 32⟩, ⟨i.full, 32⟩] ∧
    [i.output.allocation, i.result.allocation, i.mask.allocation, i.incoming.allocation, i.full.allocation].Pairwise
      (· ≠ ·)
  footprint i := [(i.result, 32), (i.mask, 32), (i.incoming, 32), (i.full, 32), (i.output, 32)]
  post i initial final _ :=
    let sum := zip256 (· + ·) (inputValue initial i.left) (inputValue initial i.right)
    let carry := incomingCarry (generatedCarry (inputValue initial i.left) (inputValue initial i.right))
    read final i.output 32 1 = .ok (numberBytes (zip256 (· - ·) sum carry).toNat 32) ∧
    read final i.result 32 1 = .ok (numberBytes sum.toNat 32) ∧
    read final i.mask 32 1 =
      .ok (numberBytes (generatedCarry (inputValue initial i.left) (inputValue initial i.right)).toNat 32) ∧
    read final i.incoming 32 1 = .ok (numberBytes carry.toNat 32) ∧
    read final i.full 32 1 = .ok (numberBytes (propagationMask sum).toNat 32)

/-- `FinishAdd`'s by-value lane sums, carry mask and full lanes, and its `res` output. -/
structure FinishInput where
  result : BitVec 256
  mask : BitVec 256
  full : BitVec 256
  output : Reference

/-- `FinishAdd` adds the table row its masks select to the lane sums, writes only `res`, and returns bit 4 of
    the rippled carries. -/
def finishContract (program : CIL.Program) : MethodContract FinishInput (BitVec 32) where
  args i := [.scalar (.v256 i.result), .scalar (.v256 i.mask), .scalar (.v256 i.full), .reference (.address i.output)]
  results v := [.scalar (.i32 v)]
  pre i m := ValidCall m [] [⟨i.output, 32⟩] ∧ StaticWorldValid (programStaticDescriptors program) m
  footprint i := [(i.output, 32)]
  post i _ final v := v = (if 0 < moveMask64 i.full + 2 * moveMask64 i.mask &&& 16 then 1 else 0) ∧
    read final i.output 32 1 = .ok (numberBytes (zip256 (· + ·) i.result
      (UInt256Proof.SIMD.cascadeVector (UInt256Proof.SIMD.cascadeIndex (moveMask64 i.mask) (moveMask64 i.full)))).toNat 32)

theorem read_apart {before after : Memory} {r t : Reference} {bytes v : List (BitVec 8)} {alignment : Nat}
    (h : read before r 32 1 = .ok v) (written : write before t bytes alignment = .ok after)
    (apart : r.allocation ≠ t.allocation) : read after r 32 1 = .ok v :=
  write_preserves_disjoint_read written h (Or.inl apart)

/-- `align_carry` with the zero vector as the extraction spells it. -/
theorem align_carry' (mask : BitVec 256) : alignRight64 mask 0 3 = incomingCarry mask :=
  align_carry mask

/-- The incoming carries as a permute masked by a constant lane vector instead of a zero blend. -/
theorem masked_carry (mask : BitVec 256) :
    permute4x64 mask (BitVec.ofNat 8 144) &&&
      pack256 (BitVec.ofNat 64 0) (BitVec.ofNat 64 18446744073709551615)
        (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 18446744073709551615) = incomingCarry mask := by
  rw [UInt256Proof.Subtract.Vector256.permute_incoming, ← pack256_lanes mask, incomingCarry_packed,
    UInt256Proof.Subtract.Vector256.incoming_packed]

set_option hygiene false in
/-- `PrepareAdd` against `prepareContract`; `carry` rewrites the profile's mask and incoming forms to
    `generatedCarry` and `incomingCarry`. -/
macro "add_prepare" " [" carry:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  rintro ⟨left, right, output, result, mask, incoming, full⟩ memory ⟨valid, distinct⟩
  simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    List.Pairwise.nil, and_true] at distinct
  obtain ⟨⟨oR, oM, oI, oF⟩, ⟨rM, rI, rF⟩, ⟨mI, mF⟩, iF⟩ := distinct
  have enter := prepareEntry.checked memory left right output result mask incoming full valid.wellFormed
  repeat obtain ⟨_, enter⟩ : ∃ _, _ := enter
  have frame := enter.frame [(result, 32), (mask, 32), (incoming, 32), (full, 32), (output, 32)]
  have outputOld : output.allocation < memory.nextIdentity := valid.output_bound (output := ⟨output, 32⟩) (by simp)
  have maskOld : mask.allocation < memory.nextIdentity := valid.output_bound (output := ⟨mask, 32⟩) (by simp)
  have incomingOld : incoming.allocation < memory.nextIdentity :=
    valid.output_bound (output := ⟨incoming, 32⟩) (by simp)
  have fullOld : full.allocation < memory.nextIdentity := valid.output_bound (output := ⟨full, 32⟩) (by simp)
  cil_contract_steps (snapshots := frame.snapshots) [enter.setup]
  have lv : inputValue memory left = BitVec.ofNat 256 (byteNumber ((⟨left, 32⟩ : ArgumentView).bytes memory)) := rfl
  have rv : inputValue memory right = BitVec.ofNat 256 (byteNumber ((⟨right, 32⟩ : ArgumentView).bytes memory)) := rfl
  refine ⟨frameConfined, (), rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [lv, rv, propagationMask, $carry,*] at readback readback_1 readback_2 readback_3 readback_4 frameReadback ⊢
  · exact (frameLeaveBelow.read output outputOld 32 1).trans (read_apart readback_3 written_4 oF)
  · exact frameReadback
  · exact (frameLeaveBelow.read mask maskOld 32 1).trans (read_apart (read_apart (read_apart readback_1
      written_2 mI) written_3 (Ne.symm oM)) written_4 mF)
  · exact (frameLeaveBelow.read incoming incomingOld 32 1).trans (read_apart (read_apart readback_2
      written_3 (Ne.symm oI)) written_4 iF)
  · exact (frameLeaveBelow.read full fullOld 32 1).trans readback_4))

set_option hygiene false in
/-- `FinishAdd` against `finishContract`: the masks select a row of the `BroadcastLookup` table. -/
macro "add_finish" : tactic => `(tactic| (
  rintro ⟨result, mask, full, output⟩ memory ⟨valid, world⟩
  have enter := finishEntry.checked memory result mask full output valid.wellFormed
  repeat obtain ⟨_, enter⟩ : ∃ _, _ := enter
  have frame := enter.frame [(output, 32)]
  cil_contract_steps (snapshots := frame.snapshots) [enter.setup, lookup_holds, UInt256Proof.SubtractVector.table_row]
  exact ⟨frameConfined, _, rfl, rfl, frameReadback⟩))

set_option hygiene false in
/-- The entry up to its branch: `PrepareAdd` writes `res` and four private homes, whose readbacks the walk
    keeps. -/
macro "add_enter" : tactic => `(tactic| (
  rintro ⟨left, right, output⟩ memory ⟨valid, world⟩
  simp only [List.map, wordView] at valid
  obtain ⟨h0, h1, h2, h3, entered, enter⟩ := entry.checked memory left right output valid.wellFormed
  have frame := enter.frame [(output, 32)]
  have worldE := enter.staticWorld _ valid.wellFormed world
  cil_contract_steps (snapshots := frame.snapshots) [enter.setup, binaryArguments, prepare_holds]
  have validOut : ValidCall called_1 [] [⟨output, 32⟩] :=
    (⟨frame.wellFormed, fun _ member => by simp at member, fun o member =>
      (valid.after_enterFrame enter.setup).writable o (by simpa using member)⟩ :
      ValidCall entered [] [⟨output, 32⟩]).after_confined call_1.framed ‹called_1.WellFormed› (by simp)
  have preFin : (finishContract Extracted.program).pre
      ⟨zip256 (· + ·) (inputValue memory left) (inputValue memory right), generatedCarry (inputValue memory left) (inputValue memory right), propagationMask (zip256 (· + ·) (inputValue memory left) (inputValue memory right)), output⟩
      called_1 :=
    ⟨validOut, ‹StaticWorldValid _ called_1›⟩))

set_option hygiene false in
/-- The cascade path: `FinishAdd`'s output and returned flag, with its inputs restated in lane-vector form. -/
macro "add_finished" : tactic => `(tactic| (
  cil_contract_steps (snapshots := ‹LocalSnapshots called_1 _ _›) [finish_holds, preFin]
  rw [cascade_sum_value] at frameReadback))

set_option hygiene false in
/-- `Add`: the speculative sum stands unless a carry enters a full middle lane, else `FinishAdd` rewrites it. -/
macro "add_wrapping" : tactic => `(tactic| (
  add_enter
  split
  next guard =>
    add_finished
    exact ⟨frameConfined, (), rfl, frameReadback⟩
  next guard =>
    cil_contract_steps (snapshots := ‹LocalSnapshots called_1 _ _›) []
    have fast : parentPropagationBits (propagationMask (zip256 (· + ·) (inputValue memory left) (inputValue memory right)))
        (incomingCarry (generatedCarry (inputValue memory left) (inputValue memory right))) = BitVec.ofNat 32 0 := Classical.not_not.mp guard
    refine ⟨frameConfined, (), rfl, frameReadback.trans ?_⟩
    rw [fast_sum_value _ _ fast]))

set_option hygiene false in
/-- `AddOverflow`: with no carry into a full lane the top carry mask lane is the flag, else `FinishAdd`'s. -/
macro "add_reporting" : tactic => `(tactic| (
  add_enter
  split
  next guard =>
    cil_contract_steps (snapshots := ‹LocalSnapshots called_1 _ _›) []
    refine ⟨frameConfined, _, rfl, ?_, frameReadback.trans ?_⟩
    · exact (fast_flag_value _ _ guard).trans (by simp only [decide_eq_true_eq])
    · rw [fast_sum_value _ _ (parent_of_full _ _ guard)]
  next guard =>
    add_finished
    have cascaded := cascade_flag_value (inputValue memory left) (inputValue memory right)
    simp only [gt_iff_lt] at cascaded
    refine ⟨frameConfined, _, rfl, ?_, frameReadback⟩
    rw [cascaded]
    simp only [decide_eq_true_eq]))

end UInt256Proof.AddVector

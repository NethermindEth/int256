import CIL
import UInt256.Methods.Subtract.VectorMethodSteps
import UInt256.Methods.Add.Vector256Math

/-! The vector `Add`/`AddOverflow` against `wrappingBinary`/`reportingBinary`: `PrepareAdd` stores the
    speculative sum and its masks into five caller homes, `FinishAdd` resolves full-lane cascades through
    `BroadcastLookup`. Hygiene is off in the tactics so they see the names a proof binds (`prepareEntry`,
    `finishEntry`, `entry`, `prepare_holds`, `finish_holds`, `lookup_holds`, `lookupSite`). -/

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

theorem readback32 {m : Memory} {r : Reference} {n : Nat}
    (h : read m r (numberBytes n 32).length 1 = .ok (numberBytes n 32)) : read m r 32 1 = .ok (numberBytes n 32) := by
  simpa only [numberBytes_length] using h

theorem read_apart {before after : Memory} {r t : Reference} {bytes v : List (BitVec 8)} {alignment : Nat}
    (h : read before r 32 1 = .ok v) (written : write before t bytes alignment = .ok after)
    (apart : r.allocation ≠ t.allocation) : read after r 32 1 = .ok v :=
  write_preserves_disjoint_read written h (Or.inl apart)

theorem load_vector {m : Memory} {r : Reference} {x : BitVec 256}
    (h : read m r 32 1 = .ok (numberBytes x.toNat 32)) : loadValue m (.address r) 32 = .ok (.v256 x) := by
  have loaded := loadValue_of_read (width := 32) (by decide) h
  rw [byteNumber_numberBytes, Nat.mod_eq_of_lt (by simpa using x.isLt)] at loaded
  simpa [numericOfWidth] using loaded

/-- Reloading an output just written yields the stored vector, not its decoded bytes. -/
theorem load_readback {m : Memory} {r : Reference} {x : BitVec 256}
    (h : read m r (numberBytes x.toNat 32).length 1 = .ok (numberBytes x.toNat 32)) :
    loadValue m (.address r) 32 = .ok (.v256 x) :=
  load_vector (readback32 h)

/-- A write to caller storage below `lower` keeps every local snapshot of homes at or above it. -/
theorem snapshots_after_old_write {before after : Memory} {lower : Nat} {kinds : List CIL.LocalKind}
    {slots : List LocalSlot} {known : Nat → Option CIL.Value} {target : Reference} {bytes : List (BitVec 8)}
    {alignment : Nat} (snapshots : LocalSnapshots before slots known) (homes : WritableHomes before lower kinds slots)
    (written : write before target bytes alignment = .ok after) (old : target.allocation < lower) :
    LocalSnapshots after slots known :=
  snapshots.after_write_apart written fun index _ kind home _ slot =>
    Or.inl (Nat.ne_of_gt (Nat.lt_of_lt_of_le old (homes.home_bound index kind home slot)))

theorem value_kept {watermark : Nat} {before after : Memory} (below : MemoryBelow watermark before after)
    {reference : Reference} (old : reference.allocation < watermark) :
    inputValue after reference = inputValue before reference := by
  unfold inputValue
  simp only [below.cells _ old]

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
/-- `PrepareAdd` against `prepareContract`: each reread of an output it just wrote resumes the walk with that
    readback; `carry` rewrites the profile's mask and incoming forms to `generatedCarry` and `incomingCarry`. -/
macro "add_prepare" " [" carry:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  rintro ⟨left, right, output, result, mask, incoming, full⟩ memory ⟨valid, distinct⟩
  simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    List.Pairwise.nil, and_true] at distinct
  obtain ⟨⟨oR, oM, oI, oF⟩, ⟨rM, rI, rF⟩, ⟨mI, mF⟩, iF⟩ := distinct
  have enter := prepareEntry.checked memory left right output result mask incoming full valid.wellFormed
  repeat obtain ⟨_, enter⟩ : ∃ _, _ := enter
  have frame := enter.frame [(result, 32), (mask, 32), (incoming, 32), (full, 32), (output, 32)]
  have homes := frame.homes
  have formed := frame.wellFormed
  have outputOld : output.allocation < memory.nextIdentity := valid.output_bound (output := ⟨output, 32⟩) (by simp)
  have resultOld : result.allocation < memory.nextIdentity := valid.output_bound (output := ⟨result, 32⟩) (by simp)
  have maskOld : mask.allocation < memory.nextIdentity := valid.output_bound (output := ⟨mask, 32⟩) (by simp)
  have incomingOld : incoming.allocation < memory.nextIdentity :=
    valid.output_bound (output := ⟨incoming, 32⟩) (by simp)
  have fullOld : full.allocation < memory.nextIdentity := valid.output_bound (output := ⟨full, 32⟩) (by simp)
  have leftOld : left.allocation < memory.nextIdentity := valid.input_bound (input := ⟨left, 32⟩) (by simp)
  have rightOld : right.allocation < memory.nextIdentity := valid.input_bound (input := ⟨right, 32⟩) (by simp)
  have validIn := valid.after_enterFrame enter.setup
  have leftIn := (enter.entryMemory.kept.read left leftOld 32 1).trans (valid.input_snapshot ⟨left, 32⟩ (by simp))
  have rightIn := (enter.entryMemory.kept.read right rightOld 32 1).trans (valid.input_snapshot ⟨right, 32⟩ (by simp))
  cil_contract_steps (snapshots := frame.snapshots) [enter.setup, validIn, leftIn, rightIn, leftOld, rightOld,
    read_reference_valid _ _ _ _ _ leftIn, read_reference_valid _ _ _ _ _ rightIn, load_readback, valid.wellFormed]
  -- The carry mask rereads the stored sum.
  have homes1 := ‹WritableHomes storedLocal_1 _ _ _›
  have snap1 := snapshots_after_old_write localSnapshots_1 homes1 written resultOld
  cil_contract_steps (snapshots := snap1) [load_readback readback, homes1.after_write written, storedCall,
    valid.wellFormed]
  -- The incoming carries reread the mask.
  have homes2 := homes1.after_write written
  have snap2 := snapshots_after_old_write snap1 homes2 written_1 maskOld
  cil_contract_steps (snapshots := snap2) [load_readback readback_1, homes2.after_write written_1, valid.wellFormed]
  -- The speculative sum rereads the sum and the incoming carries.
  have homes3 := homes2.after_write written_1
  have snap3 := snapshots_after_old_write snap2 homes3 written_2 incomingOld
  cil_contract_steps (snapshots := snap3)
    [load_vector (read_apart (read_apart (readback32 readback) written_1 rM) written_2 rI),
      load_readback readback_2, homes3.after_write written_2, valid.wellFormed]
  -- The full lanes reread the sum.
  have homes4 := homes3.after_write written_2
  cil_contract_steps (snapshots := snapshots_after_old_write snap3 homes4 written_3 outputOld)
    [load_vector (read_apart (read_apart (read_apart (readback32 readback) written_1 rM) written_2 rI)
        written_3 (Ne.symm oR)),
      homes4.after_write written_3, valid.wellFormed]
  have owned := fun id member => ((enterFrame_fresh _ _ _ _ _ enter.setup).2 id member).1
  have grownE := enter.entryMemory.grown
  have kept := enter.entryMemory.kept.trans (localBelow.trans localBelow_1)
  have framed := (((((Confined.ofMemoryBelow
      (footprint := [(result, 32), (mask, 32), (incoming, 32), (full, 32), (output, 32)]) kept (Nat.le_refl _)
      (by omega)).trans
    (Confined.write_within written ⟨_, by simp, rfl, by simp, by simp [numberBytes_length]⟩)).trans
    (Confined.write_within written_1 ⟨_, by simp, rfl, by simp, by simp [numberBytes_length]⟩)).trans
    (Confined.write_within written_2 ⟨_, by simp, rfl, by simp, by simp [numberBytes_length]⟩)).trans
    (Confined.write_within written_3 ⟨_, by simp, rfl, by simp, by simp [numberBytes_length]⟩)).trans
    (Confined.write_within written_4 ⟨_, by simp, rfl, by simp, by simp [numberBytes_length]⟩)
  have keep := leaveFrame_preserves_memory_below _ stored_4 _ owned
  have lv : inputValue memory left = BitVec.ofNat 256 (byteNumber ((⟨left, 32⟩ : ArgumentView).bytes memory)) := rfl
  have rv : inputValue memory right = BitVec.ofNat 256 (byteNumber ((⟨right, 32⟩ : ArgumentView).bytes memory)) := rfl
  refine ⟨framed.after_leaveFrame owned, (), rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [lv, rv, propagationMask, $carry,*] at readback_1 readback_2 readback_3 ⊢
  · exact (keep.read output outputOld 32 1).trans (read_apart (readback32 readback_3) written_4 oF)
  · exact (keep.read result resultOld 32 1).trans (read_apart (read_apart (read_apart (read_apart
      (readback32 readback) written_1 rM) written_2 rI) written_3 (Ne.symm oR)) written_4 rF)
  · exact (keep.read mask maskOld 32 1).trans (read_apart (read_apart (read_apart (readback32 readback_1)
      written_2 mI) written_3 (Ne.symm oM)) written_4 mF)
  · exact (keep.read incoming incomingOld 32 1).trans (read_apart (read_apart (readback32 readback_2)
      written_3 (Ne.symm oI)) written_4 iF)
  · exact (keep.read full fullOld 32 1).trans (readback32 readback_4)))

set_option hygiene false in
/-- `FinishAdd` against `finishContract`: the masks select a row of the `BroadcastLookup` table. -/
macro "add_finish" : tactic => `(tactic| (
  rintro ⟨result, mask, full, output⟩ memory ⟨valid, world⟩
  have enter := finishEntry.checked memory result mask full output valid.wellFormed
  repeat obtain ⟨_, enter⟩ : ∃ _, _ := enter
  have frame := enter.frame [(output, 32)]
  have homes := frame.homes
  have formed := frame.wellFormed
  have outputOld : output.allocation < memory.nextIdentity := valid.output_bound (output := ⟨output, 32⟩) (by simp)
  have validIn := valid.after_enterFrame enter.setup
  have worldE := enterFrame_preserves_static_world _ _ _ _ _ _ valid.wellFormed world enter.setup
  have grownE := enter.entryMemory.grown
  cil_contract_steps (snapshots := frame.snapshots) [enter.setup, validIn, outputOld, valid.wellFormed]
  cil_contract_call lookup_holds () at lookupSite []
  case precondition => exact ⟨localFormed_4, worldE⟩
  intro final table call
  obtain ⟨finalFormed, finalWorld, tableRead⟩ := call.post
  have snap := LocalSnapshots.after_confined_below localSnapshots_4 homes localFormed_4 call.framed
    (by simp [UInt256Proof.SubtractVector.lookupContract])
  rename ValidCall storedLocal_4 _ _ => valid4
  have validF := valid4.after_confined call.framed finalFormed (by simp [UInt256Proof.SubtractVector.lookupContract])
  rename WritableHomes storedLocal_4 _ _ _ => homes4
  have homesF := homes4.after_confined call.framed localFormed_4
  cil_contract_steps (snapshots := snap) [validF, homesF, outputOld, tableRead, read_reference_valid _ _ _ _ _ tableRead,
    UInt256Proof.SubtractVector.table_row final table finalFormed tableRead]
  have owned := fun id member => ((enterFrame_fresh _ _ _ _ _ enter.setup).2 id member).1
  have kept : MemoryBelow memory.nextIdentity memory storedLocal_4 := enter.entryMemory.kept.trans
    (localBelow.trans (localBelow_1.trans (localBelow_2.trans (localBelow_3.trans localBelow_4))))
  have before := (Confined.ofMemoryBelow (footprint := [(output, 32)]) kept (Nat.le_refl _) (by omega)).trans
    (call.framed.widen (by simp [UInt256Proof.SubtractVector.lookupContract]))
  have framed := (before.then_below localBelow_5 localGrown_5).trans
    (Confined.write_within written ⟨_, List.mem_singleton_self _, rfl, by simp, by simp [numberBytes_length]⟩)
  refine ⟨framed.after_leaveFrame owned, _, rfl, rfl, ?_⟩
  exact ((leaveFrame_preserves_memory_below _ stored _ owned).read output outputOld 32 1).trans (readback32 readback)))

set_option hygiene false in
/-- The entry up to its branch: `PrepareAdd` writes `res` and four private homes, whose readbacks the walk
    keeps; `prepared` confines the call to `res`, `outRead` is its speculative sum. -/
macro "add_enter" : tactic => `(tactic| (
  rintro ⟨left, right, output⟩ memory ⟨valid, world⟩
  simp only [List.map, wordView] at valid
  obtain ⟨h0, h1, h2, h3, entered, enter⟩ := entry.checked memory left right output valid.wellFormed
  have frame := enter.frame [(output, 32)]
  have homes := frame.homes
  have formed := frame.wellFormed
  have outputOld : output.allocation < memory.nextIdentity := valid.output_bound (output := ⟨output, 32⟩) (by simp)
  have leftOld : left.allocation < memory.nextIdentity := valid.input_bound (input := ⟨left, 32⟩) (by simp)
  have rightOld : right.allocation < memory.nextIdentity := valid.input_bound (input := ⟨right, 32⟩) (by simp)
  have validIn := valid.after_enterFrame enter.setup
  have worldE := enterFrame_preserves_static_world _ _ _ _ _ _ valid.wellFormed world enter.setup
  have grownE := enter.entryMemory.grown
  have prePrep : prepareContract.pre ⟨left, right, output, h0, h1, h2, h3⟩ entered := by
    refine ⟨⟨formed, validIn.readable, ?_⟩, ?_⟩
    · intro o member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl
      · exact validIn.writable ⟨output, 32⟩ (by simp)
      · exact homes.writable_at (index := 0) rfl
      · exact homes.writable_at (index := 1) rfl
      · exact homes.writable_at (index := 2) rfl
      · exact homes.writable_at (index := 3) rfl
    · have young := fun k kind home slot =>
        Nat.ne_of_lt (Nat.lt_of_lt_of_le outputOld (homes.home_bound k kind home slot))
      simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        List.Pairwise.nil, and_true]
      exact ⟨⟨young 0 _ _ rfl, young 1 _ _ rfl, young 2 _ _ rfl, young 3 _ _ rfl⟩,
        ⟨homes.distinct 0 1 _ _ _ _ (by decide) rfl rfl, homes.distinct 0 2 _ _ _ _ (by decide) rfl rfl,
          homes.distinct 0 3 _ _ _ _ (by decide) rfl rfl⟩,
        ⟨homes.distinct 1 2 _ _ _ _ (by decide) rfl rfl, homes.distinct 1 3 _ _ _ _ (by decide) rfl rfl⟩,
        homes.distinct 2 3 _ _ _ _ (by decide) rfl rfl⟩
  cil_contract_steps (snapshots := frame.snapshots) [enter.setup, binaryArguments, validIn, outputOld,
    valid.wellFormed, prepare_holds, prePrep]
  have owned := fun id member => ((enterFrame_fresh _ _ _ _ _ enter.setup).2 id member).1
  have kept := enter.entryMemory.kept
  have leftKept := value_kept kept leftOld
  have rightKept := value_kept kept rightOld
  have young : ∀ entry ∈ [(h0, 32), (h1, 32), (h2, 32), (h3, 32)], memory.nextIdentity ≤ entry.1.allocation := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl)
    · exact homes.home_bound 0 _ _ rfl
    · exact homes.home_bound 1 _ _ rfl
    · exact homes.home_bound 2 _ _ rfl
    · exact homes.home_bound 3 _ _ rfl
  have prepared : Confined [(output, 32)] memory called_1 :=
    ((Confined.ofMemoryBelow (footprint := [(h0, 32), (h1, 32), (h2, 32), (h3, 32), (output, 32)]) kept
      (Nat.le_refl _) grownE).trans call_1.framed).forget_fresh (fresh := [(h0, 32), (h1, 32), (h2, 32), (h3, 32)])
      young
  obtain ⟨outRead, -, -, -, -⟩ := call_1.post
  have validOut : ValidCall called_1 [] [⟨output, 32⟩] :=
    (⟨formed, fun _ member => by simp at member, fun o member => validIn.writable o (by simpa using member)⟩ :
      ValidCall entered [] [⟨output, 32⟩]).after_confined call_1.framed ‹called_1.WellFormed› (by simp)
  have preFin : (finishContract Extracted.program).pre
      ⟨zip256 (· + ·) (inputValue entered left) (inputValue entered right), generatedCarry (inputValue entered left) (inputValue entered right), propagationMask (zip256 (· + ·) (inputValue entered left) (inputValue entered right)), output⟩
      called_1 :=
    ⟨validOut, ‹StaticWorldValid _ called_1›⟩))

set_option hygiene false in
/-- The cascade path: `FinishAdd`'s output and returned flag, with its inputs restated in lane-vector form. -/
macro "add_finished" : tactic => `(tactic| (
  cil_contract_steps (snapshots := ‹LocalSnapshots called_1 _ _›) [finish_holds, preFin, valid.wellFormed]
  have finished : output_2 = if 0 < moveMask64 (propagationMask (zip256 (· + ·) (inputValue entered left) (inputValue entered right))) +
      2 * moveMask64 (generatedCarry (inputValue entered left) (inputValue entered right)) &&& 16 then 1 else 0 := call_2.post.1
  have finRead : read called_2 output 32 1 = .ok (numberBytes (zip256 (· + ·) (zip256 (· + ·) (inputValue entered left) (inputValue entered right))
      (UInt256Proof.SIMD.cascadeVector (UInt256Proof.SIMD.cascadeIndex (moveMask64 (generatedCarry (inputValue entered left) (inputValue entered right)))
        (moveMask64 (propagationMask (zip256 (· + ·) (inputValue entered left) (inputValue entered right))))))).toNat 32) :=
    call_2.post.2
  have finReadOut := ((leaveFrame_preserves_memory_below _ called_2 _ owned).read output outputOld 32 1).trans finRead
  rw [cascade_sum_value, leftKept, rightKept] at finReadOut))

set_option hygiene false in
/-- `Add`: the speculative sum stands unless a carry enters a full middle lane, else `FinishAdd` rewrites it. -/
macro "add_wrapping" : tactic => `(tactic| (
  add_enter
  split
  next guard =>
    add_finished
    exact ⟨(prepared.trans call_2.framed).after_leaveFrame owned, (), rfl, finReadOut⟩
  next guard =>
    cil_contract_steps (snapshots := ‹LocalSnapshots called_1 _ _›) [valid.wellFormed]
    have fast : parentPropagationBits (propagationMask (zip256 (· + ·) (inputValue entered left) (inputValue entered right)))
        (incomingCarry (generatedCarry (inputValue entered left) (inputValue entered right))) = BitVec.ofNat 32 0 := Classical.not_not.mp guard
    refine ⟨prepared.after_leaveFrame owned, (), rfl, ?_⟩
    refine ((leaveFrame_preserves_memory_below _ called_1 _ owned).read output outputOld 32 1).trans (outRead.trans ?_)
    rw [fast_sum_value _ _ fast, leftKept, rightKept]))

set_option hygiene false in
/-- `AddOverflow`: with no carry into a full lane the top carry mask lane is the flag, else `FinishAdd`'s. -/
macro "add_reporting" : tactic => `(tactic| (
  add_enter
  split
  next guard =>
    simp only [show (1#32 = 0#32) = False from by decide, not_false_eq_true, ite_true]
    cil_contract_steps (snapshots := ‹LocalSnapshots called_1 _ _›) [valid.wellFormed]
    refine ⟨prepared.after_leaveFrame owned, _, rfl, ?_, ?_⟩
    · rw [← leftKept, ← rightKept]
      exact (fast_flag_value _ _ guard).trans (by simp only [decide_eq_true_eq])
    · refine ((leaveFrame_preserves_memory_below _ called_1 _ owned).read output outputOld 32 1).trans
        (outRead.trans ?_)
      rw [fast_sum_value _ _ (parent_of_full _ _ guard), leftKept, rightKept]
  next guard =>
    simp only [not_true_eq_false, ite_false]
    add_finished
    have cascaded := cascade_flag_value (inputValue entered left) (inputValue entered right)
    simp only [gt_iff_lt] at cascaded
    refine ⟨(prepared.trans call_2.framed).after_leaveFrame owned, _, rfl, ?_, finReadOut⟩
    rw [finished, ← leftKept, ← rightKept, cascaded, UInt256Proof.SubtractVector.extend_flag]))

end UInt256Proof.AddVector

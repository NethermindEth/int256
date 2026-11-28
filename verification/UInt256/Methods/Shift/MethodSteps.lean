import CIL
import CIL.Safety.LoopScaffold
import UInt256.Safety.ShiftMethodContract

/-! Tactics that step an extraction's shift methods against the LeanCIL shift contracts. Each
    expands in the proof that binds `entry` to the extraction's `Lsh`/`Rsh` body and names its
    `SetLimbs` contract `word_holds`. -/

namespace UInt256Model.Safety
open CIL.Safety

set_option hygiene false in
/-- The scalar `SetLimbs` stores the four limbs in order through `Unsafe.Add`. -/
macro "shift_store_scalar" : tactic => `(tactic| (
    rintro ⟨this, u0, u1, u2, u3⟩ m ⟨formed, writable⟩
    have valid : ValidCall m [] [⟨this, 32⟩] := ⟨formed, by simp, by simpa using writable⟩
    obtain ⟨m1, -, w0, -, c1⟩ := valid.store_word ⟨this, 32⟩ (by simp) 0 (by simp) u0
    obtain ⟨m2, -, w1, -, c2⟩ := c1.store_word ⟨this, 32⟩ (by simp) 8 (by simp) u1
    obtain ⟨m3, -, w2, -, c3⟩ := c2.store_word ⟨this, 32⟩ (by simp) 16 (by simp) u2
    obtain ⟨m4, -, w3, -, c4⟩ := c3.store_word ⟨this, 32⟩ (by simp) 24 (by simp) u3
    have a1 : add m1 this 8 (BitVec.ofInt 64 (1#32 : BitVec 32).toInt) = .ok { this with offset := this.offset + 8 } := by
      simpa [Reference.element] using add_element c1.wellFormed (c1.output_formed ⟨this, 32⟩ (by simp))
        (index := 1) (by simpa [Reference.element] using c1.output_slice ⟨this, 32⟩ (by simp) 8 8 (by decide) (by simp))
    have a2 : add m2 this 8 (BitVec.ofInt 64 (2#32 : BitVec 32).toInt) = .ok { this with offset := this.offset + 16 } := by
      simpa [Reference.element] using add_element c2.wellFormed (c2.output_formed ⟨this, 32⟩ (by simp))
        (index := 2) (by simpa [Reference.element] using c2.output_slice ⟨this, 32⟩ (by simp) 16 8 (by decide) (by simp))
    have a3 : add m3 this 8 (BitVec.ofInt 64 (3#32 : BitVec 32).toInt) = .ok { this with offset := this.offset + 24 } := by
      simpa [Reference.element] using add_element c3.wellFormed (c3.output_formed ⟨this, 32⟩ (by simp))
        (index := 3) (by simpa [Reference.element] using c3.output_slice ⟨this, 32⟩ (by simp) 24 8 (by decide) (by simp))
    simp only at w0 w1 w2 w3
    cil_contract_steps [w0, w1, w2, w3, a1, a2, a3]
    obtain ⟨framed, readback⟩ := four_limb_writes w0 w1 w2 w3 c4.wellFormed (by simpa using c4.writable ⟨this, 32⟩ (by simp))
    exact ⟨framed, (), rfl, readback⟩))

set_option hygiene false in
/-- The accelerated `SetLimbs` stores `Vector256.Create(u0, u1, u2, u3)` with one 32-byte write. -/
macro "shift_store_vector" : tactic => `(tactic| (
    rintro ⟨this, u0, u1, u2, u3⟩ m ⟨formed, writable⟩
    have valid : ValidCall m [] [⟨this, 32⟩] := ⟨formed, by simp, by simpa using writable⟩
    obtain ⟨m1, written⟩ := write_succeeds (r := this) (alignment := 1)
      (bytes := numberBytes (CIL.Vector.pack256 u0 u1 u2 u3).toNat 32) (by simpa [numberBytes_length] using writable)
    cil_contract_steps [written]
    have readback := write_readback _ _ _ _ _ written
    rw [numberBytes_length] at readback
    refine ⟨Confined.write_within written ⟨_, List.mem_singleton_self _, rfl, by simp, by simp [numberBytes_length]⟩,
      (), rfl, ?_⟩
    show read m1 this 32 1 = .ok (limbBytes u0 u1 u2 u3)
    rw [limbBytes, ← pack256_words]
    exact readback))

set_option hygiene false in
/-- Closes a route that stored its limbs through `SetLimbs`: the call's readback is the shift result. -/
macro "shift_call_finish" dir:term:max whole:num sel:term:max call:ident : tactic => `(tactic| (
  all_goals try exact pre
  refine shiftOut_finish outputOld hold.2 grown (CallResult.framed $call) (CallResult.post $call) ?_ ?_
  · intro id member; exact owned id (by simpa [entry.frame] using member)
  rw [inputValue_words]
  simp only [ra, rb, rc, rd]
  exact shiftLimbs_result $dir $whole (by decide) _ _ _ _ count (by simpa using $sel)))

set_option hygiene false in
/-- Closes a route that zeroes the output with `initobj` before any local store after the count. -/
macro "shift_zero_finish" none:term:max : tactic => `(tactic| (
  have outFormed := zeroValid.output_formed ⟨output, 32⟩ (by simp)
  simp only at outFormed
  cil_contract_steps [zw, outFormed, BitVec.ofNat_eq_ofNat]
  refine shiftOut_finish outputOld base.2 grown1 zeroFramed zeroRead ?_ (zero_result _ _ _ $none)
  intro id member; exact owned id (by simpa [entry.frame] using member)))

set_option hygiene false in
/-- Enters the out-parameter shift body with its seven numeric homes and the caller facts the routes use. -/
macro "shift_out_enter" : tactic => `(tactic| (
    rintro ⟨input, count, output⟩ memory ⟨valid, world⟩
    simp only [List.map, wordView] at valid
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, entered, enter⟩ :=
      entry.checked memory input output count valid.wellFormed
    have frame := enter.frame [(output, 32)]
    have homes := frame.homes
    have formed := frame.wellFormed
    have snapshots := frame.snapshots
    have e0 := enter.numeric0.writable
    have e1 := enter.numeric1.writable
    have e2 := enter.numeric2.writable
    have e3 := enter.numeric3.writable
    have e4 := enter.numeric4.writable
    have e5 := enter.numeric5.writable
    have e6 := enter.numeric6.writable
    have inputOld : input.allocation < memory.nextIdentity := valid.input_bound (input := ⟨input, 32⟩) (by simp)
    have outputOld : output.allocation < memory.nextIdentity := valid.output_bound (output := ⟨output, 32⟩) (by simp)
    have owned : ∀ id ∈ [h0.allocation, h1.allocation, h2.allocation, h3.allocation, h4.allocation,
        h5.allocation, h6.allocation], memory.nextIdentity ≤ id := by
      simp [enter.numeric0.fresh, enter.numeric1.fresh, enter.numeric2.fresh, enter.numeric3.fresh,
        enter.numeric4.fresh, enter.numeric5.fresh, enter.numeric6.fresh]
    have kept0 := enter.entryMemory.kept
    have grown0 := enter.entryMemory.grown
    simp only [entry.frame] at *))

set_option hygiene false in
/-- From the stored count (`call` names the `SetLimbs` call result): zero for out-of-range counts, otherwise the whole-limb route selected by
    `count >> 6` (or by the remainder of a negative count) stores through `SetLimbs`. -/
macro "shift_out_route" dir:term:max call:ident : tactic => `(tactic| (
    -- Wrapped so later steps do not transport it past the stores whose reads it restates.
    have base : True ∧ MemoryBelow memory.nextIdentity memory storedLocal := ⟨trivial, kept0⟩
    have grown1 : memory.nextIdentity ≤ storedLocal.nextIdentity := by rw [write_nextIdentity localWrite]; exact grown0
    have zeroValid := valid.after_below base.2.accessBelow (Nat.le_refl _) localFormed
    obtain ⟨zeroed, zw⟩ := write_succeeds (r := output) (bytes := List.replicate 32 0) (alignment := 1)
      (by simpa using zeroValid.writable ⟨output, 32⟩ (by simp))
    have zeroFramed : Confined [(output, 32)] storedLocal zeroed :=
      Confined.write_within zw ⟨_, List.mem_singleton_self _, rfl, by simp, by simp⟩
    have zeroRead := write_readback _ _ _ _ _ zw
    simp only [List.length_replicate] at zeroRead
    by_cases small : count.sshiftRight 6 < 4#32
    · rw [if_pos small]
      cil_contract_steps (snapshots := localSnapshots) []
      have kept := (((((base.2.trans localBelow_1).trans localBelow_2).trans localBelow_3).trans localBelow_4).trans
        localBelow_5).trans localBelow_6
      have hold : True ∧ MemoryBelow memory.nextIdentity memory storedLocal_6 := ⟨trivial, kept⟩
      have grown : memory.nextIdentity ≤ storedLocal_6.nextIdentity := by
        rw [write_nextIdentity localWrite_6, write_nextIdentity localWrite_5, write_nextIdentity localWrite_4,
          write_nextIdentity localWrite_3, write_nextIdentity localWrite_2, write_nextIdentity localWrite_1]
        exact grown1
      have pre : storedLocal_6.WellFormed ∧ access storedLocal_6 output 32 1 true = .ok () :=
        ⟨localFormed_6, (valid.after_below kept.accessBelow (Nat.le_refl _) localFormed_6).writable ⟨output, 32⟩ (by simp)⟩
      have ra := ArgumentView.word_below ((base.2.trans localBelow_1).trans localBelow_2) ⟨input, 32⟩ inputOld
      have rb := ArgumentView.word_below (((base.2.trans localBelow_1).trans localBelow_2).trans localBelow_3) ⟨input, 32⟩ inputOld
      have rc := ArgumentView.word_below ((((base.2.trans localBelow_1).trans localBelow_2).trans localBelow_3).trans localBelow_4) ⟨input, 32⟩ inputOld
      have rd := ArgumentView.word_below (((((base.2.trans localBelow_1).trans localBelow_2).trans localBelow_3).trans localBelow_4).trans localBelow_5) ⟨input, 32⟩ inputOld
      have sel := shift_selected_count count _ small (Or.inl rfl)
      by_cases zero : count.sshiftRight 6 = 0#32
      · rw [zero] at sel
        rw [if_neg (not_not_intro zero)]
        cil_contract_steps (snapshots := localSnapshots_6) [word_holds, wordContract]
        shift_call_finish $dir 0 sel $call
      · rw [if_pos zero]
        cil_contract_steps (snapshots := localSnapshots_6) []
        by_cases one : count.sshiftRight 6 = 1#32
        · rw [one] at sel
          rw [if_pos one]
          cil_contract_steps (snapshots := localSnapshots_6) [word_holds, wordContract]
          shift_call_finish $dir 1 sel $call
        · rw [if_neg one]
          cil_contract_steps (snapshots := localSnapshots_6) []
          by_cases two : count.sshiftRight 6 = 2#32
          · rw [two] at sel
            rw [if_pos two]
            cil_contract_steps (snapshots := localSnapshots_6) [word_holds, wordContract]
            shift_call_finish $dir 2 sel $call
          · have three : count.sshiftRight 6 = 3#32 := by bv_omega
            rw [three] at sel
            rw [if_neg two]
            cil_contract_steps (snapshots := localSnapshots_6) [word_holds, wordContract]
            shift_call_finish $dir 3 sel $call
    · rw [if_neg small]
      cil_contract_steps (snapshots := localSnapshots) []
      by_cases nonnegative : 0 ≤ (count.sshiftRight 6).toInt
      · rw [if_pos nonnegative]
        shift_zero_finish (shift_zero_count count small (Or.inl nonnegative))
      · rw [if_neg nonnegative]
        cil_contract_steps (snapshots := localSnapshots) []
        by_cases multiple : count &&& 63#32 = 0#32
        · rw [if_neg (not_not_intro multiple)]
          shift_zero_finish (shift_zero_count count small (Or.inr multiple))
        · rw [if_pos multiple]
          have sel := shift_selected_count count 0#32 (by decide)
            (Or.inr ⟨rfl, Int.lt_of_not_ge nonnegative, multiple⟩)
          cil_contract_steps (snapshots := localSnapshots) []
          have kept := ((((((base.2.trans localBelow_1).trans localBelow_2).trans localBelow_3).trans localBelow_4).trans
            localBelow_5).trans localBelow_6).trans localBelow_7
          have hold : True ∧ MemoryBelow memory.nextIdentity memory storedLocal_7 := ⟨trivial, kept⟩
          have grown : memory.nextIdentity ≤ storedLocal_7.nextIdentity := by
            rw [write_nextIdentity localWrite_7, write_nextIdentity localWrite_6, write_nextIdentity localWrite_5,
              write_nextIdentity localWrite_4, write_nextIdentity localWrite_3, write_nextIdentity localWrite_2,
              write_nextIdentity localWrite_1]
            exact grown1
          have pre : storedLocal_7.WellFormed ∧ access storedLocal_7 output 32 1 true = .ok () :=
            ⟨localFormed_7, (valid.after_below kept.accessBelow (Nat.le_refl _) localFormed_7).writable ⟨output, 32⟩ (by simp)⟩
          have ra := ArgumentView.word_below (((base.2.trans localBelow_1).trans localBelow_2).trans localBelow_3) ⟨input, 32⟩ inputOld
          have rb := ArgumentView.word_below ((((base.2.trans localBelow_1).trans localBelow_2).trans localBelow_3).trans localBelow_4) ⟨input, 32⟩ inputOld
          have rc := ArgumentView.word_below (((((base.2.trans localBelow_1).trans localBelow_2).trans localBelow_3).trans localBelow_4).trans localBelow_5) ⟨input, 32⟩ inputOld
          have rd := ArgumentView.word_below ((((((base.2.trans localBelow_1).trans localBelow_2).trans localBelow_3).trans localBelow_4).trans localBelow_5).trans localBelow_6) ⟨input, 32⟩ inputOld
          cil_contract_steps (snapshots := localSnapshots_7) [word_holds, wordContract]
          shift_call_finish $dir 0 sel $call))

set_option hygiene false in
/-- The out-parameter shift body computing the whole-limb count inline. -/
macro "shift_out_steps" dir:term:max : tactic => `(tactic| (
    shift_out_enter
    cil_contract_steps (snapshots := snapshots) [enter.setup]
    shift_out_route $dir call_1))

/-- A compiled `count >> 6` helper returns the whole-limb count and leaves memory unchanged. -/
def wordCountContract : MethodContract (BitVec 32) (BitVec 32) where
  args count := [.scalar (.i32 count)]
  results value := [.scalar (.i32 value)]
  pre _ memory := memory.WellFormed
  footprint _ := []
  post count initial final value := final = initial ∧ value = count.sshiftRight 6

set_option hygiene false in
/-- The helper's body: `ldarg 0; ldc 6; shr; ret`. -/
macro "shift_word_count" : tactic => `(tactic| (
    intro count memory formed
    cil_contract_steps []
    exact ⟨Confined.refl _ _, _, rfl, rfl, rfl⟩))

set_option hygiene false in
/-- The out-parameter shift body taking the whole-limb count from `word_count_holds`. -/
macro "shift_out_counted" dir:term:max : tactic => `(tactic| (
    shift_out_enter
    cil_contract_steps (snapshots := snapshots) [enter.setup, word_count_holds, wordCountContract]
    all_goals try exact formed
    obtain ⟨rfl, rfl⟩ := call_1.post
    cil_contract_steps (snapshots := snapshots) []
    shift_out_route $dir call_2))

end UInt256Model.Safety

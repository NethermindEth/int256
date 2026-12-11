import CIL
import CIL.Safety.LoopScaffold
import UInt256.Safety.ShiftMethodContract
import UInt256.Methods.Bitwise.Steps
import CIL.Safety.Forwarders

/-! Tactics that step an extraction's shift methods against the LeanCIL shift contracts; each
    expects `entry` bound to the `Lsh`/`Rsh` body and the `SetLimbs` contract named `word_holds`. -/

namespace UInt256Model.Safety
open CIL.Safety

set_option hygiene false in
/-- Walks a route's `SetLimbs` call from `snaps` and closes it: the call's readback is the shift result;
    `eqs` fix the whole-limb count in `sel`. -/
macro "shift_call_finish" dir:term:max whole:num "[" eqs:Lean.Parser.Tactic.simpLemma,* "]" snaps:ident : tactic => `(tactic| (
  cil_contract_steps (snapshots := $snaps) [word_holds, wordContract]
  refine ⟨frameConfined, (), rfl, frameReadback.trans (congrArg _ ?_)⟩
  rw [inputValue_words]
  exact shiftLimbs_result $dir $whole (by decide) _ _ _ _ count (by simpa [$eqs,*] using sel)))

set_option hygiene false in
/-- Closes a route that zeroes the output with `initobj` before any local store after the count. -/
macro "shift_zero_finish" none:term:max : tactic => `(tactic| (
  cil_contract_steps [BitVec.ofNat_eq_ofNat]
  exact ⟨frameConfined, (), rfl, frameReadback.trans (congrArg _ (zero_result _ _ _ $none))⟩))

set_option hygiene false in
/-- From the stored count: zero for out-of-range counts, otherwise the whole-limb route selected by
    `count >> 6` (or by the remainder of a negative count) stores through `SetLimbs`. -/
macro "shift_out_route" dir:term:max : tactic => `(tactic| (
    by_cases small : count.sshiftRight 6 < 4#32
    · rw [if_pos small]
      cil_contract_steps (snapshots := localSnapshots) []
      have sel := shift_selected_count count _ small (Or.inl rfl)
      by_cases zero : count.sshiftRight 6 = 0#32
      · rw [if_neg (not_not_intro zero)]
        shift_call_finish $dir 0 [zero] localSnapshots_6
      · rw [if_pos zero]
        cil_contract_steps (snapshots := localSnapshots_6) []
        by_cases one : count.sshiftRight 6 = 1#32
        · rw [if_pos one]
          shift_call_finish $dir 1 [one] localSnapshots_6
        · rw [if_neg one]
          cil_contract_steps (snapshots := localSnapshots_6) []
          by_cases two : count.sshiftRight 6 = 2#32
          · rw [if_pos two]
            shift_call_finish $dir 2 [two] localSnapshots_6
          · have three : count.sshiftRight 6 = 3#32 := by bv_omega
            rw [if_neg two]
            shift_call_finish $dir 3 [three] localSnapshots_6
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
          shift_call_finish $dir 0 [] localSnapshots_7))

set_option hygiene false in
/-- The out-parameter shift body with its seven numeric homes and its loop frame; `facts` prove the
    calls before the count route (a compiled `count >> 6` helper). -/
macro "shift_out_steps" dir:term:max "[" facts:term,* "]" : tactic => `(tactic| (
    rintro ⟨input, count, output⟩ memory ⟨valid, world⟩
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, entered, enter⟩ :=
      entry.checked memory input output count valid.wellFormed
    have frame := enter.frame [(output, 32)]
    cil_contract_steps (snapshots := frame.snapshots) [enter.setup, $facts,*]
    shift_out_route $dir))

set_option hygiene false in
/-- A wrapper that passes its three arguments unchanged to the method `holds` proves. -/
macro "shift_forward" dir:term:max holds:term:max : tactic => `(tactic|
  exact ($holds).forward (forwarded := (shiftOut $dir Extracted.program).args) (loads := [0, 1, 2]) rfl rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ => rfl) (fun _ _ _ => plainLoads_unchanged (by decide) _)
    (fun _ _ _ _ member => .inl member) (fun _ _ _ => rfl) (fun _ _ _ _ _ => trivial))

/-- A compiled `count >> 6` helper returns the whole-limb count and leaves memory unchanged. -/
def wordCountContract : MethodContract (BitVec 32) (BitVec 32) where
  args count := [.scalar (.i32 count)]
  results value := [.scalar (.i32 value)]
  pre _ memory := memory.WellFormed
  footprint _ := []
  post count initial final value := final = initial ∧ value = count.sshiftRight 6

/-- The helper's body: `ldarg 0; ldc 6; shr; ret`. -/
macro "shift_word_count" : tactic => `(tactic| (
    intro count memory formed
    cil_contract_steps []
    cil_contract_returns))

end UInt256Model.Safety

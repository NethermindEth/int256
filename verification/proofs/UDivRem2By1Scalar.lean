import Extracted
import UInt256.Safety.MultiplyMethodContract
import Nethermind.Int256.DivRem2By1

namespace Int256Proof.UDivRem2By1
open CIL.Safety UInt256Model.Safety UInt256Proof.Multiply Nethermind.Int256.Division

/-- The numerator, divisor and remainder slot of `UDivRem2By1(uh, reciprocal, d, ul, out rem)`. -/
structure Input where
  uh : BitVec 64
  reciprocal : BitVec 64
  d : BitVec 64
  ul : BitVec 64
  rem : Reference

/-- For a normalised divisor above `uh` and its reciprocal: the quotient of `uh·2^64 + ul`, with the
    remainder stored to `rem`. -/
def udivRem2By1 : MethodContract Input CIL.W64 where
  args i := [.scalar (.i64 i.uh), .scalar (.i64 i.reciprocal), .scalar (.i64 i.d), .scalar (.i64 i.ul),
    .reference (.address i.rem)]
  results q := [.scalar (.i64 q)]
  pre i m := m.WellFormed ∧ access m i.rem 8 1 true = .ok () ∧ 2 ^ 63 ≤ i.d.toNat ∧ i.uh.toNat < i.d.toNat ∧
    i.reciprocal = reciprocal i.d
  footprint i := [(i.rem, 8)]
  post i _ final q := read final i.rem 8 1 = .ok (numberBytes ((i.uh.toNat * 2 ^ 64 + i.ul.toNat) % i.d.toNat) 8) ∧
    q.toNat = (i.uh.toNat * 2 ^ 64 + i.ul.toNat) / i.d.toNat

bind_method mul64 mul64Body := "System.UInt64 Nethermind.Int256.UInt256::Multiply64(System.UInt64,System.UInt64,System.UInt64&)"

theorem mul64_holds : multiply64.Holds Extracted.program mul64 := by
  rintro ⟨a, b, low⟩ m ⟨formed, writable⟩
  have valid : ValidCall m [] [⟨low, 8⟩] := ⟨formed, by simp, by simpa using writable⟩
  obtain ⟨final, written, stored, readback⟩ := store_word64 (a * b) writable
  cil_contract_steps [stored]
  exact MethodContract.Holds.returns (Confined.write written (by simp [numberBytes_length])) ⟨readback, rfl⟩

bind_entry entry (memory : Memory) (uh v d ul : BitVec 64) (rem : Reference) (wellFormed : memory.WellFormed) :=
  Extracted.method0 with [.scalar (.i64 uh), .scalar (.i64 v), .scalar (.i64 d), .scalar (.i64 ul),
    .reference (.address rem)] from memory allocating wellFormed

set_option hygiene false in
/-- Closes one route of `UDivRem2By1`: of the cases of `divRem2By1`, the one whose conditions match the
    route's gives its quotient and remainder, and every other contradicts a route condition. -/
macro "udiv_leaf" : tactic => `(tactic| (
  have spec := divRem2By1_spec uh d ul norm below
  simp only [divRem2By1, correct, BitVec.ofNat_eq_ofNat] at spec
  repeat' (split at spec <;> rename_i condition <;>
    try simp only [BitVec.lt_def, BitVec.le_def, BitVec.not_lt, BitVec.not_le, BitVec.ofNat_eq_ofNat] at condition)
  all_goals first
    | omega
    | (refine ⟨frameConfined, _, rfl, frameReadback.trans ?_, ?_⟩
       · rw [← spec.2] <;> rfl
       · exact spec.1)))

set_option hygiene false in
/-- Splits each remaining branch of `UDivRem2By1` and steps it, stopping at goals that run no code. -/
syntax "udiv_tree" : tactic
set_option hygiene false in
macro_rules | `(tactic| udiv_tree) => `(tactic| first
  | (show ∃ fuel result returned, CIL.Safety.run _ _ _ (ite _ _ _) _ _ _ _ = _ ∧ _
     split <;> (rename_i route; try simp only [BitVec.lt_def, BitVec.le_def, BitVec.not_lt, BitVec.not_le, BitVec.ofNat_eq_ofNat] at route)
       <;> cil_contract_steps (snapshots := frame.snapshots) [mul64_holds, multiply64] <;> udiv_tree)
  | udiv_leaf)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem scalar_correctness : udivRem2By1.Holds Extracted.program 0 := by
  rintro ⟨uh, v, d, ul, rem⟩ memory ⟨formed, writable, norm, below, hv⟩
  dsimp only at norm below hv
  subst hv
  have valid : ValidCall memory [] [⟨rem, 8⟩] := ⟨formed, by simp, by simpa using writable⟩
  have enter := entry.checked memory uh (reciprocal d) d ul rem formed
  repeat obtain ⟨_, enter⟩ : ∃ _, _ := enter
  have frame := enter.frame [(rem, 8)]
  cil_contract_steps (snapshots := frame.snapshots) [enter.setup, mul64_holds, multiply64]
  udiv_tree

end Int256Proof.UDivRem2By1

import Extracted
import UInt256.Safety.DivisionKernels
import Nethermind.Int256.DivideBy64
import Nethermind.Int256.ZeroCounts

namespace Int256Proof.DivideBy64Bits
open CIL.Safety UInt256Model.Safety UInt256Proof.Division Nethermind.Int256.Division

/-- The arguments of `DivideBy64Bits(in x, divisor, out q, out remainder)`. -/
structure Input where
  x : Reference
  divisor : BitVec 64
  q : Reference
  remainder : Reference

/-- For a nonzero one-word divisor: the quotient and the remainder of `x`. -/
def divideBy64 (program : CIL.Program) : MethodContract Input Unit where
  args i := [.reference (.address i.x), .scalar (.i64 i.divisor), .reference (.address i.q),
    .reference (.address i.remainder)]
  results _ := []
  pre i m := CallingConditions program m [i.x] [i.q, i.remainder] ∧ i.divisor ≠ 0
  footprint i := [(i.q, 32), (i.remainder, 32)]
  post i initial final _ :=
    read final i.q 32 1 = .ok (numberBytes ((inputValue initial i.x).toNat / i.divisor.toNat) 32) ∧
    read final i.remainder 32 1 = .ok (numberBytes ((inputValue initial i.x).toNat % i.divisor.toNat) 32)

bind_method recip recipBody := "System.UInt64 Nethermind.Int256.UInt256::Reciprocal2By1(System.UInt64)"
bind_method udiv udivBody :=
  "System.UInt64 Nethermind.Int256.UInt256::UDivRem2By1(System.UInt64,System.UInt64,System.UInt64,System.UInt64,System.UInt64&)"
bind_method create createBody :=
  "Nethermind.Int256.UInt256 Nethermind.Int256.UInt256::Create(System.UInt64,System.UInt64,System.UInt64,System.UInt64)"
bind_method ctor ctorBody :=
  "System.Void Nethermind.Int256.UInt256::.ctor(System.UInt64,System.UInt64,System.UInt64,System.UInt64)"

theorem ctor_holds : wordContract.Holds Extracted.program ctor := by
  rintro ⟨this, u0, u1, u2, u3⟩ m ⟨formed, writable⟩
  cil_contract_steps []
  cil_contract_returns <;> simpa [limbBytes, numberBytes_words, List.append_assoc] using frameReadback

theorem create_holds : createContract.Holds Extracted.program create := by
  rintro ⟨u0, u1, u2, u3⟩ memory formed
  cil_contract_steps []
  cil_contract_construct ctor_holds word_constructs (fun this => ⟨this, _, _, _, _⟩) []
  intro temporary updated final _ storage built inv
  cil_contract_steps []
  cil_contract_returns

bind_entry entry (memory : Memory) (x : Reference) (divisor : BitVec 64) (q remainder : Reference)
    (wellFormed : memory.WellFormed) :=
  Extracted.method0 with [.reference (.address x), .scalar (.i64 divisor), .reference (.address q),
    .reference (.address remainder)] from memory allocating wellFormed

set_option hygiene false in
/-- Steps the body with the kernels' contracts. -/
macro "div64_step" : tactic => `(tactic| cil_contract_steps (snapshots := frame.snapshots)
  [recipHolds, reciprocal2By1, udivHolds, udivRem2By1, create_holds, createContract])

set_option hygiene false in
/-- Splits every remaining branch of the body, stopping at goals that run no code. -/
syntax "div64_tree" : tactic
set_option hygiene false in
macro_rules | `(tactic| div64_tree) => `(tactic| first
  | (show ∃ fuel result returned, CIL.Safety.run _ _ _ (ite _ _ _) _ _ _ _ = _ ∧ _
     split <;> div64_step <;> div64_tree)
  | sorry)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem scalar_correctness
    (recipHolds : (reciprocal2By1 Extracted.program).Holds Extracted.program recip)
    (udivHolds : udivRem2By1.Holds Extracted.program udiv) :
    (divideBy64 Extracted.program).Holds Extracted.program 0 := by
  rintro ⟨x, divisor, q, remainder⟩ memory ⟨⟨valid, world⟩, nonzero⟩
  try simp only [List.map, wordView] at valid
  have enter := entry.checked memory x divisor q remainder valid.wellFormed
  repeat obtain ⟨_, enter⟩ : ∃ _, _ := enter
  have entryGrown := enter.entryMemory.grown
  have frame := enter.frame [(q, 32), (remainder, 32)]
  have worldE := enter.staticWorld _ valid.wellFormed world
  cil_contract_steps (snapshots := frame.snapshots) [enter.setup, worldE]
  div64_tree

end Int256Proof.DivideBy64Bits

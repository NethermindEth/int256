import Extracted
import UInt256.Safety.MultiplyMethodContract
import Nethermind.Int256.DivideBy64

namespace Int256Proof.DivideBy64Bits
open CIL.Safety UInt256Model.Safety Nethermind.Int256.Division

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

bind_entry entry (memory : Memory) (x : Reference) (divisor : BitVec 64) (q remainder : Reference)
    (wellFormed : memory.WellFormed) :=
  Extracted.method0 with [.reference (.address x), .scalar (.i64 divisor), .reference (.address q),
    .reference (.address remainder)] from memory allocating wellFormed

set_option maxHeartbeats 4000000 in
theorem scalar_correctness : (divideBy64 Extracted.program).Holds Extracted.program 0 := by
  rintro ⟨x, divisor, q, remainder⟩ memory ⟨⟨valid, world⟩, nonzero⟩
  simp only [List.map, wordView] at valid
  have enter := entry.checked memory x divisor q remainder valid.wellFormed
  repeat obtain ⟨_, enter⟩ : ∃ _, _ := enter
  have frame := enter.frame [(q, 32), (remainder, 32)]
  cil_contract_steps (snapshots := frame.snapshots) [enter.setup]
  sorry

end Int256Proof.DivideBy64Bits

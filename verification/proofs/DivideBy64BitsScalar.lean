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

/-- The shift count the body masks out of `LeadingZeroCount` is the count itself. -/
theorem shift_count (y : BitVec 64) (lt : CIL.leadingZeros y < 64) :
    (BitVec.ofNat 32 (CIL.leadingZeros y) &&& 63#32).toNat % 64 = CIL.leadingZeros y := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (63#32).toNat = 2 ^ 6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The shifted divisor has its top bit set. -/
theorem normalised (y : BitVec 64) (nz : y ≠ 0) :
    2 ^ 63 ≤ (y <<< ((BitVec.ofNat 32 (CIL.leadingZeros y) &&& 63#32).toNat % 64)).toNat := by
  obtain ⟨lt, lo, hi⟩ := leadingZeros_norm y nz
  rw [shift_count y lt, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hi]
  exact lo

/-- The shifted divisor is positive. -/
theorem normalised_pos (y : BitVec 64) (nz : y ≠ 0) :
    0 < (y <<< ((BitVec.ofNat 32 (CIL.leadingZeros y) &&& 63#32).toNat % 64)).toNat :=
  Nat.lt_of_lt_of_le (by decide) (normalised y nz)

/-- A remainder read back from its slot is below the divisor. -/
theorem remainder_lt (n : Nat) (d : BitVec 64) (pos : 0 < d.toNat) :
    (BitVec.ofNat 64 (byteNumber (numberBytes (n % d.toNat) 8))).toNat < d.toNat := by
  have lt := Nat.mod_lt n pos
  have dlt := d.isLt
  rw [byteNumber_numberBytes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n % d.toNat < 256 ^ 8 by omega),
    Nat.mod_eq_of_lt (show n % d.toNat < 2 ^ 64 by omega)]
  exact lt

/-- The bits shifted out of the top limb are below the shifted divisor. -/
theorem carry_lt (w y : BitVec 64) (nz : y ≠ 0) (shifted : ¬ (BitVec.ofNat 32 (CIL.leadingZeros y)).toInt ≤ 0) :
    (w >>> ((64 - BitVec.ofNat 32 (CIL.leadingZeros y) &&& 63#32).toNat % 64)).toNat <
      (y <<< ((BitVec.ofNat 32 (CIL.leadingZeros y) &&& 63#32).toNat % 64)).toNat := by
  obtain ⟨lt, lo, hi⟩ := leadingZeros_norm y nz
  have pos : 0 < CIL.leadingZeros y := by
    rcases Nat.eq_zero_or_pos (CIL.leadingZeros y) with h | h
    · rw [h] at shifted
      exact absurd (show (BitVec.ofNat 32 0).toInt ≤ 0 by decide) shifted
    · exact h
  have rs : (64 - BitVec.ofNat 32 (CIL.leadingZeros y) &&& 63#32).toNat % 64 = 64 - CIL.leadingZeros y := by
    rw [BitVec.toNat_and, show (63#32).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_sub, BitVec.toNat_ofNat, show (64 : BitVec 32).toNat = 64 from rfl]
    omega
  rw [rs, shift_count y lt, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt hi]
  have wlt := w.isLt
  have ylt : 1 ≤ y.toNat := by
    rcases Nat.eq_zero_or_pos y.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) nz
    · exact h
  have : w.toNat / 2 ^ (64 - CIL.leadingZeros y) < 2 ^ CIL.leadingZeros y := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show CIL.leadingZeros y + (64 - CIL.leadingZeros y) = 64 by omega]
    exact wlt
  exact Nat.lt_of_lt_of_le this (Nat.le_mul_of_pos_left _ ylt)

bind_entry entry (memory : Memory) (x : Reference) (divisor : BitVec 64) (q remainder : Reference)
    (wellFormed : memory.WellFormed) :=
  Extracted.method0 with [.reference (.address x), .scalar (.i64 divisor), .reference (.address q),
    .reference (.address remainder)] from memory allocating wellFormed

set_option hygiene false in
/-- Steps the body with the kernels' contracts. -/
macro "div64_step" : tactic => `(tactic| cil_contract_steps (snapshots := frame.snapshots)
  [recipHolds, reciprocal2By1, udivHolds, udivRem2By1, create_holds, createContract, normalised divisor nonzero,
    normalised_pos divisor nonzero, remainder_lt, BitVec.toNat_ofNat, Nat.zero_mod])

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
  show ∃ fuel result returned, CIL.Safety.run _ _ _ (ite _ _ _) _ _ _ _ = _ ∧ _
  split <;> rename_i shifted
  · div64_step <;> div64_tree
  · have carry := carry_lt (({ reference := x, width := 32 } : ArgumentView).word memory 24) divisor nonzero shifted
    div64_step <;> div64_tree

set_option hygiene false in
/-- Probe: the body stepped with no local snapshots, as `MultiplyByUInt64` is. -/
macro "div64_step_empty" : tactic => `(tactic| cil_contract_steps (snapshots := LocalSnapshots.empty _ _)
  [recipHolds, reciprocal2By1, udivHolds, udivRem2By1, create_holds, createContract])

set_option hygiene false in
syntax "div64_tree_empty" : tactic
set_option hygiene false in
macro_rules | `(tactic| div64_tree_empty) => `(tactic| first
  | (show ∃ fuel result returned, CIL.Safety.run _ _ _ (ite _ _ _) _ _ _ _ = _ ∧ _
     split <;> div64_step_empty <;> div64_tree_empty)
  | sorry)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem probe_empty
    (recipHolds : (reciprocal2By1 Extracted.program).Holds Extracted.program recip)
    (udivHolds : udivRem2By1.Holds Extracted.program udiv) :
    (divideBy64 Extracted.program).Holds Extracted.program 0 := by
  rintro ⟨x, divisor, q, remainder⟩ memory ⟨⟨valid, world⟩, nonzero⟩
  try simp only [List.map, wordView] at valid
  have enter := entry.checked memory x divisor q remainder valid.wellFormed
  repeat obtain ⟨_, enter⟩ : ∃ _, _ := enter
  have worldE := enter.staticWorld _ valid.wellFormed world
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [enter.setup, worldE]
  div64_tree_empty

end Int256Proof.DivideBy64Bits

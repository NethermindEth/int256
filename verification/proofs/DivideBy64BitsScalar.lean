import Extracted
import UInt256.Safety.ReciprocalKernel
import Nethermind.Int256.DivideBy64
import Nethermind.Int256.ZeroCounts

namespace Int256Proof.DivideBy64Bits
open CIL.Safety UInt256Model.Safety UInt256Proof.Multiply UInt256Proof.Division Nethermind.Int256.Division

/-- The arguments of `DivideBy64Bits(in x, divisor, out q, out remainder)`. -/
structure Input where
  x : Reference
  divisor : BitVec 64
  q : Reference
  remainder : Reference

/-- For a nonzero one-word divisor and outputs that do not overlap: the quotient and the remainder of `x`. -/
def divideBy64 (program : CIL.Program) : MethodContract Input Unit where
  args i := [.reference (.address i.x), .scalar (.i64 i.divisor), .reference (.address i.q),
    .reference (.address i.remainder)]
  results _ := []
  pre i m := CallingConditions program m [i.x] [i.q, i.remainder] ∧ i.divisor ≠ 0 ∧ Apart i.q 32 (i.remainder, 32)
  footprint i := [(i.q, 32), (i.remainder, 32)]
  post i initial final _ :=
    read final i.q 32 1 = .ok (numberBytes ((inputValue initial i.x).toNat / i.divisor.toNat) 32) ∧
    read final i.remainder 32 1 = .ok (numberBytes ((inputValue initial i.x).toNat % i.divisor.toNat) 32)

/-- The precondition is met by three separate buffers and a divisor of 5. -/
example : (divideBy64 Extracted.program).pre ⟨fixtureRef 0, 5#64, fixtureRef 1, fixtureRef 2⟩
    (fixtureMemory 32 [[5], [], []]) :=
  ⟨⟨fixtureMemory_validCall 32 _ _ _, fixtureMemory_staticWorld_compatible 32 _ _⟩, by decide, Or.inl (by decide)⟩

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
  cil_contract_returns

theorem create_holds : createContract.Holds Extracted.program create := by
  rintro ⟨u0, u1, u2, u3⟩ memory formed
  cil_contract_steps []
  cil_contract_construct ctor_holds word_constructs (fun this => ⟨this, _, _, _, _⟩) []
  intro temporary updated final _ storage built inv
  cil_contract_steps []
  cil_contract_returns

bind_method mul64 mul64Body := "System.UInt64 Nethermind.Int256.UInt256::Multiply64(System.UInt64,System.UInt64,System.UInt64&)"

theorem mul64_holds : multiply64.Holds Extracted.program mul64 := by
  rintro ⟨a, b, low⟩ m ⟨formed, writable⟩
  cil_contract_steps []
  cil_contract_returns

reciprocal_proofs recip recipBody

bind_entry udivEntry (memory : Memory) (uh v d ul : BitVec 64) (rem : Reference) (wellFormed : memory.WellFormed) :=
  udivBody with [.scalar (.i64 uh), .scalar (.i64 v), .scalar (.i64 d), .scalar (.i64 ul),
    .reference (.address rem)] from memory allocating wellFormed

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem udiv_holds : udivRem2By1.Holds Extracted.program udiv := by
  udiv_proof udivEntry mul64_holds

/-- The shift count the body masks out of `LeadingZeroCount` is the count itself. -/
theorem shift_count (y : BitVec 64) (lt : CIL.leadingZeros y < 64) :
    (BitVec.ofNat 32 (CIL.leadingZeros y) &&& 63#32).toNat % 64 = CIL.leadingZeros y := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (63#32).toNat = 2 ^ 6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The shifted divisor has its top bit set. -/
theorem normalised (y : BitVec 64) (nz : y ≠ 0) :
    topBit ≤ (y <<< ((BitVec.ofNat 32 (CIL.leadingZeros y) &&& 63#32).toNat % 64)).toNat := by
  obtain ⟨lt, lo, hi⟩ := leadingZeros_norm y nz
  rw [shift_count y lt, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hi]
  exact lo

/-- The shifted divisor is positive. -/
theorem normalised_pos (y : BitVec 64) (nz : y ≠ 0) :
    0 < (y <<< ((BitVec.ofNat 32 (CIL.leadingZeros y) &&& 63#32).toNat % 64)).toNat :=
  Nat.lt_of_lt_of_le (by decide) (normalised y nz)

/-- A remainder a `UDivRem2By1` call leaves in its slot is below the divisor. -/
theorem remainder_lt (n : Nat) (d : BitVec 64) (pos : 0 < d.toNat) :
    (BitVec.ofNat 64 (n % d.toNat)).toNat < d.toNat := by
  have lt := Nat.mod_lt n pos
  have dlt := d.isLt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n % d.toNat < 2 ^ 64 by omega)]
  exact lt

/-- The right shift that carries bits into the next limb is the complement of a nonzero shift count. -/
theorem shift_back (y : BitVec 64) (lt : CIL.leadingZeros y < 64) (pos : 0 < CIL.leadingZeros y) :
    (64#32 - BitVec.ofNat 32 (CIL.leadingZeros y) &&& 63#32).toNat % 64 = 64 - CIL.leadingZeros y := by
  rw [BitVec.toNat_and, show (63#32).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The bits shifted out of the top limb are below the shifted divisor. -/
theorem carry_lt (w y : BitVec 64) (nz : y ≠ 0) (shifted : ¬ (BitVec.ofNat 32 (CIL.leadingZeros y)).toInt ≤ 0) :
    (w >>> ((64#32 - BitVec.ofNat 32 (CIL.leadingZeros y) &&& 63#32).toNat % 64)).toNat <
      (y <<< ((BitVec.ofNat 32 (CIL.leadingZeros y) &&& 63#32).toNat % 64)).toNat := by
  obtain ⟨lt, lo, hi⟩ := leadingZeros_norm y nz
  have pos : 0 < CIL.leadingZeros y := by
    rcases Nat.eq_zero_or_pos (CIL.leadingZeros y) with h | h
    · rw [h] at shifted
      exact absurd (show (BitVec.ofNat 32 0).toInt ≤ 0 by decide) shifted
    · exact h
  rw [shift_back y lt pos, shift_count y lt, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_shiftLeft,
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

/-- A running remainder below a positive divisor stays below it once truncated to a word. -/
theorem mod_mod_lt (n m k : Nat) (pos : 0 < m) : n % m % k < m :=
  Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ pos)

/-- One digit of the long division: the running remainder `r` and limb `u` give digit `q` and the next
    remainder `r'`, below the divisor `d`. -/
def DigitStep (r u q r' d : BitVec 64) : Prop :=
  r.toNat * 2 ^ 64 + u.toNat = q.toNat * d.toNat + r'.toNat ∧ r'.toNat < d.toNat

/-- A digit computed by `UDivRem2By1`, whose remainder the stepper keeps as a word. -/
theorem udiv_digit (uh ul d q : BitVec 64) (pos : 0 < d.toNat)
    (hq : q.toNat = (uh.toNat * 2 ^ 64 + ul.toNat) / d.toNat) :
    DigitStep uh ul q (BitVec.ofNat 64 ((uh.toNat * 2 ^ 64 + ul.toNat) % d.toNat)) d := by
  have lt := Nat.mod_lt (uh.toNat * 2 ^ 64 + ul.toNat) pos
  have dlt := d.isLt
  have small : (uh.toNat * 2 ^ 64 + ul.toNat) % d.toNat < 2 ^ 64 := by omega
  refine ⟨?_, ?_⟩ <;> rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  · rw [hq]
    exact (Nat.div_add_mod' _ _).symm
  · exact lt

/-- A digit the body skips because the running remainder and the limb are both zero. -/
theorem skip_digit (r u d : BitVec 64) (pos : 0 < d.toNat) (zero : ¬¬(r ||| u = 0#64)) :
    DigitStep r u 0#64 r d := by
  obtain ⟨r0, u0⟩ := BitVec.or_eq_zero_iff.1 (Classical.not_not.mp zero)
  subst r0 u0
  exact ⟨by simp, by simpa using pos⟩

/-- `skip_digit` for a condition the body tests without negation. -/
theorem skip_digit' (r u d : BitVec 64) (pos : 0 < d.toNat) (zero : r ||| u = 0#64) : DigitStep r u 0#64 r d :=
  skip_digit r u d pos (not_not_intro zero)

/-- With no shift, the five limbs are a zero top limb over the dividend's own four. -/
theorem unshifted_input (x0 x1 x2 x3 y : BitVec 64) (nz : y ≠ 0)
    (shifted : (BitVec.ofNat 32 (CIL.leadingZeros y)).toInt ≤ 0) :
    (0#64).toNat * 2 ^ 256 + x3.toNat * 2 ^ 192 + x2.toNat * 2 ^ 128 + x1.toNat * 2 ^ 64 + x0.toNat =
      (words x0 x1 x2 x3).toNat * 2 ^ ((BitVec.ofNat 32 (CIL.leadingZeros y) &&& 63#32).toNat % 64) := by
  obtain ⟨lt, -, -⟩ := leadingZeros_norm y nz
  have key : ∀ k : Fin 64, (BitVec.ofNat 32 k.val).toInt ≤ 0 → k.val = 0 := by decide +kernel
  rw [show CIL.leadingZeros y = 0 from key ⟨_, lt⟩ shifted,
    show (BitVec.ofNat 32 0 &&& 63#32).toNat % 64 = 0 by decide]
  exact unshifted_words x0 x1 x2 x3

/-- With a shift, the five limbs are the dividend shifted left, the bits shifted out on top. The count `64`
    is spelled as the walk spells it, a literal rather than `64#32`, so the leaf's steps match it syntactically. -/
theorem shifted_input (x0 x1 x2 x3 y : BitVec 64) (nz : y ≠ 0)
    (shifted : ¬ (BitVec.ofNat 32 (CIL.leadingZeros y)).toInt ≤ 0) :
    (x3 >>> ((64 - BitVec.ofNat 32 (CIL.leadingZeros y) &&& 63#32).toNat % 64)).toNat * 2 ^ 256 +
        (x3 <<< ((BitVec.ofNat 32 (CIL.leadingZeros y) &&& 63#32).toNat % 64) |||
          x2 >>> ((64 - BitVec.ofNat 32 (CIL.leadingZeros y) &&& 63#32).toNat % 64)).toNat * 2 ^ 192 +
        (x2 <<< ((BitVec.ofNat 32 (CIL.leadingZeros y) &&& 63#32).toNat % 64) |||
          x1 >>> ((64 - BitVec.ofNat 32 (CIL.leadingZeros y) &&& 63#32).toNat % 64)).toNat * 2 ^ 128 +
        (x1 <<< ((BitVec.ofNat 32 (CIL.leadingZeros y) &&& 63#32).toNat % 64) |||
          x0 >>> ((64 - BitVec.ofNat 32 (CIL.leadingZeros y) &&& 63#32).toNat % 64)).toNat * 2 ^ 64 +
        (x0 <<< ((BitVec.ofNat 32 (CIL.leadingZeros y) &&& 63#32).toNat % 64)).toNat =
      (words x0 x1 x2 x3).toNat * 2 ^ ((BitVec.ofNat 32 (CIL.leadingZeros y) &&& 63#32).toNat % 64) := by
  obtain ⟨lt, -, -⟩ := leadingZeros_norm y nz
  rw [show (64 : BitVec 32) = 64#32 from rfl]
  have pos : 0 < CIL.leadingZeros y := by
    rcases Nat.eq_zero_or_pos (CIL.leadingZeros y) with h | h
    · rw [h] at shifted
      exact absurd (show (BitVec.ofNat 32 0).toInt ≤ 0 by decide) shifted
    · exact h
  rw [shift_back y lt pos, shift_count y lt]
  exact normalise_words x0 x1 x2 x3 _ lt

/-- Four digit steps over the normalised limbs of `x` give the quotient and, shifted back, the remainder
    of `x` by `y`. -/
theorem divide_leaf (x0 x1 x2 x3 y : BitVec 64) (nz : y ≠ 0) (r u3 u2 u1 u0 q3 q2 q1 q0 r3 r2 r1 r0 : BitVec 64)
    (hN : r.toNat * 2 ^ 256 + u3.toNat * 2 ^ 192 + u2.toNat * 2 ^ 128 + u1.toNat * 2 ^ 64 + u0.toNat =
      (words x0 x1 x2 x3).toNat * 2 ^ ((BitVec.ofNat 32 (CIL.leadingZeros y) &&& 63#32).toNat % 64))
    (s3 : DigitStep r u3 q3 r3 (y <<< ((BitVec.ofNat 32 (CIL.leadingZeros y) &&& 63#32).toNat % 64)))
    (s2 : DigitStep r3 u2 q2 r2 (y <<< ((BitVec.ofNat 32 (CIL.leadingZeros y) &&& 63#32).toNat % 64)))
    (s1 : DigitStep r2 u1 q1 r1 (y <<< ((BitVec.ofNat 32 (CIL.leadingZeros y) &&& 63#32).toNat % 64)))
    (s0 : DigitStep r1 u0 q0 r0 (y <<< ((BitVec.ofNat 32 (CIL.leadingZeros y) &&& 63#32).toNat % 64))) :
    (words q0 q1 q2 q3).toNat = (words x0 x1 x2 x3).toNat / y.toNat ∧
      (words (r0 >>> ((BitVec.ofNat 32 (CIL.leadingZeros y) &&& 63#32).toNat % 64)) 0#64 0#64 0#64).toNat =
        (words x0 x1 x2 x3).toNat % y.toNat := by
  obtain ⟨lt, -, hi⟩ := leadingZeros_norm y nz
  have ylt : 0 < y.toNat := by
    rcases Nat.eq_zero_or_pos y.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) nz
    · exact h
  unfold DigitStep at s3 s2 s1 s0
  rw [shift_count y lt] at hN s3 s2 s1 s0 ⊢
  have hD : (y <<< CIL.leadingZeros y).toNat = y.toNat * 2 ^ CIL.leadingZeros y := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hi]
  obtain ⟨e3, -⟩ := s3
  obtain ⟨e2, -⟩ := s2
  obtain ⟨e1, -⟩ := s1
  obtain ⟨e0, b0⟩ := s0
  obtain ⟨hq, hr⟩ := steps_unnormalise _ _ _ ylt _ _ _ _ _ _ _ _ _ _ _ _ _ _ e3 e2 e1 e0 b0 hN hD
  refine ⟨?_, ?_⟩
  · rw [words_toNat, ← hq]
    omega
  · rw [words_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← hr]
    simp

open Lean Elab Tactic in
/-- Logs the main goal's tag and target, for a leaf the proof does not close. -/
elab "div64_probe" : tactic => withMainContext do
  let goal ← getMainGoal
  logInfo m!"{← goal.getTag}: {← instantiateMVars (← goal.getType)}"

open Lean Elab Tactic in
/-- Logs the digit-step hypotheses of the main goal and every hypothesis that tests a bitwise or. -/
elab "div64_hyps" : tactic => withMainContext do
  for d in ← getLCtx do
    let n := d.userName.toString
    let t ← instantiateMVars d.type
    if n == "st1" || n == "st2" || n == "st3" || n == "st4" || (t.find? (·.isConstOf ``HOr.hOr)).isSome then
      logInfo m!"{n} : {t}"

set_option hygiene false in
/-- Closes one digit step of a leaf: a `UDivRem2By1` call's step, or a skipped digit. The test of a skipped
    digit reads the remembered remainder unnormalised, so it is matched again after the steps' normalisation. -/
macro "div64_digit" : tactic => `(tactic| first
  | with_reducible assumption
  | with_reducible exact skip_digit _ _ _ dpos (by with_reducible assumption)
  | with_reducible exact skip_digit' _ _ _ dpos (by with_reducible assumption)
  | with_reducible exact skip_digit _ _ _ dpos (by
      set_option simprocs false in try simp only [BitVec.toNat_ofNat, Nat.zero_mod] at *
      with_reducible assumption)
  | with_reducible exact skip_digit' _ _ _ dpos (by
      set_option simprocs false in try simp only [BitVec.toNat_ofNat, Nat.zero_mod] at *
      with_reducible assumption))

set_option hygiene false in
/-- Closes the normalised-dividend equation of a leaf, for either shift branch. -/
macro "div64_input" : tactic => `(tactic| first
  | with_reducible exact unshifted_input _ _ _ _ _ nonzero shifted
  | with_reducible exact shifted_input _ _ _ _ _ nonzero shifted)

set_option hygiene false in
/-- Closes a leaf: both readbacks are `divide_leaf`'s quotient and remainder. The digit steps and the
    readbacks are first put in the walk's spelling of a remembered remainder, so they match syntactically;
    the dividend equation is elaborated first, so it fixes the limbs the steps are matched against. -/
macro "div64_leaf" : tactic => `(tactic| (
  with_reducible show Confined _ _ _ ∧ _
  have dpos := normalised_pos divisor nonzero
  try have st1 := udiv_digit _ _ _ _ dpos call_1.post.2
  try have st2 := udiv_digit _ _ _ _ dpos call_2.post.2
  try have st3 := udiv_digit _ _ _ _ dpos call_3.post.2
  try have st4 := udiv_digit _ _ _ _ dpos call_4.post.2
  set_option simprocs false in try simp only [BitVec.toNat_ofNat, Nat.zero_mod] at st1
  set_option simprocs false in try simp only [BitVec.toNat_ofNat, Nat.zero_mod] at st2
  set_option simprocs false in try simp only [BitVec.toNat_ofNat, Nat.zero_mod] at st3
  set_option simprocs false in try simp only [BitVec.toNat_ofNat, Nat.zero_mod] at st4
  refine ⟨frameConfined, (), rfl, ?_, ?_⟩ <;> (try dsimp only) <;>
    ((first | rw [frameReadback] | rw [frameReadback_1]); unfold limbBytes;
      refine congrArg (fun v => Except.ok (numberBytes v 32)) ?_; rw [inputValue_words];
      set_option simprocs false in try simp only [BitVec.toNat_ofNat, Nat.zero_mod])
  · exact (divide_leaf _ _ _ _ _ nonzero _ _ _ _ _ _ _ _ _ _ _ _ _ (by div64_input) (by div64_digit)
      (by div64_digit) (by div64_digit) (by div64_digit)).1
  · exact (divide_leaf _ _ _ _ _ nonzero _ _ _ _ _ _ _ _ _ _ _ _ _ (by div64_input) (by div64_digit)
      (by div64_digit) (by div64_digit) (by div64_digit)).2))

set_option hygiene false in
/-- `div64_leaf` with every stage logged and stubbed where it fails. -/
macro "div64_leaf_dbg" : tactic => `(tactic| (
  first | with_reducible show Confined _ _ _ ∧ _ | (div64_probe; sorry)
  try have dpos := normalised_pos divisor nonzero
  try have st1 := udiv_digit _ _ _ _ dpos call_1.post.2
  try have st2 := udiv_digit _ _ _ _ dpos call_2.post.2
  try have st3 := udiv_digit _ _ _ _ dpos call_3.post.2
  try have st4 := udiv_digit _ _ _ _ dpos call_4.post.2
  set_option simprocs false in try simp only [BitVec.toNat_ofNat, Nat.zero_mod] at st1
  set_option simprocs false in try simp only [BitVec.toNat_ofNat, Nat.zero_mod] at st2
  set_option simprocs false in try simp only [BitVec.toNat_ofNat, Nat.zero_mod] at st3
  set_option simprocs false in try simp only [BitVec.toNat_ofNat, Nat.zero_mod] at st4
  try div64_hyps
  first | refine ⟨frameConfined, (), rfl, ?_, ?_⟩ | (div64_probe; sorry)
  all_goals (try dsimp only)
  all_goals (first | rw [frameReadback] | rw [frameReadback_1] | (div64_probe; sorry))
  all_goals (first
    | (unfold limbBytes; refine congrArg (fun v => Except.ok (numberBytes v 32)) ?_; rw [inputValue_words])
    | (div64_probe; sorry))
  all_goals (set_option simprocs false in try simp only [BitVec.toNat_ofNat, Nat.zero_mod])
  all_goals div64_probe
  try (first
    | exact (divide_leaf _ _ _ _ _ nonzero _ _ _ _ _ _ _ _ _ _ _ _ _
        (by first | div64_input | (div64_probe; sorry)) (by first | div64_digit | (div64_probe; sorry))
        (by first | div64_digit | (div64_probe; sorry)) (by first | div64_digit | (div64_probe; sorry))
        (by first | div64_digit | (div64_probe; sorry))).1
    | (div64_probe; sorry))
  try (first
    | exact (divide_leaf _ _ _ _ _ nonzero _ _ _ _ _ _ _ _ _ _ _ _ _
        (by first | div64_input | (div64_probe; sorry)) (by first | div64_digit | (div64_probe; sorry))
        (by first | div64_digit | (div64_probe; sorry)) (by first | div64_digit | (div64_probe; sorry))
        (by first | div64_digit | (div64_probe; sorry))).2
    | (div64_probe; sorry))))

bind_entry entry (memory : Memory) (x : Reference) (divisor : BitVec 64) (q remainder : Reference)
    (wellFormed : memory.WellFormed) :=
  Extracted.method0 with [.reference (.address x), .scalar (.i64 divisor), .reference (.address q),
    .reference (.address remainder)] from memory allocating wellFormed

set_option hygiene false in
/-- Steps the body with the kernels' contracts. -/
macro "div64_step" : tactic => `(tactic| cil_contract_steps (snapshots := frame.snapshots)
  [recip_holds, reciprocal2By1, udiv_holds, udivRem2By1, create_holds, createContract, normalised divisor nonzero,
    normalised_pos divisor nonzero, remainder_lt, mod_mod_lt, limbBytes_length _ _ _ _, BitVec.toNat_ofNat, Nat.zero_mod])

set_option hygiene false in
/-- Splits every remaining branch of the body, stopping at goals that run no code. -/
syntax "div64_tree" : tactic
set_option hygiene false in
macro_rules | `(tactic| div64_tree) => `(tactic| first
  | (show ∃ fuel result returned, CIL.Safety.run _ _ _ (ite _ _ _) _ _ _ _ = _ ∧ _
     split <;> div64_step <;> div64_tree)
  | div64_leaf
  | div64_leaf_dbg)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem scalar_correctness : (divideBy64 Extracted.program).Holds Extracted.program 0 := by
  rintro ⟨x, divisor, q, remainder⟩ memory ⟨⟨valid, world⟩, nonzero, apart⟩
  dsimp only at nonzero apart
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

end Int256Proof.DivideBy64Bits

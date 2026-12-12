import UInt256.Safety.MultiplyMethodContract
import Nethermind.Int256.DivRem2By1
import CIL.Safety.FixtureMemory

/-! Extraction-independent contracts for the division kernels, so each extraction that reaches them states
them once and proves them against its own bodies. -/

namespace UInt256Proof.Division
open CIL.Safety UInt256Model.Safety Nethermind.Int256.Division

/-- The bits in a limb: `DivideByPowerOfTwo*` shifts by fewer than this within a limb. -/
abbrev wordBits : Nat := 64

theorem wordBits_eq : wordBits = 64 := rfl

/-- The arguments of `DivideByPowerOfTwo*(in x, int bitShift, out q)`. -/
structure PowerOfTwoInput where
  x : Reference
  shift : BitVec 32
  q : Reference

/-- `DivideByPowerOfTwo{wordBits·(whole+1)}`: `q` is `x` shifted right by `wordBits·whole + bitShift`. -/
def powerOfTwo (whole : Nat) : MethodContract PowerOfTwoInput Unit where
  args i := [.reference (.address i.x), .scalar (.i32 i.shift), .reference (.address i.q)]
  results _ := []
  pre i m := ValidCall m [⟨i.x, 32⟩] [⟨i.q, 32⟩] ∧ i.shift.toNat < wordBits ∧ (whole = 0 → 1 ≤ i.shift.toNat)
  footprint i := [(i.q, 32)]
  post i initial final _ :=
    read final i.q 32 1 = .ok (numberBytes (inputValue initial i.x >>> (wordBits * whole + i.shift.toNat)).toNat 32)

/-- The numerator, divisor and remainder slot of `UDivRem2By1(uh, reciprocal, d, ul, out rem)`. -/
structure UDivInput where
  uh : BitVec 64
  reciprocal : BitVec 64
  d : BitVec 64
  ul : BitVec 64
  rem : Reference

/-- For a normalised divisor above `uh` and its reciprocal: the quotient of `uh·2^64 + ul`, with the
    remainder stored to `rem`. -/
def udivRem2By1 : MethodContract UDivInput CIL.W64 where
  args i := [.scalar (.i64 i.uh), .scalar (.i64 i.reciprocal), .scalar (.i64 i.d), .scalar (.i64 i.ul),
    .reference (.address i.rem)]
  results q := [.scalar (.i64 q)]
  pre i m := m.WellFormed ∧ access m i.rem 8 1 true = .ok () ∧ topBit ≤ i.d.toNat ∧ i.uh.toNat < i.d.toNat ∧
    i.reciprocal = reciprocal i.d
  footprint i := [(i.rem, 8)]
  post i _ final q := read final i.rem 8 1 = .ok (numberBytes ((i.uh.toNat * 2 ^ 64 + i.ul.toNat) % i.d.toNat) 8) ∧
    q.toNat = (i.uh.toNat * 2 ^ 64 + i.ul.toNat) / i.d.toNat

/-- `Reciprocal2By1(d)` for a normalised `d` returns `⌊(2^128 - 1) / d⌋ - 2^64`. -/
def reciprocal2By1 (program : CIL.Program) : MethodContract (BitVec 64) CIL.W64 where
  args d := [.scalar (.i64 d)]
  results v := [.scalar (.i64 v)]
  pre d memory := memory.WellFormed ∧ StaticWorldValid (programStaticDescriptors program) memory ∧
    topBit ≤ d.toNat
  footprint _ := []
  post d _ _ v := v = reciprocal d

/-- `Create(u0, u1, u2, u3)` returns the word with those limbs. -/
def createContract : MethodContract (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) CIL.Value where
  args i := [.scalar (.i64 i.1), .scalar (.i64 i.2.1), .scalar (.i64 i.2.2.1), .scalar (.i64 i.2.2.2)]
  results v := [.scalar v]
  pre _ memory := memory.WellFormed
  footprint _ := []
  post i _ _ v := v = .aggregate (limbBytes i.1 i.2.1 i.2.2.1 i.2.2.2)

/-- `udivRem2By1`'s precondition is met by a normalised divisor above the high word, its reciprocal, and a
    writable 8-byte slot. -/
example : udivRem2By1.pre ⟨5, reciprocal 0x8000000000000001#64, 0x8000000000000001#64, 7, fixtureRef 0⟩
    (fixtureMemory 8 [[]]) :=
  ⟨fixtureMemory_wellFormed 8 _, fixtureMemory_access 8 _ _ 8 true, by decide, by decide, rfl⟩

set_option hygiene false in
/-- Closes one route of `UDivRem2By1`: of the cases of `divRem2By1`, the one whose conditions match the
    route's gives its quotient and remainder, and every other contradicts a route condition. -/
macro "udiv_leaf" : tactic => `(tactic| (
  have spec := divRem2By1_spec uh d ul norm below
  simp only [divRem2By1, correct, BitVec.ofNat_eq_ofNat] at spec
  rw [← hv] at spec
  repeat' (split at spec <;> rename_i condition <;>
    try simp only [BitVec.lt_def, BitVec.le_def, BitVec.not_lt, BitVec.not_le, BitVec.ofNat_eq_ofNat] at condition)
  all_goals first
    | omega
    | (refine ⟨frameConfined, _, rfl, frameReadback.trans ?_, ?_⟩
       · rw [← spec.2] <;> rfl
       · exact spec.1)))

set_option hygiene false in
/-- Splits each remaining branch of `UDivRem2By1` and steps it with `mul` proving `Multiply64`, stopping
    at goals that run no code. -/
syntax "udiv_tree " ident : tactic
set_option hygiene false in
macro_rules | `(tactic| udiv_tree $mul) => `(tactic| first
  | (show ∃ fuel result returned, CIL.Safety.run _ _ _ (ite _ _ _) _ _ _ _ = _ ∧ _
     split <;> (rename_i route; try simp only [BitVec.lt_def, BitVec.le_def, BitVec.not_lt, BitVec.not_le, BitVec.ofNat_eq_ofNat] at route)
       <;> cil_contract_steps (snapshots := frame.snapshots) [$mul:ident, UInt256Proof.Multiply.multiply64]
       <;> udiv_tree $mul)
  | udiv_leaf)

set_option hygiene false in
/-- Proves `udivRem2By1` for the method whose entry binding is `entry`, with `mul` proving `Multiply64`.
    The reciprocal stays a variable through the walk: substituting `reciprocal d` overflows the kernel's
    recursion depth when it checks the walk. -/
syntax "udiv_proof " ident ident : tactic
set_option hygiene false in
macro_rules | `(tactic| udiv_proof $entry $mul) => do
  let checked := Lean.mkIdent (entry.getId ++ `checked)
  `(tactic| (
    rintro ⟨uh, v, d, ul, rem⟩ memory ⟨formed, writable, norm, below, hv⟩
    dsimp only at norm below hv
    have valid : ValidCall memory [] [⟨rem, 8⟩] := ⟨formed, by simp, by simpa using writable⟩
    have enter := $checked memory uh v d ul rem formed
    repeat obtain ⟨_, enter⟩ : ∃ _, _ := enter
    have frame := enter.frame [(rem, 8)]
    cil_contract_steps (snapshots := frame.snapshots) [enter.setup, $mul:ident, UInt256Proof.Multiply.multiply64]
    udiv_tree $mul))

end UInt256Proof.Division

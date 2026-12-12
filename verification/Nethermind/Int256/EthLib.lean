import Nethermind.Int256.Contracts
import EthLib.Base.Proofs.U256
import EthLib.Execution.Evm.Instructions.Arithmetic
import EthLib.Execution.Evm.Instructions.Bitwise
import EthLib.Execution.Evm.Instructions.Comparison

/-!
# The published contracts against EthLib

Each operation of `Nethermind.Int256.Contracts` is the EthLib instruction semantics, on the
operands the EVM passes. `U256` is `BitVec 256` in EthLib, so the words need no conversion.

The shifts take an `int` count. On the counts the EVM can pass, `[0, 256)` after its own range
check, they are SHL and SHR; a count of 256 or more gives 0 in both.
-/

namespace Nethermind.Int256.EthLib

open _root_.EthLib.Base _root_.EthLib.Execution

theorem add_eq : Contracts.add = Contracts.binary Evm.add := rfl

theorem subtract_eq : Contracts.subtract = Contracts.binary Evm.sub := rfl

theorem multiply_eq : Contracts.multiply = Contracts.binary Evm.mul := rfl

theorem and_eq : Contracts.and = Contracts.binary Evm.bitwiseAnd := rfl

theorem or_eq : Contracts.or = Contracts.binary Evm.bitwiseOr := rfl

theorem xor_eq : Contracts.xor = Contracts.binary Evm.bitwiseXor := rfl

theorem not_eq : Contracts.not = Contracts.unary Evm.bitwiseNot := rfl

/-- The carry `AddOverflow` reports is whether ADD wrapped. -/
theorem addOverflow_eq : Contracts.addOverflow =
    Contracts.reporting Evm.add fun left right => decide ((Evm.add left right).toNat < left.toNat) := by
  have carry : (fun left right : U256 => decide (2 ^ 256 ≤ left.toNat + right.toNat)) =
      fun left right => decide ((Evm.add left right).toNat < left.toNat) := by
    funext left right
    simp only [Evm.add, BitVec.toNat_add]
    have := left.isLt; have := right.isLt
    by_cases h : 2 ^ 256 ≤ left.toNat + right.toNat
    · have wrapped : (left.toNat + right.toNat) % 2 ^ 256 < left.toNat := by
        rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega
      simp [h, wrapped]
    · have exact : ¬(left.toNat + right.toNat) % 2 ^ 256 < left.toNat := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp [h, exact]
  exact congrArg (Contracts.reporting Evm.add) carry

/-- The borrow `SubtractUnderflow` reports is LT. -/
theorem subtractUnderflow_eq : Contracts.subtractUnderflow =
    Contracts.reporting Evm.sub fun left right => Evm.lessThan left right = 1 := by
  have borrow : (fun left right : U256 => decide (left.toNat < right.toNat)) =
      fun left right => decide (Evm.lessThan left right = 1) := by
    funext left right; simp only [Evm.lessThan]; split <;> simp_all
  exact congrArg (Contracts.reporting Evm.sub) borrow

/-- Predicates over equivalent relations are the same contract. -/
theorem predicate_congr {relation relation' : U256 → U256 → Prop} [first : DecidableRel relation]
    [second : DecidableRel relation'] (same : ∀ left right, relation left right ↔ relation' left right) :
    Contracts.predicate relation = Contracts.predicate relation' := by
  obtain rfl : relation = relation' := funext fun left => funext fun right => propext (same left right)
  rw [Subsingleton.elim first second]

theorem lessThan_eq : Contracts.lessThan = Contracts.predicate fun left right => Evm.lessThan left right = 1 :=
  predicate_congr fun left right => by simp only [Evm.lessThan]; split <;> simp_all

theorem greaterThan_eq : Contracts.greaterThan = Contracts.predicate fun left right => Evm.greaterThan left right = 1 :=
  predicate_congr fun left right => by simp only [Evm.greaterThan]; split <;> simp_all

theorem equal_eq : Contracts.equal = Contracts.predicate fun left right => Evm.equal left right = 1 :=
  predicate_congr fun left right => by simp only [Evm.equal]; split <;> simp_all

/-- `<=` is the negation of GT, as a compiler lowers it. -/
theorem lessThanOrEqual_eq :
    Contracts.lessThanOrEqual = Contracts.predicate fun left right => Evm.greaterThan left right = 0 :=
  predicate_congr fun left right => by simp only [Evm.greaterThan]; split <;> simp_all <;> omega

/-- `>=` is the negation of LT. -/
theorem greaterThanOrEqual_eq :
    Contracts.greaterThanOrEqual = Contracts.predicate fun left right => Evm.lessThan left right = 0 :=
  predicate_congr fun left right => by simp only [Evm.lessThan]; split <;> simp_all <;> omega

/-- `Int256 <` is SLT. -/
theorem signedLessThan_eq :
    Contracts.signedLessThan = Contracts.predicate fun left right => Evm.signedLessThan left right = 1 :=
  predicate_congr fun left right => by
    simp only [Evm.signedLessThan, U256.toSigned_eq_toInt]; split <;> simp_all

/-- `Int256 >` is SGT. -/
theorem signedGreaterThan_eq :
    Contracts.signedGreaterThan = Contracts.predicate fun left right => Evm.signedGreaterThan left right = 1 :=
  predicate_congr fun left right => by
    simp only [Evm.signedGreaterThan, U256.toSigned_eq_toInt]; split <;> simp_all

/-- `!=` is the negation of EQ. -/
theorem notEqual_eq : Contracts.notEqual = Contracts.predicate fun left right => Evm.equal left right = 0 :=
  predicate_congr fun left right => by simp only [Evm.equal]; split <;> simp_all

/-- `Lsh` is SHL on every count in `[0, 2^31)`. -/
theorem shiftLeft_eq (value : U256) (count : BitVec 32) (nonnegative : 0 ≤ count.toInt) :
    Contracts.shiftLeft value count = Evm.bitwiseShl (BitVec.ofNat 256 count.toNat) value := by
  have small : count.toNat < 2 ^ 32 := count.isLt
  have exact : (BitVec.ofNat 256 count.toNat).toNat = count.toNat := by
    rw [BitVec.toNat_ofNat]; omega
  unfold Contracts.shiftLeft Contracts.shiftCount Evm.bitwiseShl
  simp only [show ¬count.toInt < 0 by omega, ↓reduceIte, exact]
  by_cases below : count.toNat < 256 <;> simp [below]

/-- `Rsh` is SHR on every count in `[0, 2^31)`. -/
theorem shiftRight_eq (value : U256) (count : BitVec 32) (nonnegative : 0 ≤ count.toInt) :
    Contracts.shiftRight value count = Evm.bitwiseShr (BitVec.ofNat 256 count.toNat) value := by
  have small : count.toNat < 2 ^ 32 := count.isLt
  have exact : (BitVec.ofNat 256 count.toNat).toNat = count.toNat := by
    rw [BitVec.toNat_ofNat]; omega
  unfold Contracts.shiftRight Contracts.shiftCount Evm.bitwiseShr
  simp only [show ¬count.toInt < 0 by omega, ↓reduceIte, exact]
  by_cases below : count.toNat < 256 <;> simp [below]

/-- `Int256.RightShift` is SAR on every count in `[0, 2^31)`. -/
theorem arithmeticShiftRight_eq (value : U256) (count : BitVec 32) (nonnegative : 0 ≤ count.toInt) :
    Contracts.arithmeticShiftRight value count = Evm.bitwiseSar (BitVec.ofNat 256 count.toNat) value := by
  have small : count.toNat < 2 ^ 32 := count.isLt
  have exact : (BitVec.ofNat 256 count.toNat).toNat = count.toNat := by
    rw [BitVec.toNat_ofNat]; omega
  unfold Contracts.arithmeticShiftRight Contracts.shiftCount Evm.bitwiseSar
  simp only [show ¬count.toInt < 0 by omega, ↓reduceIte, exact, U256.toSigned_eq_toInt]
  by_cases below : count.toNat < 256
  · simp only [below, ↓reduceIte, U256.fromSigned, ← BitVec.toInt_sshiftRight, BitVec.ofInt_toInt]
  · simp only [below, ↓reduceIte]
    apply BitVec.eq_of_toInt_eq
    have lower := BitVec.le_toInt value
    have upper := BitVec.toInt_lt (x := value)
    rw [BitVec.toInt_sshiftRight]
    split
    · rename_i sign
      rw [show value.toInt >>> 256 = 0 by
        rw [Int.shiftRight_eq_div_pow]; simp only [Nat.reducePow, Nat.reduceSub, Int.reducePow] at *; omega]
      simp
    · rename_i sign
      rw [show value.toInt >>> 256 = -1 by
        rw [Int.shiftRight_eq_div_pow]; simp only [Nat.reducePow, Nat.reduceSub, Int.reducePow] at *; omega]
      simp

/-- `Divide` is DIV: a BitVec quotient by zero is 0, as DIV's is. -/
theorem divide_eq : Contracts.divide = Contracts.nonzeroBinary Evm.div := by
  unfold Contracts.divide
  congr
  funext dividend divisor
  unfold Evm.div
  split
  · rename_i zero; subst zero; simp
  · exact BitVec.eq_of_toNat_eq (by
      simp [BitVec.toNat_udiv, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) dividend.isLt)])

/-- Two operations that agree on every nonzero divisor give interchangeable `nonzeroBinary` contracts. -/
theorem nonzeroBinary_refines {f g : BitVec 256 → BitVec 256 → BitVec 256}
    (agree : ∀ x y, y ≠ 0 → f x y = g x y) :
    (Contracts.nonzeroBinary f).Refines (Contracts.nonzeroBinary g) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ permitted => permitted,
    fun _ _ _ entry member => ⟨entry, member, CIL.Safety.Within.refl entry⟩,
    fun _ _ _ _ ⟨_, nonzero⟩ _ post => by
      simp only [Contracts.nonzeroBinary] at post ⊢
      rw [post, agree _ _ nonzero]⟩

/-- Two operations that agree on every nonzero modulus give interchangeable `nonzeroTernary` contracts. -/
theorem nonzeroTernary_refines {f g : BitVec 256 → BitVec 256 → BitVec 256 → BitVec 256}
    (agree : ∀ x y m, m ≠ 0 → f x y m = g x y m) :
    (Contracts.nonzeroTernary f).Refines (Contracts.nonzeroTernary g) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ permitted => permitted,
    fun _ _ _ entry member => ⟨entry, member, CIL.Safety.Within.refl entry⟩,
    fun _ _ _ _ ⟨_, nonzero⟩ _ post => by
      simp only [Contracts.nonzeroTernary] at post ⊢
      rw [post, agree _ _ _ nonzero]⟩

/-- `Mod` is MOD wherever the method returns: a BitVec remainder by zero is the dividend, MOD's is 0,
    and the method throws there. -/
theorem modulo_refines : Contracts.modulo.Refines (Contracts.nonzeroBinary Evm.mod) :=
  nonzeroBinary_refines fun x y nonzero => by
    unfold Evm.mod
    rw [if_neg nonzero]
    exact BitVec.eq_of_toNat_eq (by
      simp [BitVec.toNat_umod, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.isLt)])

/-- `AddMod` is ADDMOD on a nonzero modulus. -/
theorem addMod_refines : Contracts.addMod.Refines (Contracts.nonzeroTernary Evm.addmod) :=
  nonzeroTernary_refines fun _ _ _ nonzero => by
    unfold Evm.addmod
    rw [if_neg nonzero]

/-- `MultiplyMod` is MULMOD on a nonzero modulus. -/
theorem mulMod_refines : Contracts.mulMod.Refines (Contracts.nonzeroTernary Evm.mulmod) :=
  nonzeroTernary_refines fun _ _ _ nonzero => by
    unfold Evm.mulmod
    rw [if_neg nonzero]

end Nethermind.Int256.EthLib

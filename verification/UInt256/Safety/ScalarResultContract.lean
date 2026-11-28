import CIL
import UInt256.Safety.Calling
import UInt256.Safety.BinaryMethodContract

/-! Read-only UInt256 methods returning one scalar, as LeanCIL `MethodContract`s: the result is a
    function of the initial operands and the footprint is empty, so no caller byte changes. -/

namespace UInt256Model.Safety
open CIL.Safety

/-- Two UInt256 operands passed by reference, in argument order (`this` first for instance methods). -/
structure PairInput where
  left : Reference
  right : Reference

/-- From `CallingConditions` (the operands may overlap) the method returns `operation` of the
    initial operands and changes no caller memory. -/
def readOnlyPair (operation : BitVec 256 → BitVec 256 → CIL.Value) (program : CIL.Program) :
    MethodContract PairInput CIL.Value where
  args input := [.reference (.address input.left), .reference (.address input.right)]
  results value := [.scalar value]
  pre input memory := CallingConditions program memory [input.left, input.right] []
  footprint _ := []
  post input initial _ value := value = operation (inputValue initial input.left) (inputValue initial input.right)

/-- A UInt256 operand by reference and a scalar or by-value operand. -/
structure ScalarInput (α : Type) where
  input : Reference
  scalar : α

/-- As `readOnlyPair` with one operand passed as the encoded scalar; argument order is part of the contract. -/
def readOnlyScalar {α : Type} (scalarFirst : Bool) (encode : α → CIL.Value)
    (operation : BitVec 256 → α → CIL.Value) (program : CIL.Program) : MethodContract (ScalarInput α) CIL.Value where
  args input := if scalarFirst then [.scalar (encode input.scalar), .reference (.address input.input)]
    else [.reference (.address input.input), .scalar (encode input.scalar)]
  results value := [.scalar value]
  pre input memory := CallingConditions program memory [input.input] []
  footprint _ := []
  post input initial _ value := value = operation (inputValue initial input.input) input.scalar

/-- A UInt256 passed by value, as the aggregate argument its 32 little-endian bytes form. -/
def valueEncoding (value : BitVec 256) : CIL.Value := .aggregate (numberBytes value.toNat 32)

/-- Both operands passed by value: the method returns `operation` of them and changes no caller memory. -/
def scalarValue {α : Type} (encode : α → CIL.Value) (operation : α → BitVec 256 → CIL.Value)
    (program : CIL.Program) : MethodContract (α × BitVec 256) CIL.Value where
  args input := [.scalar (encode input.1), .scalar (.aggregate (numberBytes input.2.toNat 32))]
  results value := [.scalar value]
  pre _ memory := CallingConditions program memory [] []
  footprint _ := []
  post input _ _ value := value = operation input.1 input.2

/-- A run returning another scalar refutes the contract. -/
theorem readOnlyPair_refuted {operation : BitVec 256 → BitVec 256 → CIL.Value} {program : CIL.Program}
    {method : Nat} (fuel : Nat) (memory : Memory) (left right : Reference) (actual : CIL.Value)
    (call : CallingConditions program memory [left, right] [])
    (observed : (invoke program fuel method [.reference (.address left), .reference (.address right)] memory).map
      Prod.snd = .ok [.scalar actual])
    (different : actual ≠ operation (inputValue memory left) (inputValue memory right)) :
    (readOnlyPair operation program).Refuted program method := by
  cases ran : invoke program fuel method [.reference (.address left), .reference (.address right)] memory with
  | error _ => simp [ran, Except.map] at observed
  | ok outcome =>
    simp only [ran, Except.map, Except.ok.injEq] at observed
    exact .of_return (input := ⟨left, right⟩) call ran fun ⟨_, out, values, post⟩ => by
      simp only [readOnlyPair, observed, List.cons.injEq, Value.scalar.injEq, and_true] at values
      exact different (values ▸ post)

theorem readOnlyScalar_refuted {α : Type} {scalarFirst : Bool} {encode : α → CIL.Value}
    {operation : BitVec 256 → α → CIL.Value} {program : CIL.Program} {method : Nat} (fuel : Nat)
    (memory : Memory) (input : Reference) (scalar : α) (actual : CIL.Value)
    (call : CallingConditions program memory [input] [])
    (observed : (invoke program fuel method (if scalarFirst then [.scalar (encode scalar), .reference (.address input)]
      else [.reference (.address input), .scalar (encode scalar)]) memory).map
      Prod.snd = .ok [.scalar actual])
    (different : actual ≠ operation (inputValue memory input) scalar) :
    (readOnlyScalar scalarFirst encode operation program).Refuted program method := by
  cases ran : invoke program fuel method (if scalarFirst then [.scalar (encode scalar), .reference (.address input)]
      else [.reference (.address input), .scalar (encode scalar)]) memory with
  | error _ => simp [ran, Except.map] at observed
  | ok outcome =>
    simp only [ran, Except.map, Except.ok.injEq] at observed
    exact .of_return (input := ⟨input, scalar⟩) call ran fun ⟨_, out, values, post⟩ => by
      simp only [readOnlyScalar, observed, List.cons.injEq, Value.scalar.injEq, and_true] at values
      exact different (values ▸ post)

theorem scalarValue_refuted {α : Type} {encode : α → CIL.Value} {operation : α → BitVec 256 → CIL.Value}
    {program : CIL.Program} {method : Nat} (fuel : Nat) (memory : Memory) (scalar : α) (value : BitVec 256)
    (actual : CIL.Value) (call : CallingConditions program memory [] [])
    (observed : (invoke program fuel method [.scalar (encode scalar), .scalar (.aggregate (numberBytes value.toNat 32))]
      memory).map Prod.snd = .ok [.scalar actual])
    (different : actual ≠ operation scalar value) :
    (scalarValue encode operation program).Refuted program method := by
  cases ran : invoke program fuel method [.scalar (encode scalar), .scalar (.aggregate (numberBytes value.toNat 32))]
    memory with
  | error _ => simp [ran, Except.map] at observed
  | ok outcome =>
    simp only [ran, Except.map, Except.ok.injEq] at observed
    exact .of_return (input := (scalar, value)) call ran fun ⟨_, out, values, post⟩ => by
      simp only [scalarValue, observed, List.cons.injEq, Value.scalar.injEq, and_true] at values
      exact different (values ▸ post)

/-- The contracts read the program only through its static descriptors, so each follows the
    program to any profile that agrees on the flags the program reads. -/
theorem readOnlyPair_reprofile {operation : BitVec 256 → BitVec 256 → CIL.Value} {program : CIL.Program}
    {method : Nat} {q : CIL.FeatureProfile} (p : CIL.FeatureProfile) (uniform : ∀ body ∈ program, body.profile = p)
    (agreement : program.ProfileAgreement p q) (holds : (readOnlyPair operation program).Holds program method) :
    (readOnlyPair operation (CIL.reprofile program q)).Holds (CIL.reprofile program q) method := by
  have same : readOnlyPair operation (CIL.reprofile program q) = readOnlyPair operation program := by
    simp only [readOnlyPair, CallingConditions, programStaticDescriptors_reprofile]
  rw [same]
  exact holds.reprofile p uniform agreement

theorem readOnlyScalar_reprofile {α : Type} {scalarFirst : Bool} {encode : α → CIL.Value}
    {operation : BitVec 256 → α → CIL.Value} {program : CIL.Program} {method : Nat} {q : CIL.FeatureProfile}
    (p : CIL.FeatureProfile) (uniform : ∀ body ∈ program, body.profile = p) (agreement : program.ProfileAgreement p q)
    (holds : (readOnlyScalar scalarFirst encode operation program).Holds program method) :
    (readOnlyScalar scalarFirst encode operation (CIL.reprofile program q)).Holds (CIL.reprofile program q) method := by
  have same : readOnlyScalar scalarFirst encode operation (CIL.reprofile program q) =
      readOnlyScalar scalarFirst encode operation program := by
    simp only [readOnlyScalar, CallingConditions, programStaticDescriptors_reprofile]
  rw [same]
  exact holds.reprofile p uniform agreement

theorem scalarValue_reprofile {α : Type} {encode : α → CIL.Value} {operation : α → BitVec 256 → CIL.Value}
    {program : CIL.Program} {method : Nat} {q : CIL.FeatureProfile} (p : CIL.FeatureProfile)
    (uniform : ∀ body ∈ program, body.profile = p) (agreement : program.ProfileAgreement p q)
    (holds : (scalarValue encode operation program).Holds program method) :
    (scalarValue encode operation (CIL.reprofile program q)).Holds (CIL.reprofile program q) method := by
  have same : scalarValue encode operation (CIL.reprofile program q) = scalarValue encode operation program := by
    simp only [scalarValue, CallingConditions, programStaticDescriptors_reprofile]
  rw [same]
  exact holds.reprofile p uniform agreement

/-- The value of four limbs, so limb facts reduce to linear arithmetic. -/
theorem words_toNat (w0 w1 w2 w3 : BitVec 64) :
    (words w0 w1 w2 w3).toNat = w0.toNat + 2 ^ 64 * (w1.toNat + 2 ^ 64 * (w2.toNat + 2 ^ 64 * w3.toNat)) := by
  simp only [words, append_toNat]; omega

/-- A narrowed Boolean return keeps a 0/1 word. -/
theorem extend_flag (p : Prop) [Decidable p] :
    CIL.NarrowKind.unsigned8.extend (if p then (1 : BitVec 32) else 0) = if p then 1 else 0 := by
  split <;> rfl

theorem extend_flag' (p : Prop) [Decidable p] :
    CIL.NarrowKind.unsigned8.extend (if p then 1#32 else 0#32) = if p then 1 else 0 := by
  split <;> rfl

/-- Limbwise equality is equality of the four-limb value. -/
theorem words_eq_iff (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) :
    words a0 a1 a2 a3 = words b0 b1 b2 b3 ↔ a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  have := a0.isLt; have := a1.isLt; have := a2.isLt; have := a3.isLt
  have := b0.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt
  rw [← BitVec.toNat_inj, words_toNat, words_toNat]
  simp only [← BitVec.toNat_inj]
  omega

/-- Calling conditions do not depend on the order of the inputs. -/
theorem CallingConditions.swap {program : CIL.Program} {memory : Memory} {a b : Reference}
    (call : CallingConditions program memory [a, b] []) : CallingConditions program memory [b, a] [] :=
  ⟨call.1.mono (fun view member => by
    simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    exact member.symm) (by simp), call.2⟩

/-- conv.i8 of an int32 word, in the form the stepper leaves it. -/
theorem sext_struct (x : BitVec 32) :
    ({ toFin := Fin.ofNat (2 ^ 64) (x.toInt % Int.ofNat (2 ^ 64)).toNat } : BitVec 64) = x.signExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.signExtend, BitVec.toNat_ofInt]
  apply Nat.mod_eq_of_lt
  have literal : Int.ofNat (2 ^ 64) = 18446744073709551616 := rfl
  have h := Int.emod_lt_of_pos x.toInt (b := Int.ofNat (2 ^ 64)) (by decide)
  have h2 := Int.emod_nonneg x.toInt (b := Int.ofNat (2 ^ 64)) (by decide)
  rw [literal] at h h2 ⊢
  omega

/-- conv.u8 of a uint32 word, in the form the stepper leaves it. -/
theorem zext_struct (x : BitVec 32) :
    ({ toFin := Fin.ofNat (2 ^ 64) x.toNat } : BitVec 64) = x.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [Fin.val_ofNat]

theorem signExtend64_toInt (x : BitVec 32) : (x.signExtend 64).toInt = x.toInt :=
  BitVec.toInt_signExtend_of_le (by decide)

/-- A zero-extended uint32 is a non-negative int64. -/
theorem setWidth64_toInt (x : BitVec 32) : (x.setWidth 64).toInt = (x.toNat : Int) := by
  have := x.isLt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  split <;> omega

theorem flag_eq_zero (p : Prop) [Decidable p] : ((if p then (1 : BitVec 32) else 0) = 0) ↔ ¬p := by
  split <;> simp_all

/-- Caller bytes, and so input values, survive storage changes that keep their allocation. -/
theorem inputValue_below {watermark : Nat} {before after : Memory} (below : MemoryBelow watermark before after)
    {reference : Reference} (old : reference.allocation < watermark) :
    inputValue after reference = inputValue before reference := by
  unfold inputValue
  simp only [below.cells _ old]

end UInt256Model.Safety

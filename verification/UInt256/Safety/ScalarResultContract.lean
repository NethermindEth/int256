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

/-- The reference and the encoded scalar in declared order. -/
def orderedArguments (scalarFirst : Bool) (input : Reference) (scalar : CIL.Value) : List Value :=
  if scalarFirst then [.scalar scalar, .reference (.address input)] else [.reference (.address input), .scalar scalar]

/-- As `readOnlyPair` with one operand passed as the encoded scalar; argument order is part of the contract. -/
def readOnlyScalar {α : Type} (scalarFirst : Bool) (encode : α → CIL.Value)
    (operation : BitVec 256 → α → CIL.Value) (program : CIL.Program) : MethodContract (ScalarInput α) CIL.Value where
  args input := orderedArguments scalarFirst input.input (encode input.scalar)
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
    (observed : (invoke program fuel method (orderedArguments scalarFirst input (encode scalar)) memory).map
      Prod.snd = .ok [.scalar actual])
    (different : actual ≠ operation (inputValue memory input) scalar) :
    (readOnlyScalar scalarFirst encode operation program).Refuted program method := by
  cases ran : invoke program fuel method (orderedArguments scalarFirst input (encode scalar)) memory with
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

/-- Calling conditions do not depend on the order of the inputs. -/
theorem CallingConditions.swap {program : CIL.Program} {memory : Memory} {a b : Reference}
    (call : CallingConditions program memory [a, b] []) : CallingConditions program memory [b, a] [] :=
  ⟨call.1.mono (fun view member => by
    simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    exact member.symm) (by simp), call.2⟩

end UInt256Model.Safety

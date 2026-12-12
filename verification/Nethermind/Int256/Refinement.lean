import Nethermind.Int256.Contracts
import UInt256.Safety.AddSubtractMethodContract
import UInt256.Safety.BitwiseContract
import UInt256.Safety.ScalarResultContract
import UInt256.Safety.ShiftMethodContract

/-!
# From the gate contracts to the published contracts

Each gate proves a contract stated against its own extracted program. For a program with no
static fields, the published contract in `Nethermind.Int256.Contracts` follows from it: the
arguments, footprint and results are the same, the precondition is the same with the program's
empty static list substituted, and the word an input holds is read the same way.
-/

namespace Nethermind.Int256.Refinement

open CIL.Safety UInt256Model.Safety
open Nethermind.Int256.Contracts (word wordBytes Calling)

/-- A contract follows from another over a translated input with the same arguments, a weaker
    precondition, the same footprint and a stronger postcondition. -/
theorem holds_transport {Input Input' Output Output' : Type}
    {internal : MethodContract Input Output} {exported : MethodContract Input' Output'}
    {program : CIL.Program} {method : Nat} (holds : internal.Holds program method)
    (input : Input' → Input) (output : Output → Output')
    (args : ∀ i, internal.args (input i) = exported.args i)
    (results : ∀ i initial final o, internal.post (input i) initial final o →
      internal.results o = exported.results (output o))
    (pre : ∀ i m, exported.pre i m → internal.pre (input i) m)
    (footprint : ∀ i, internal.footprint (input i) = exported.footprint i)
    (post : ∀ i initial final o, exported.pre i initial →
      internal.post (input i) initial final o → exported.post i initial final (output o)) :
    exported.Holds program method := by
  intro i initial permitted
  obtain ⟨fuel, ⟨final, values⟩, invoked, framed, out, encoded, satisfied⟩ :=
    holds (input i) initial (pre i initial permitted)
  refine ⟨fuel, (final, values), ?_, ?_, output out, ?_, post i initial final out permitted satisfied⟩
  · rw [← args]; exact invoked
  · rw [← footprint]; exact framed
  · rw [← results i initial final out satisfied]; exact encoded

/-- The published reading of a word is the gates' `inputValue`. -/
theorem word_eq (memory : Memory) (reference : Reference) : word memory reference = inputValue memory reference := by
  unfold word inputValue UInt256Model.byteValue
  rw [byteNumber_snapshot (fun offset => (memory.cells reference.allocation offset).bits) reference.offset 32]

theorem wordBytes_eq (value : BitVec 256) : wordBytes value = numberBytes value.toNat 32 := rfl

/-- The published calling conditions give the gates' ones for a program with no static fields. -/
theorem calling {program : CIL.Program} (statics : programStaticDescriptors program = [])
    {memory : Memory} {inputs outputs : List Reference} (call : Calling memory inputs outputs) :
    CallingConditions program memory inputs outputs := by
  rw [CallingConditions, statics]
  exact call

theorem binary {program : CIL.Program} {method : Nat} (statics : programStaticDescriptors program = [])
    {operation : BitVec 256 → BitVec 256 → BitVec 256} (holds : (wrappingBinary operation program).Holds program method) :
    (Contracts.binary operation).Holds program method :=
  holds_transport holds (fun i => ⟨i.left, i.right, i.output⟩) id (fun _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ _ call => calling statics call) (fun _ => rfl)
    (fun _ _ _ _ _ post => by simpa only [Contracts.binary, wrappingBinary, word_eq, wordBytes_eq] using post)

theorem reporting {program : CIL.Program} {method : Nat} (statics : programStaticDescriptors program = [])
    {operation : BitVec 256 → BitVec 256 → BitVec 256} {flag : BitVec 256 → BitVec 256 → Bool}
    (holds : (reportingBinary operation flag program).Holds program method) :
    (Contracts.reporting operation flag).Holds program method :=
  holds_transport holds (fun i => ⟨i.left, i.right, i.output⟩) (fun value => decide (value = 1))
    (fun _ => rfl)
    (fun _ _ _ _ ⟨value, _⟩ => by
      simp only [reportingBinary, Contracts.reporting] at value ⊢
      rw [value]; split <;> simp)
    (fun _ _ call => calling statics call) (fun _ => rfl)
    (fun _ _ _ _ _ ⟨value, post⟩ => by
      simp only [Contracts.reporting, word_eq, wordBytes_eq]
      refine ⟨?_, post⟩
      rw [value]; split <;> simp_all)

theorem unary {program : CIL.Program} {method : Nat} (statics : programStaticDescriptors program = [])
    {operation : BitVec 256 → BitVec 256} (holds : (wrappingUnary operation program).Holds program method) :
    (Contracts.unary operation).Holds program method :=
  holds_transport holds (fun i => ⟨i.input, i.output⟩) id (fun _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ _ call => calling statics call) (fun _ => rfl)
    (fun _ _ _ _ _ post => by simpa only [Contracts.unary, wrappingUnary, word_eq, wordBytes_eq] using post)

theorem shiftLeft_eq (value : BitVec 256) (count : BitVec 32) :
    Contracts.shiftLeft value count = UInt256Proof.Shift.result .left value count := rfl

theorem shiftRight_eq (value : BitVec 256) (count : BitVec 32) :
    Contracts.shiftRight value count = UInt256Proof.Shift.result .right value count := rfl

theorem shift {program : CIL.Program} {method : Nat} (statics : programStaticDescriptors program = [])
    {direction : UInt256Proof.Shift.Direction} (holds : (shiftOut direction program).Holds program method) :
    (Contracts.shift (UInt256Proof.Shift.result direction)).Holds program method :=
  holds_transport holds (fun i => ⟨i.input, i.count, i.output⟩) id (fun _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ _ call => calling statics call) (fun _ => rfl)
    (fun _ _ _ _ _ post => by simpa only [Contracts.shift, shiftOut, word_eq, wordBytes_eq] using post)

theorem predicate {program : CIL.Program} {method : Nat} (statics : programStaticDescriptors program = [])
    {relation : BitVec 256 → BitVec 256 → Prop} [DecidableRel relation]
    (holds : (readOnlyPair (fun a b => .i32 (if relation a b then 1 else 0)) program).Holds program method) :
    (Contracts.predicate relation).Holds program method :=
  holds_transport holds (fun i => ⟨i.left, i.right⟩) (fun value => decide (value = .i32 1))
    (fun _ => rfl)
    (fun _ _ _ _ post => by
      simp only [readOnlyPair, Contracts.predicate] at post ⊢
      rw [post]; split <;> simp)
    (fun _ _ call => calling statics call) (fun _ => rfl)
    (fun _ _ _ _ _ post => by
      simp only [readOnlyPair] at post
      simp only [Contracts.predicate, word_eq]
      rw [post]; split <;> simp_all)

end Nethermind.Int256.Refinement

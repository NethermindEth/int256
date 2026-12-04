import UInt256.Safety.Calling
import CIL.Safety.MemoryLemmas
import CIL.Safety.StaticWorld

/-! Concrete caller memories for fixture witnesses, whose calling conditions reduce to one decidable check. -/

namespace UInt256Model.Safety

open CIL.Safety

/-- Allocations numbered by list position, the given views and cells, and no static bindings or pools. -/
def fixtureMemory (allocations : List Allocation) (views : List View)
    (cells : AllocationId → Nat → Cell) : Memory where
  allocations id := allocations[id]?
  cells := cells
  views := views
  nextIdentity := allocations.length

/-- One readable and writable caller-stack allocation of `size` bytes, initialized to `bytes` and zero elsewhere. -/
def callerMemory (size : Nat) (bytes : List (Nat × BitVec 8)) : Memory :=
  fixtureMemory [{kind := .callerStack, layout := {size, alignment := 1}}] [⟨0, 0, size, true, true⟩]
    fun id offset => ⟨if id = 0 then (bytes.lookup offset).getD 0 else 0, true⟩

/-- The decidable form of `CallingConditions` on a fixture memory. -/
def FixtureCallable (program : CIL.Program) (allocations : List Allocation) (views : List View)
    (cells : AllocationId → Nat → Cell) (inputs outputs : List Reference) : Bool :=
  allocations.all Allocation.valid &&
    views.all (fun view => (allocations[view.allocation]?).any fun allocation =>
      decide (view.start + view.length ≤ allocation.layout.size)) &&
    inputs.all (fun input => (read (fixtureMemory allocations views cells) input 32 1).toBool) &&
    outputs.all (fun output => (access (fixtureMemory allocations views cells) output 32 1 true).toBool) &&
    decide (∀ descriptor ∈ programStaticDescriptors program,
      descriptor.bytes.length < nativeLimit ∧ 0 < descriptor.alignment) &&
    decide (∀ left ∈ programStaticDescriptors program, ∀ right ∈ programStaticDescriptors program,
      left.identity = right.identity → left = right)

theorem fixtureMemory_call {program : CIL.Program} {allocations : List Allocation} {views : List View}
    {cells : AllocationId → Nat → Cell} {inputs outputs : List Reference}
    (checks : FixtureCallable program allocations views cells inputs outputs = true) :
    CallingConditions program (fixtureMemory allocations views cells) inputs outputs := by
  simp only [FixtureCallable, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at checks
  obtain ⟨⟨⟨⟨⟨valid, covered⟩, readable⟩, writable⟩, fits⟩, identities⟩ := checks
  refine ⟨⟨{ allocations := ?_, slots := ?_, views := ?_, pools := fun _ member => nomatch member }, ?_, ?_⟩,
    empty_static_world_valid _ _ fits identities rfl⟩
  · intro id allocation present
    obtain ⟨bound, rfl⟩ := List.getElem?_eq_some_iff.mp present
    exact ⟨bound, (allocation_valid_iff _).mp (valid _ (List.getElem_mem bound))⟩
  · intro _ _ _ held
    nomatch held
  · intro view member
    have fits := covered view member
    cases present : allocations[view.allocation]? with
    | none => simp [present] at fits
    | some allocation => exact ⟨allocation, present, by simpa [present] using fits⟩
  · intro view member
    obtain ⟨input, inputMember, rfl⟩ := List.mem_map.mp member
    have ok := readable input inputMember
    cases read_result : read (fixtureMemory allocations views cells) input 32 1 with
    | ok bytes => exact ⟨bytes, read_result⟩
    | error _ => simp [read_result, Except.toBool] at ok
  · intro view member
    obtain ⟨output, outputMember, rfl⟩ := List.mem_map.mp member
    have ok := writable output outputMember
    cases access_result : access (fixtureMemory allocations views cells) output 32 1 true with
    | ok _ => exact access_result
    | error _ => simp [access_result, Except.toBool] at ok

end UInt256Model.Safety

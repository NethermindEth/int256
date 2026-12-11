import Extracted
import UInt256.Safety.MultiplyMethodContract
import Nethermind.Int256.Reciprocal

namespace Int256Proof.Reciprocal2By1
open CIL.Safety UInt256Model.Safety UInt256Proof.Multiply Nethermind.Int256.Division

/-- `ReciprocalSeedTable`'s 256 entries, `seed (256 + i)`, each as its 4 little-endian bytes. -/
def seedBytes : List (BitVec 8) :=
  (List.range 256).flatMap fun i => numberBytes (seed (256 + i)) 4

/-- `get_ReciprocalSeedTable` returns a span of 256 `uint`s over static data reading back
    `seedBytes`, keeping the static world. -/
def seedTable (program : CIL.Program) : MethodContract Unit Reference where
  args _ := []
  results reference := [.span (.address reference) 256]
  pre _ memory := memory.WellFormed ∧ StaticWorldValid (programStaticDescriptors program) memory
  footprint _ := []
  post _ _ final reference := final.WellFormed ∧
    StaticWorldValid (programStaticDescriptors program) final ∧ read final reference 1024 1 = .ok seedBytes

/-- `Reciprocal2By1(d)` for a normalised `d` returns `⌊(2^128 - 1) / d⌋ - 2^64`. -/
def reciprocal2By1 (program : CIL.Program) : MethodContract (BitVec 64) CIL.W64 where
  args d := [.scalar (.i64 d)]
  results v := [.scalar (.i64 v)]
  pre d memory := memory.WellFormed ∧ StaticWorldValid (programStaticDescriptors program) memory ∧
    2 ^ 63 ≤ d.toNat
  footprint _ := []
  post d _ final v := final.WellFormed ∧ StaticWorldValid (programStaticDescriptors program) final ∧
    v = reciprocal d

theorem createSpan_static {memory : Memory} {descriptor : CIL.StaticDescriptor}
    {reference : Reference} (width : Nat) (rest : List Value)
    (valid : StaticBindingValid memory descriptor reference) (positive : 0 < width)
    (divides : descriptor.bytes.length % width = 0) (aligned : descriptor.alignment % width = 0)
    (count : Nat) (counted : descriptor.bytes.length / width = count) :
    memoryInstruction (.createSpan width) (.reference (.address reference) :: rest) memory =
      .ok (memory, .span (.address reference) count :: rest) := by
  subst counted
  obtain ⟨offset, allocation, present, live, kind, size, alignment, -⟩ := valid
  simp [memoryInstruction, unspecifiedOperands, Value.hasUnspecified, staticSpanInstruction,
    checkedAt, liveAllocation, present, live, kind, size, alignment, offset, positive, divides,
    aligned, staticSpanAligned, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure,
    CIL.MemoryOp.argumentCount]

bind_method tableIndex tableBody :=
  "System.ReadOnlySpan`1<System.UInt32> Nethermind.Int256.UInt256::get_ReciprocalSeedTable()"

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem table_holds : (seedTable Extracted.program).Holds Extracted.program tableIndex := by
  rintro ⟨⟩ memory ⟨formed, world⟩
  have sites := program_static_sites_valid Extracted.program tableIndex tableBody tableIndex.found
  obtain ⟨after, ref, resolved, nextWorld, binding⟩ := staticReference_valid_result _ _ memory formed
    world (sites _ (List.mem_of_getElem? (i := 0) rfl)) (by intro h; cases h)
  have created := createSpan_static 4 [] binding (by decide) (by decide +kernel) (by decide +kernel) 256
    (by decide +kernel)
  have referenceFormed := binding.reference_valid
  cil_contract_steps [tableIndex.found, resolved, created, referenceFormed]
  refine ⟨Confined.ofMemoryBelow (staticReference_preserves_memory_below _ _ _ _ resolved)
      (Nat.le_refl _) (staticReference_nextIdentity_le _ _ _ _ resolved), ref, rfl,
    staticReference_preserves_wellFormed _ _ _ _ formed resolved, nextWorld, ?_⟩
  exact binding.read_of_bytes rfl (by decide +kernel) (by decide +kernel)

bind_method mul64 mul64Body := "System.UInt64 Nethermind.Int256.UInt256::Multiply64(System.UInt64,System.UInt64,System.UInt64&)"

theorem mul64_holds : multiply64.Holds Extracted.program mul64 := by
  rintro ⟨a, b, low⟩ m ⟨formed, writable⟩
  have valid : ValidCall m [] [⟨low, 8⟩] := ⟨formed, by simp, by simpa using writable⟩
  obtain ⟨final, written, stored, readback⟩ := store_word64 (a * b) writable
  cil_contract_steps [stored]
  exact MethodContract.Holds.returns (Confined.write written (by simp [numberBytes_length])) ⟨readback, rfl⟩

set_option maxHeartbeats 4000000 in
theorem scalar_correctness : (reciprocal2By1 Extracted.program).Holds Extracted.program 0 := by
  rintro d memory ⟨formed, world, norm⟩
  cil_contract_steps [table_holds, seedTable, mul64_holds, multiply64]
  sorry

end Int256Proof.Reciprocal2By1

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

/-- `MulHigh(a, b)` returns the high word of the 128-bit product. -/
def mulHigh : MethodContract (CIL.W64 × CIL.W64) CIL.W64 where
  args i := [.scalar (.i64 i.1), .scalar (.i64 i.2)]
  results h := [.scalar (.i64 h)]
  pre _ m := m.WellFormed
  footprint _ := []
  post i _ _ h := h = CIL.WideMultiply.high64 i.1 i.2

bind_method mulHighIndex mulHighBody := "System.UInt64 Nethermind.Int256.UInt256::MulHigh(System.UInt64,System.UInt64)"

bind_entry mulHighEntry (memory : Memory) (a b : CIL.W64) (formed : memory.WellFormed) := mulHighBody
  with [.scalar (.i64 a), .scalar (.i64 b)] from memory allocating formed

set_option maxHeartbeats 4000000 in
theorem mulHigh_holds : mulHigh.Holds Extracted.program mulHighIndex := by
  rintro ⟨a, b⟩ memory formed
  have valid : ValidCall memory [] [] := ⟨formed, by simp, by simp⟩
  have enter := mulHighEntry.checked memory a b formed
  repeat obtain ⟨_, enter⟩ : ∃ _, _ := enter
  have frame := enter.frame []
  cil_contract_steps (snapshots := frame.snapshots) [enter.setup]
  trace_state
  sorry

bind_entry entry (memory : Memory) (d : BitVec 64) (wellFormed : memory.WellFormed) :=
  Extracted.method0 with [.scalar (.i64 d)] from memory allocating wellFormed

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem scalar_correctness : (reciprocal2By1 Extracted.program).Holds Extracted.program 0 := by
  rintro d memory ⟨formed, world, norm⟩
  have valid : ValidCall memory [] [] := ⟨formed, by simp, by simp⟩
  have enter := entry.checked memory d formed
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, entered, enter⟩ := enter
  have frameLength : (entry.frame memory h0 h1 h2 h3 h4 h5 h6 h7 h8).locals.length = 10 := rfl
  have slot9 : (entry.frame memory h0 h1 h2 h3 h4 h5 h6 h7 h8).locals[9]? = some (.span 4 false none) := rfl
  have frame := enter.frame []
  have worldE := enter.staticWorld _ formed world
  cil_contract_steps (snapshots := frame.snapshots) [enter.setup, table_holds, seedTable, worldE]
  have seedRead : read called output 1024 1 = .ok seedBytes := lastCall.post.2.2
  have seedValid : SpanView.validate ⟨.address output, 256, 4, false⟩ called = .ok () :=
    SpanView.validate_of_access (alignment := 1) (writing := false) lastCall.post.1 (read_access seedRead)
      (by decide) (by decide)
  have seedStored : storeLocal called (.span 4 false none) (.span (.address output) 256) =
      .ok (.span 4 false (some ⟨.address output, 256, 4, false⟩), called) := by
    simp [storeLocal, seedValid, Value.hasUnspecified, checkedAt, Except.mapError, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
  trace_state
  sorry

end Int256Proof.Reciprocal2By1

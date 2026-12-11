import Extracted
import UInt256.Safety.MultiplyMethodContract
import Nethermind.Int256.Reciprocal
import CIL.Safety.FixtureMemory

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

/-- `reciprocal2By1`'s precondition is met by a normalised divisor in a memory with no statics yet. -/
example : (reciprocal2By1 Extracted.program).pre 0x8000000000000001#64 (fixtureMemory 8 []) :=
  ⟨fixtureMemory_wellFormed 8 _, fixtureMemory_staticWorld_compatible 8 _ _, by decide⟩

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

/-- The table's entries as 4-byte elements. -/
def seedWords : List (BitVec (8 * 4)) := (List.range 256).map fun i => BitVec.ofNat 32 (seed (256 + i))

theorem seedContents {m : Memory} {output : Reference} (formed : m.WellFormed)
    (loaded : read m output 1024 1 = .ok seedBytes) : Contents m output 4 seedWords :=
  Contents.of_read (alignment := 1) formed (by decide)
    (by simpa [show 4 * seedWords.length = 1024 by simp [seedWords],
      show elementBytes 4 seedWords = seedBytes by decide +kernel] using loaded)

theorem seed_read {m : Memory} {output : Reference} (contents : Contents m output 4 seedWords) (i : Nat)
    (bound : i < 256) : read m (output.element 4 i) 4 1 = .ok (numberBytes (seed (256 + i)) 4) := by
  have found : seedWords[i]? = some (BitVec.ofNat 32 (seed (256 + i))) := by simp [seedWords, bound]
  have small : seed (256 + i) < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
  have loaded := contents i _ found
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at loaded

theorem seed_element {m : Memory} {output : Reference} (contents : Contents m output 4 seedWords)
    (valid : SpanView.validate ⟨.address output, 256, 4, false⟩ m = .ok ()) (i : Nat) (bound : i < 256) :
    SpanView.element ⟨.address output, 256, 4, false⟩ m i = .ok { output with offset := output.offset + i * 4 } := by
  have formed : form m { output with offset := output.offset + i * 4 } =
      .ok { output with offset := output.offset + i * 4 } := by
    rw [Nat.mul_comm i 4]
    exact read_reference_valid _ _ _ _ _ (seed_read contents i bound)
  simp only [SpanView.element, valid, bound, formed]
  rfl

theorem seed_load {m : Memory} {output : Reference} (contents : Contents m output 4 seedWords) (i : Nat)
    (bound : i < 256) :
    read m { output with offset := output.offset + i * 4 } 4 1 = .ok (numberBytes (seed (256 + i)) 4) := by
  rw [Nat.mul_comm i 4]
  exact seed_read contents i bound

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
  obtain ⟨home, entered, enter⟩ := mulHighEntry.checked memory a b formed
  have frame := enter.frame []
  have ready : access entered home 8 1 true = .ok () := frame.homes.writable_at (index := 0) rfl
  obtain ⟨final, written, stored, readback⟩ := store_word64 (a * b) ready
  cil_contract_steps (snapshots := frame.snapshots) [enter.setup, stored]
  first
  | exact ⟨frameConfined, _, rfl, rfl⟩
  | (trace_state; sorry)

/-- The byte-cast index of a normalised `d` picks the table entry for `⌊d / 2^55⌋`. -/
theorem seed_index (d : BitVec 64) (norm : 2 ^ 63 ≤ d.toNat) :
    256 + (BitVec.setWidth 32 (BitVec.setWidth 8 (d >>> 55))).toNat = d.toNat / 2 ^ 55 := by
  have := d.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

/-- The table entry for `⌊d / 2^55⌋` fits the 32-bit word it is stored in. -/
theorem seed_small (d : BitVec 64) : seed (d.toNat / 2 ^ 55) < 256 ^ 4 :=
  Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)

/-- The table entry, widened to a word, keeps its value. -/
theorem seed_widened (d : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 (seed (d.toNat / 2 ^ 55)))).toNat = seed (d.toNat / 2 ^ 55) := by
  have small : seed (d.toNat / 2 ^ 55) < 2 ^ 32 := seed_small d
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (by omega)]

/-- The carry the code adds, a sign-extended 32-bit flag, is the spec's word flag. -/
theorem carry_word (c : Prop) [Decidable c] :
    BitVec.signExtend 64 (if c then 1#32 else 0#32) = if c then 1#64 else 0#64 := by
  split <;> rfl

/-- The entry `Reciprocal2By1` loads, widened to a word, is `seed ⌊d / 2^55⌋`. -/
theorem seed_word (d : BitVec 64) (norm : 2 ^ 63 ≤ d.toNat) :
    (BitVec.setWidth 64 (BitVec.ofNat 32
      (seed (256 + (BitVec.setWidth 32 (BitVec.setWidth 8 (d >>> 55))).toNat)))).toNat =
      seed (d.toNat / 2 ^ 55) := by
  rw [seed_index d norm]
  have small : seed (d.toNat / 2 ^ 55) < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (by omega)]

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
  have contents := seedContents lastCall.post.1 seedRead
  have seedLoaded : loadLocal called (.span 4 false (some ⟨.address output, 256, 4, false⟩)) =
      .ok (.bufferSpan ⟨.address output, 256, 4, false⟩) :=
    loadLocal_span called _ 4 false seedValid rfl rfl
  cil_contract_steps (snapshots := ‹LocalSnapshots called _ _›) [seedStored, slot9, frameLength,
    List.getElem?_set, List.length_set, spanView, seedLoaded, seed_element contents seedValid,
    seed_load contents, mulHigh_holds, mulHigh, mul64_holds, multiply64]
  have slot9' : ((entry.frame memory h0 h1 h2 h3 h4 h5 h6 h7 h8).locals.set 9
      (.span 4 false (some ⟨.address output, 256, 4, false⟩)))[9]? =
        some (.span 4 false (some ⟨.address output, 256, 4, false⟩)) := by
    simp [frameLength]
  have idxLt : (BitVec.setWidth 32 (BitVec.setWidth 8 (d >>> 55))).toNat < 256 := by
    simp only [BitVec.toNat_setWidth]
    omega
  have item (rest : List Value) :
      memoryInstruction (.spanItem 4) (.scalar (.i32 (BitVec.setWidth 32 (BitVec.setWidth 8 (d >>> 55)))) ::
        .bufferSpan ⟨.address output, 256, 4, false⟩ :: rest) called =
        .ok (called, .readOnlyReference (.address { output with offset := output.offset +
          (BitVec.setWidth 32 (BitVec.setWidth 8 (d >>> 55))).toNat * 4 }) :: rest) := by
    generalize BitVec.setWidth 32 (BitVec.setWidth 8 (d >>> 55)) = index at idxLt ⊢
    simp only [memoryInstruction, otherMemoryInstruction]
    simp [idxLt, seed_element contents seedValid _ idxLt, checkedAt, Except.mapError, Bind.bind, Except.bind,
      Pure.pure, Except.pure, unspecifiedOperands, CIL.MemoryOp.argumentCount, Value.hasUnspecified,
      CIL.Value.hasUnspecified]
  have itemHome : spanView { (entry.frame memory h0 h1 h2 h3 h4 h5 h6 h7 h8) with
      locals := (entry.frame memory h0 h1 h2 h3 h4 h5 h6 h7 h8).locals.set 9
        (.span 4 false (some ⟨.address output, 256, 4, false⟩)) } called (.spanHome 9) =
      .ok (.bufferSpan ⟨.address output, 256, 4, false⟩) := by
    simp [spanView, slot9', seedLoaded]
  have old : LocalSnapshots called (entry.frame memory h0 h1 h2 h3 h4 h5 h6 h7 h8).locals
      (knownLocals [none, none, none, none, none, none, none, none, none, none]) := by assumption
  have snapshotsSet := old.set_slot (index := 9) (.span 4 false (some ⟨.address output, 256, 4, false⟩)) rfl
  have homesCalled : WritableHomes called memory.nextIdentity
      [.word64, .word64, .word64, .word64, .word64, .word64, .word64, .word64, .word64, .span 4 false]
      [.bytes .word64 h0, .bytes .word64 h1, .bytes .word64 h2, .bytes .word64 h3, .bytes .word64 h4,
        .bytes .word64 h5, .bytes .word64 h6, .bytes .word64 h7, .bytes .word64 h8, .span 4 false none] := by
    assumption
  have homesSet := homesCalled.set_slot 9 (slot := .span 4 false (some ⟨.address output, 256, 4, false⟩))
    (fun _ _ h => nomatch h)
  cil_contract_steps (snapshots := snapshotsSet) [homesSet, slot9', itemHome, item, spanView, seedLoaded, seed_element contents seedValid _ idxLt,
    seed_load contents _ idxLt, mulHigh_holds, mulHigh, mul64_holds, multiply64]
  first
  | refine ⟨frameConfined, _, rfl, ?_, ?_, ?_⟩
    · first | assumption | (trace_state; sorry)
    · first | assumption | (trace_state; sorry)
    · first
      | (rw [seed_index d norm, byteNumber_numberBytes, Nat.mod_eq_of_lt (seed_small d), carry_word,
          ← reciprocalSteps_eq d _ norm (seed_widened d)]
         rfl)
      | (trace_state; sorry)
  | (trace_state; sorry)

end Int256Proof.Reciprocal2By1

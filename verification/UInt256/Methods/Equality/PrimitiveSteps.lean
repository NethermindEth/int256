import CIL
import CIL.Safety.LoopScaffold
import UInt256.Safety.ScalarResultContract

/-! Tactics and bindings for the primitive equality methods against `readOnlyScalar`. -/

namespace UInt256Model.Safety
open CIL.Safety

/-- A readable 32-byte view denotes the number its bytes encode. -/
theorem equality_inputValue_bytes (memory : Memory) (reference : Reference) :
    inputValue memory reference = BitVec.ofNat 256 (CIL.Safety.byteNumber ((⟨reference, 32⟩ : ArgumentView).bytes memory)) := by
  simp only [inputValue, UInt256Model.byteValue, ArgumentView.bytes]
  rw [byteNumber_snapshot (fun offset => (memory.cells reference.allocation offset).bits) reference.offset 32]

theorem equality_narrow (x : BitVec 256) : x.toNat % 256 ^ 32 = x.toNat :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq x.isLt (by decide))

set_option hygiene false in
/-- `EqualsScalar` ors the four limb xors; zero exactly when the operands are equal. -/
macro "equality_scalar_leaf" : tactic => `(tactic| (
  intro input memory ⟨valid, world⟩
  simp only [List.map, wordView] at valid
  cil_contract_steps []
  refine ⟨Confined.refl _ _, _, rfl, ?_⟩
  show _ = _
  rw [inputValue_words memory input.left, inputValue_words memory input.right]
  simp only [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, words_eq_iff, and_assoc]
  rfl))

set_option hygiene false in
/-- `UInt256(u0, u1, u2, u3)` stores its four limbs in order. -/
macro "equality_word" : tactic => `(tactic| (
  rintro ⟨this, u0, u1, u2, u3⟩ m ⟨formed, writable⟩
  have valid : ValidCall m [] [⟨this, 32⟩] := ⟨formed, by simp, by simpa using writable⟩
  cil_contract_steps []
  obtain ⟨framed, readback⟩ := four_limb_writes written written_1 written_2 written_3 storedCall_3.wellFormed
    (storedCall_3.writable _ (by simp))
  exact ⟨framed, (), rfl, readback⟩))

set_option hygiene false in
/-- The primitive widens into a private local passed to `leaf_holds`; `coreEntry` binds the body. -/
macro "equality_scalar_core" : tactic => `(tactic| (
  intro ⟨this, w⟩ memory ⟨valid, world⟩
  simp only [List.map, wordView] at valid
  obtain ⟨h0, entered, enter⟩ := coreEntry.checked memory this w valid.wellFormed
  have frame := enter.frame []
  have validE := valid.after_enterFrame enter.setup
  have et : form entered this = .ok this := validE.input_formed ⟨this, 32⟩ (by simp)
  cil_contract_steps (snapshots := frame.snapshots) [enter.setup, et]
  cil_contract_construct word_holds word_constructs (fun this => ⟨this, _, _, _, _⟩) []
  case wellFormed => exact validE.wellFormed
  case precondition => exact fun _ _ storage => ⟨storage.formed, storage.writable⟩
  intro temporary updated final _ storage built inv
  have link := (storage.confined_nil built.framed).nil_memoryBelow
  have snap := frame.snapshots.after_below link validE.wellFormed
  have homes := frame.homes
  have formedF := inv.formed
  have hw : access final h0 32 1 true = .ok () :=
    (link.access h0 enter.numeric0.bounded 32 1 true).trans enter.numeric0.writable
  have kept : MemoryBelow memory.nextIdentity memory final :=
    enter.entryMemory.kept.trans (link.weaken enter.entryMemory.grown)
  have validF := validE.after_confined (storage.confined_nil built.framed) inv.formed (by simp)
  cil_contract_steps (snapshots := snap) [enter.setup, hw, leaf_holds]
  rotate_left
  · have readback := write_readback _ _ _ _ _ localWrite
    simp only [numberBytes_length] at readback
    have worldE := enterFrame_preserves_static_world _ _ _ _ _ _ valid.wellFormed world enter.setup
    have worldS := write_preserves_static_world _ _ _ _ _ _ (inv.staticWorld worldE) localWrite
    exact CallingConditions.with_readable_input (program := Extracted.program) (inputs := [this]) (outputs := [])
      ⟨validF, worldS⟩ readback
  have post : output = _ := call.post
  subst post
  cil_contract_steps (snapshots := ‹LocalSnapshots called _ _›) []
  have grows : memory.nextIdentity ≤ storedLocal.nextIdentity :=
    Nat.le_trans (Nat.le_trans enter.entryMemory.grown (storage.confined built.framed).1) localGrown
  refine ⟨((Confined.ofMemoryBelow kept (Nat.le_refl _) grows).trans call.framed).after_leaveFrame ?_, _, rfl, ?_⟩
  · simp only [coreEntry.frame, List.mem_cons, List.not_mem_nil, or_false]
    rintro id (rfl | rfl)
    · exact storage.fresh ▸ enter.entryMemory.grown
    · exact enter.numeric0.fresh
  show _ = _
  have readback := write_readback _ _ _ _ _ localWrite
  simp only [numberBytes_length, limbBytes, byteNumber_numberBytes, localWidth_aggregate_ofNat, equality_narrow]
    at readback
  have homeValue : inputValue storedLocal h0 = BitVec.ofNat 256 w.toNat := by
    rw [inputValue_of_encoded_read readback]
    apply BitVec.eq_of_toNat_eq
    have := w.isLt
    simp [words_toNat]
    omega
  rw [inputValue_below kept (valid.input_bound (input := ⟨this, 32⟩) (by simp)), homeValue]
  simp only [bne_iff_ne, ne_eq, decide_eq_false_iff_not, Decidable.not_not]))

set_option hygiene false in
/-- `EqualsVector` xors the zero-extended primitive into the operand and tests for zero. -/
macro "equality_vector_leaf" : tactic => `(tactic| (
  intro ⟨this, w⟩ memory ⟨valid, world⟩
  simp only [List.map, wordView] at valid
  have inputRead := valid.input_snapshot ⟨this, 32⟩ (by simp)
  cil_contract_steps [inputRead]
  refine ⟨Confined.refl _ _, _, rfl, ?_⟩
  show _ = _
  rw [equality_inputValue_bytes memory this]
  simp only [show ∀ a b : BitVec 256, (a ^^^ b = 0) ↔ a = b from fun _ _ => BitVec.xor_eq_zero_iff,
    BitVec.zeroExtend_eq_setWidth, BitVec.ofNat_toNat, bne_iff_ne, ne_eq, decide_eq_false_iff_not, Decidable.not_not]
  exact congrArg CIL.Value.i32 (ite_congr (propext ⟨Eq.symm, Eq.symm⟩) (fun _ => rfl) (fun _ => rfl))))

set_option hygiene false in
/-- The accelerated body forwards to `leaf_holds` and retires its unused local; `coreEntry` binds it. -/
macro "equality_vector_core" : tactic => `(tactic| (
  intro ⟨this, w⟩ memory ⟨valid, world⟩
  simp only [List.map, wordView] at valid
  obtain ⟨h0, entered, enter⟩ := coreEntry.checked memory this w valid.wellFormed
  have frame := enter.frame []
  have validE := valid.after_enterFrame enter.setup
  have et : form entered this = .ok this := validE.input_formed ⟨this, 32⟩ (by simp)
  have worldE := enterFrame_preserves_static_world _ _ _ _ _ _ valid.wellFormed world enter.setup
  cil_contract_steps (snapshots := frame.snapshots) [enter.setup, et, leaf_holds]
  have post : output = _ := call.post
  subst post
  cil_contract_steps []
  refine ⟨((Confined.ofMemoryBelow enter.entryMemory.kept (Nat.le_refl _) enter.entryMemory.grown).trans
    call.framed).after_leaveFrame ?_, _, rfl, ?_⟩
  · simpa [coreEntry.frame] using enter.numeric0.fresh
  show _ = _
  rw [inputValue_below enter.entryMemory.kept (valid.input_bound (input := ⟨this, 32⟩) (by simp))]
  simp only [BitVec.ofNat_toNat, bne_iff_ne, ne_eq, decide_eq_false_iff_not, Decidable.not_not, decide_eq_true_eq]))

set_option hygiene false in
/-- A forwarder that calls `holds` with its two arguments and returns the flag, negated or not. -/
macro "equality_forward" holds:term : tactic => `(tactic| (
  intro ⟨this, w⟩ memory ⟨valid, world⟩
  simp only [List.map, wordView] at valid
  cil_contract_steps [$holds]
  have post : output = _ := call.post
  subst post
  cil_contract_steps []
  exact ⟨call.framed, _, rfl, by show _ = _; simp [Decidable.imp_iff_not_or, Int.not_le]⟩))

set_option hygiene false in
/-- `other >= 0 && Equals((unsigned)other)`: negative inputs return 0 before calling `holds`. -/
macro "equality_signed_steps" holds:term : tactic => `(tactic| (
  intro ⟨this, w⟩ memory ⟨valid, world⟩
  simp only [List.map, wordView] at valid
  cil_contract_steps []
  by_cases negative : w.toInt < 0
  · simp only [negative, ↓reduceIte]
    cil_contract_steps []
    exact ⟨Confined.refl _ _, _, rfl, by show _ = _; simp [negative]⟩
  · simp only [negative, ↓reduceIte]
    cil_contract_steps [$holds]
    have post : output = _ := call.post
    subst post
    cil_contract_steps []
    exact ⟨call.framed, _, rfl, by show _ = _; simp [negative]⟩))

set_option hygiene false in
/-- The certificate carries to every profile that answers the vector-acceleration test as the extraction does. -/
macro "equality_family" holds:term : tactic => `(tactic| (
  have reads : ∀ feature ∈ Extracted.program.profileReads, feature ∈ [CIL.Feature.vector256Accelerated] := by
    decide +kernel
  refine readOnlyScalar_reprofile Extracted.profile (by decide +kernel)
    (CIL.Program.ProfileAgreement.of_flags _ _ _ fun feature listed => ?_) $holds
  rcases List.mem_cons.mp (reads feature listed) with rfl | read
  · simpa [CIL.FeatureProfile.evaluate] using vector
  · simp at read))

set_option hygiene false in
/-- Binds the scalar `route` (widen into a local, then `leaf`) and proves it as `core_holds`. -/
macro "equality_scalar_route" route:str leafName:str enc:ident width:num : command => `(
  bind_method unsignedEquals unsignedBody := $route
  bind_method leaf leafBody := $leafName
  bind_method ctor ctorBody :=
    "System.Void Nethermind.Int256.UInt256::.ctor(System.UInt64,System.UInt64,System.UInt64,System.UInt64)"
  theorem leaf_holds : (readOnlyPair (fun a b => .i32 (if a = b then 1 else 0)) Extracted.program).Holds
      Extracted.program leaf := by
    equality_scalar_leaf
  theorem word_holds : wordContract.Holds Extracted.program ctor := by
    equality_word
  bind_entry coreEntry (memory : Memory) (this : Reference) (word : BitVec $width) (formed : memory.WellFormed) :=
    unsignedBody with [.reference (.address this), .scalar ($enc word)] from memory allocating formed
  theorem core_holds : (readOnlyScalar false $enc
      (fun input word => .i32 (if decide (input = BitVec.ofNat 256 word.toNat) != false then 1 else 0))
      Extracted.program).Holds Extracted.program unsignedEquals := by
    equality_scalar_core)

set_option hygiene false in
/-- Binds the accelerated `route` (forward to the vector `leaf`) and proves it as `core_holds`. -/
macro "equality_vector_route" route:str leafName:str enc:ident width:num : command => `(
  bind_method unsignedEquals unsignedBody := $route
  bind_method leaf leafBody := $leafName
  theorem leaf_holds : (readOnlyScalar false $enc
      (fun input word => .i32 (if decide (input = BitVec.ofNat 256 word.toNat) != false then 1 else 0))
      Extracted.program).Holds Extracted.program leaf := by
    equality_vector_leaf
  bind_entry coreEntry (memory : Memory) (this : Reference) (word : BitVec $width) (formed : memory.WellFormed) :=
    unsignedBody with [.reference (.address this), .scalar ($enc word)] from memory allocating formed
  theorem core_holds : (readOnlyScalar false $enc
      (fun input word => .i32 (if decide (input = BitVec.ofNat 256 word.toNat) != false then 1 else 0))
      Extracted.program).Holds Extracted.program unsignedEquals := by
    equality_vector_core)

set_option hygiene false in
/-- `Equals(uint|ulong)` at `name` is the route that `holds` proves; `equals_holds` restates it. -/
macro "equality_unsigned" name:str enc:ident holds:ident : command => `(
  bind_method primitiveEquals primitiveBody := $name
  theorem equals_holds : (readOnlyScalar false $enc
      (fun input word => .i32 (if decide (input = BitVec.ofNat 256 word.toNat) != false then 1 else 0))
      Extracted.program).Holds Extracted.program primitiveEquals :=
    $holds)

set_option hygiene false in
/-- `Equals(int|long)` at `name` rejects negative inputs and otherwise calls the method `holds` proves. -/
macro "equality_signed" name:str enc:ident holds:ident : command => `(
  bind_method primitiveEquals primitiveBody := $name
  theorem equals_holds : (readOnlyScalar false $enc
      (fun input word => .i32 (if (!decide (word.toInt < 0) && decide (input = BitVec.ofNat 256 word.toNat)) != false
        then 1 else 0))
      Extracted.program).Holds Extracted.program primitiveEquals := by
    equality_signed_steps $holds)

set_option hygiene false in
/-- `Equals(uint|ulong)` at `name` forwards to the route that `holds` proves; proved as `forward_holds`. -/
macro "equality_forwarded" name:str enc:ident holds:ident : command => `(
  bind_method forward forwardBody := $name
  theorem forward_holds : (readOnlyScalar false $enc
      (fun input word => .i32 (if decide (input = BitVec.ofNat 256 word.toNat) != false then 1 else 0))
      Extracted.program).Holds Extracted.program forward := by
    equality_forward $holds)

end UInt256Model.Safety

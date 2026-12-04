import CIL
import CIL.Safety.LoopScaffold
import UInt256.Safety.BitwiseContract
import UInt256.Methods.Bitwise.Contract

/-! Tactics that step an extraction's bitwise and operator methods against their contracts. -/

namespace UInt256Model.Safety
open CIL.Safety

set_option hygiene false in
/-- `SetLimbs` stores the four limbs with scalar stores. -/
macro "limbs_store_scalar" : tactic => `(tactic| (
  rintro ⟨this, u0, u1, u2, u3⟩ m ⟨formed, writable⟩
  have valid : ValidCall m [] [⟨this, 32⟩] := ⟨formed, by simp, by simpa using writable⟩
  cil_contract_steps []
  obtain ⟨framed, readback⟩ := four_limb_writes written written_1 written_2 written_3 storedCall_3.wellFormed
    (storedCall_3.writable _ (by simp))
  exact ⟨framed, (), rfl, readback⟩))

set_option hygiene false in
/-- The scalar body: limbwise operations (`facts` prove helper calls), the limbs built through `word`
    (`SetLimbs`), and their 32 bytes copied to the output. -/
macro "bitwise_scalar_steps" word:term:max "[" facts:term,* "]" : tactic => `(tactic| (
  intro input memory ⟨valid, world⟩
  simp only [List.map, wordView] at valid
  cil_contract_steps [binaryArguments, $facts,*]
  cil_contract_construct $word word_constructs (fun this => ⟨this, _, _, _, _⟩) []
  case wellFormed => exact valid.wellFormed
  case precondition => exact fun _ _ storage => ⟨storage.formed, storage.writable⟩
  intro temporary updated final _ storage built _
  generalize stack : limbBytes _ _ _ _ = bytes
  obtain ⟨stored, written, formed, finish⟩ := store_constructed valid.wellFormed
    (valid.writable ⟨input.output, 32⟩ (by simp)) storage built.framed (stack ▸ limbBytes_length _ _ _ _)
  cil_contract_steps [written, formed, stack ▸ limbBytes_length _ _ _ _]
  obtain ⟨framed, readback⟩ := finish { activation := memory.nextIdentity, locals := [], owned := [temporary.allocation] }
    (by simp [storage.fresh])
  refine ⟨framed, (), rfl, ?_⟩
  dsimp only [wrappingBinary, wrappingUnary]
  rw [readback, ← stack, limbBytes]
  simp only [inputValue_words, UInt256Model.Bitwise.applyBinary, words_and, words_or, words_xor, words_not]))

set_option hygiene false in
/-- The accelerated leaf: one vector operation over the 32-byte loads of `operands`, stored to the output. -/
macro "bitwise_vector_leaf" "[" operands:term,* "]" : tactic => `(tactic| (
  intro input memory ⟨valid, world⟩
  simp only [List.map, wordView] at valid
  cil_contract_steps [binaryArguments, $[valid.input_snapshot ⟨$operands, 32⟩ (by simp)],*]
  generalize stack : numberBytes _ 32 = bytes
  have length : bytes.length = 32 := stack ▸ numberBytes_length _ _
  obtain ⟨stored, written, framed, readback⟩ := store_output length (valid.writable ⟨input.output, 32⟩ (by simp))
  cil_contract_steps [written, length]
  refine ⟨framed, (), rfl, ?_⟩
  dsimp only [wrappingBinary, wrappingUnary]
  rw [readback, ← stack]
  simp only [inputValue_bytes, UInt256Model.Bitwise.applyBinary]))

set_option hygiene false in
/-- A body that forwards its arguments to `callee` and returns. -/
macro "bitwise_forward" callee:term : tactic => `(tactic| (
  intro input memory ⟨valid, world⟩
  simp only [List.map, wordView] at valid
  cil_contract_steps [binaryArguments, $callee]
  exact MethodContract.Holds.returns lastCall.framed lastCall.post))

/-- A caller operand keeps its value in memory that keeps the caller's allocations. -/
theorem inputValue_kept {memory after : Memory} {inputs outputs : List ArgumentView} {reference : Reference}
    (valid : ValidCall memory inputs outputs) (kept : MemoryBelow memory.nextIdentity memory after)
    (member : (⟨reference, 32⟩ : ArgumentView) ∈ inputs) : inputValue after reference = inputValue memory reference :=
  inputValue_below (reference := reference) kept (valid.input_bound member)

set_option hygiene false in
/-- The scalar wrapping method `name` at `index`, building its result through `SetLimbs` at `word`. -/
macro "bitwise_wrapping_scalar" name:ident contract:term:max index:num word:num "[" _operands:term,* "]" : command => `(
  theorem word_holds : wordContract.Holds Extracted.program $word := by
    limbs_store_scalar
  theorem $name : ($contract Extracted.program).Holds Extracted.program $index := by
    bitwise_scalar_steps word_holds [])

set_option hygiene false in
/-- The accelerated wrapping method `name` at `index`, forwarding to its vector leaf at `leaf`. -/
macro "bitwise_wrapping_vector" name:ident contract:term:max index:num leaf:num "[" operands:term,* "]" : command => `(
  theorem leaf_holds : ($contract Extracted.program).Holds Extracted.program $leaf := by
    bitwise_vector_leaf [$operands,*]
  theorem $name : ($contract Extracted.program).Holds Extracted.program $index := by
    bitwise_forward leaf_holds)

set_option hygiene false in
/-- An operator over one aggregate local: `checked` (a `bind_entry`'s) enters it with `operands`, `callee`
    fills the local, and the local's bytes are returned. -/
macro "operator_steps" checked:term:max callee:term:max "[" operands:term:max* "]" : tactic => `(tactic| (
  intro input memory ⟨valid, world⟩
  simp only [List.map, wordView] at valid
  obtain ⟨home, entered, enter⟩ := $checked memory $operands* valid.wellFormed
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [enter.setup, $callee]
  exact ⟨frameConfined, _, rfl, by
    show _ = _; simp [inputValue_kept valid enter.entryMemory.kept]⟩))

set_option hygiene false in
/-- Carries `holds` by `reprofile` to every profile whose vector-acceleration flag is `storageProfile`'s. -/
macro "vector_family" reprofile:ident holds:term:max : tactic => `(tactic| (
  refine $reprofile Extracted.profile (by decide +kernel)
    (CIL.Program.ProfileAgreement.of_flags _ _ _ fun feature read => ?_) $holds
  rw [show Extracted.program.profileReads = [.vector256Accelerated] by decide +kernel, List.mem_singleton] at read
  subst read
  simp [CIL.FeatureProfile.evaluate, Extracted.profile, storageProfile]))

end UInt256Model.Safety

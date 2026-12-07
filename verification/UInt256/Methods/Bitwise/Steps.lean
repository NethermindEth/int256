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
  intro temporary updated final _ storage built _
  generalize stack : limbBytes _ _ _ _ = bytes
  obtain ⟨stored, written, formed, framed, readback⟩ := storage.store_output (frame := ⟨memory.nextIdentity, [], [], 0, []⟩)
    built.framed (valid.writable ⟨input.output, 32⟩ (by simp)) (valid.output_bound (output := ⟨input.output, 32⟩) (by simp))
    (stack ▸ limbBytes_length _ _ _ _) (fun _ h => nomatch h)
  cil_contract_steps [written, formed, stack ▸ limbBytes_length _ _ _ _]
  refine ⟨framed, (), rfl, readback.trans ?_⟩
  rw [← stack, limbBytes]
  simp only [inputValue_words, UInt256Model.Bitwise.applyBinary, words_and, words_or, words_xor, words_not]))

set_option hygiene false in
/-- The accelerated leaf: one vector operation over the operands' 32-byte loads, stored to the output. -/
macro "bitwise_vector_leaf" : tactic => `(tactic| (
  intro input memory ⟨valid, world⟩
  simp only [List.map, wordView] at valid
  cil_contract_steps [binaryArguments]
  refine ⟨Confined.write written (by simp [numberBytes_length]), (), rfl, readback.trans ?_⟩
  simp only [inputValue_bytes, UInt256Model.Bitwise.applyBinary]))

set_option hygiene false in
/-- A body that forwards its arguments to `callee` and returns. -/
macro "bitwise_forward" callee:term : tactic => `(tactic| (
  intro input memory ⟨valid, world⟩
  simp only [List.map, wordView] at valid
  cil_contract_steps [binaryArguments, $callee]
  exact MethodContract.Holds.returns lastCall.framed lastCall.post))

-- Lets walks carry callee operand values from entered memory back to the caller's.
attribute [cil_input_below] inputValue_below

set_option hygiene false in
/-- The scalar wrapping method `name` at `index`, building its result through `SetLimbs` at `word`. -/
macro "bitwise_wrapping_scalar" name:ident contract:term:max index:num word:num : command => `(
  theorem word_holds : wordContract.Holds Extracted.program $word := by
    limbs_store_scalar
  theorem $name : ($contract Extracted.program).Holds Extracted.program $index := by
    bitwise_scalar_steps word_holds [])

set_option hygiene false in
/-- The accelerated wrapping method `name` at `index`, forwarding to its vector leaf at `leaf`. -/
macro "bitwise_wrapping_vector" name:ident contract:term:max index:num leaf:num : command => `(
  theorem leaf_holds : ($contract Extracted.program).Holds Extracted.program $leaf := by
    bitwise_vector_leaf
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
    show _ = _; cil_transport_inputs; simp⟩))

set_option hygiene false in
/-- Carries `holds` to every profile whose vector-acceleration flag is `storageProfile`'s; `contract`
    (unfolded by `name`) reads the program only through its static descriptors. -/
macro "vector_family" contract:term:max name:ident holds:term:max : tactic => `(tactic| (
  rw [show $contract (CIL.reprofile Extracted.program profile) = $contract Extracted.program by
    simp only [$name:ident, CallingConditions, programStaticDescriptors_reprofile]]
  refine ($holds).reprofile Extracted.profile (by decide +kernel)
    (CIL.Program.ProfileAgreement.of_flags _ _ _ fun feature read => ?_)
  rw [show Extracted.program.profileReads = [.vector256Accelerated] by decide +kernel, List.mem_singleton] at read
  subst read
  simp [CIL.FeatureProfile.evaluate, Extracted.profile, storageProfile]))

end UInt256Model.Safety

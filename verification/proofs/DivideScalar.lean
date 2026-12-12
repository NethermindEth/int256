import Extracted
import UInt256.Methods.AddSubtract.ScalarSteps
import Nethermind.Int256.Division

namespace Int256Proof.Divide
open CIL.Safety UInt256Model.Safety Nethermind.Int256.Division

/-- A read of one word by reference that returns `operation` of it and changes no caller memory. -/
def readOnlyWord (operation : BitVec 256 → CIL.Value) (program : CIL.Program) : MethodContract Reference CIL.Value where
  args input := [.reference (.address input)]
  results value := [.scalar value]
  pre input memory := CallingConditions program memory [input] []
  footprint _ := []
  post input initial _ value := value = operation (inputValue initial input)

theorem uint64_holds :
    (readOnlyWord (fun v => .i32 (if v.toNat < 2 ^ 64 then 1 else 0)) Extracted.program).Holds Extracted.program 30 := by
  intro input memory ⟨valid, world⟩
  cil_contract_steps []
  refine ⟨Confined.refl _ _, _, rfl, ?_⟩
  simp only [readOnlyWord, inputValue_words, words_lt_limb]
  rfl

theorem store_holds : wordContract.Holds Extracted.program 28 := by
  limb_store

/-- `StoreLowLimb(out res, r0)` stores `r0` and three zero limbs. -/
def lowLimbContract : MethodContract (Reference × BitVec 64) Unit where
  args input := [.reference (.address input.1), .scalar (.i64 input.2)]
  results _ := []
  pre input memory := memory.WellFormed ∧ access memory input.1 32 1 true = .ok ()
  footprint input := [(input.1, 32)]
  post input _ final _ := read final input.1 32 1 = .ok (limbBytes input.2 0 0 0)

theorem low_holds : lowLimbContract.Holds Extracted.program 27 := by
  rintro ⟨this, value⟩ m ⟨formed, writable⟩
  have valid : ValidCall m [] [⟨this, 32⟩] := ⟨formed, by simp, by simpa using writable⟩
  cil_contract_steps [store_holds, wordContract]
  exact ⟨call.framed, (), rfl, call.post⟩

set_option hygiene false in
/-- Steps one branch of the dispatcher. -/
macro "div_step" : tactic => `(tactic| cil_contract_steps (snapshots := frame.snapshots) [uint64_holds, readOnlyWord, low_holds, lowLimbContract, full, fullDivision])

set_option hygiene false in
/-- A leaf still to prove; `verify --goals` lists it. -/
macro "div_leaf" : tactic => `(tactic| sorry)

set_option hygiene false in
/-- Splits every remaining branch of the dispatcher, stopping at goals that no longer run code. -/
syntax "div_tree" : tactic

set_option hygiene false in
macro_rules | `(tactic| div_tree) => `(tactic| first
  | (show ∃ fuel result returned, CIL.Safety.run _ _ _ (ite _ _ _) _ _ _ _ = _ ∧ _
     split <;> div_step <;> div_tree)
  | div_leaf)

bind_entry entry (memory : Memory) (left right output : Reference) (wellFormed : memory.WellFormed) :=
  Extracted.method0 with [.reference (.address left), .reference (.address right), .reference (.address output)]
  from memory allocating wellFormed

set_option maxHeartbeats 20000000 in
theorem scalar_correctness (full : (fullDivision Extracted.program).Holds Extracted.program 1) :
    (nonzeroBinary (· / ·) Extracted.program).Holds Extracted.program 0 := by
  rintro ⟨left, right, output⟩ memory ⟨⟨valid, world⟩, nonzero⟩
  simp only [binaryArguments, List.map, wordView] at valid ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, entered, enter⟩ :=
    entry.checked memory left right output valid.wellFormed
  have frame := enter.frame [(output, 32)]
  cil_contract_steps (snapshots := frame.snapshots) [enter.setup, uint64_holds, readOnlyWord, low_holds,
    lowLimbContract, full, fullDivision]
  div_tree

end Int256Proof.Divide

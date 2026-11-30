import UInt256.Safety.BinaryMethodContract

/-! The reporting `Add`/`Subtract` contract as a LeanCIL `MethodContract`, and the byte and flag
    witnesses that refute it or `wrappingBinary`. -/

namespace UInt256Model.Safety
open CIL.Safety

/-- `ReportingBinaryContract` as a LeanCIL contract: from `CallingConditions` (overlap allowed) the
    method writes only the output, which reads back `operation`, and returns `flag` of the initial
    operands as 0 or 1. -/
def reportingBinary (operation : BitVec 256 → BitVec 256 → BitVec 256)
    (flag : BitVec 256 → BitVec 256 → Bool) (program : CIL.Program) :
    MethodContract BinaryInput (BitVec 32) where
  args input := binaryArguments input.left input.right input.output
  results value := [.scalar (.i32 value)]
  pre input memory := CallingConditions program memory [input.left, input.right] [input.output]
  footprint input := [(input.output, 32)]
  post input initial final value :=
    value = (if flag (inputValue initial input.left) (inputValue initial input.right) then 1 else 0) ∧
    read final input.output 32 1 =
      .ok (numberBytes (operation (inputValue initial input.left) (inputValue initial input.right)).toNat 32)

theorem reportingBinary_reprofile {operation : BitVec 256 → BitVec 256 → BitVec 256}
    {flag : BitVec 256 → BitVec 256 → Bool} {program : CIL.Program} {method : Nat}
    {q : CIL.FeatureProfile} (p : CIL.FeatureProfile) (uniform : ∀ body ∈ program, body.profile = p)
    (agreement : program.ProfileAgreement p q) (holds : (reportingBinary operation flag program).Holds program method) :
    (reportingBinary operation flag (CIL.reprofile program q)).Holds (CIL.reprofile program q) method := by
  have same : reportingBinary operation flag (CIL.reprofile program q) = reportingBinary operation flag program := by
    simp only [reportingBinary, CallingConditions, programStaticDescriptors_reprofile]
  rw [same]
  exact holds.reprofile p uniform agreement

/-- A run whose output byte `index` differs from the expected one refutes the wrapping contract. -/
theorem wrappingBinary_byte_refuted {operation : BitVec 256 → BitVec 256 → BitVec 256} {program : CIL.Program}
    {method : Nat} (fuel : Nat) (memory : Memory) (left right output : Reference) (index : Nat) (actual : BitVec 8)
    (call : CallingConditions program memory [left, right] [output])
    (observed : (invoke program fuel method (binaryArguments left right output) memory).map
      (fun outcome => (inputValue outcome.1 output).extractLsb' (8 * index) 8) = .ok actual)
    (different : actual ≠ (operation (inputValue memory left) (inputValue memory right)).extractLsb' (8 * index) 8) :
    (wrappingBinary operation program).Refuted program method := by
  cases ran : invoke program fuel method (binaryArguments left right output) memory with
  | error _ => simp [ran, Except.map] at observed
  | ok outcome =>
    simp only [ran, Except.map, Except.ok.injEq] at observed
    exact .of_return (input := ⟨left, right, output⟩) call ran
      fun ⟨_, _, _, post⟩ => different (observed ▸ by rw [inputValue_of_encoded_read post])

/-- A run whose output byte `index` differs from the expected one refutes the reporting contract. -/
theorem reportingBinary_byte_refuted {operation : BitVec 256 → BitVec 256 → BitVec 256}
    {flag : BitVec 256 → BitVec 256 → Bool} {program : CIL.Program} {method : Nat} (fuel : Nat)
    (memory : Memory) (left right output : Reference) (index : Nat) (actual : BitVec 8)
    (call : CallingConditions program memory [left, right] [output])
    (observed : (invoke program fuel method (binaryArguments left right output) memory).map
      (fun outcome => (inputValue outcome.1 output).extractLsb' (8 * index) 8) = .ok actual)
    (different : actual ≠ (operation (inputValue memory left) (inputValue memory right)).extractLsb' (8 * index) 8) :
    (reportingBinary operation flag program).Refuted program method := by
  cases ran : invoke program fuel method (binaryArguments left right output) memory with
  | error _ => simp [ran, Except.map] at observed
  | ok outcome =>
    simp only [ran, Except.map, Except.ok.injEq] at observed
    exact .of_return (input := ⟨left, right, output⟩) call ran
      fun ⟨_, _, _, _, post⟩ => different (observed ▸ by rw [inputValue_of_encoded_read post])

/-- A run that returns other values than the expected flag refutes the reporting contract. -/
theorem reportingBinary_flag_refuted {operation : BitVec 256 → BitVec 256 → BitVec 256}
    {flag : BitVec 256 → BitVec 256 → Bool} {program : CIL.Program} {method : Nat} (fuel : Nat)
    (memory : Memory) (left right output : Reference) (actual : List Value)
    (call : CallingConditions program memory [left, right] [output])
    (observed : (invoke program fuel method (binaryArguments left right output) memory).map Prod.snd = .ok actual)
    (different : actual ≠ [.scalar (.i32 (if flag (inputValue memory left) (inputValue memory right) then 1 else 0))]) :
    (reportingBinary operation flag program).Refuted program method := by
  cases ran : invoke program fuel method (binaryArguments left right output) memory with
  | error _ => simp [ran, Except.map] at observed
  | ok outcome =>
    simp only [ran, Except.map, Except.ok.injEq] at observed
    exact .of_return (input := ⟨left, right, output⟩) call ran
      fun ⟨_, value, returned, chosen, _⟩ => different (by rw [← observed, returned, chosen]; rfl)

/-- A reporting return whose output reads back the operation and whose flag is its predicate. -/
theorem reporting_finish {operation : BitVec 256 → BitVec 256 → BitVec 256} {flag : BitVec 256 → BitVec 256 → Bool}
    {program : CIL.Program} {memory final : Memory} {frame : Frame} {left right output : Reference}
    {bytes : List (BitVec 8)} {value : BitVec 32}
    (outputOld : output.allocation < memory.nextIdentity) (framed : Confined [(output, 32)] memory final)
    (readback : read final output 32 1 = .ok bytes) (owned : ∀ id ∈ frame.owned, memory.nextIdentity ≤ id)
    (result : bytes = numberBytes (operation (inputValue memory left) (inputValue memory right)).toNat 32)
    (reported : value = if flag (inputValue memory left) (inputValue memory right) then 1 else 0) :
    Confined [(output, 32)] memory (leaveFrame frame final) ∧
      (reportingBinary operation flag program).Returns ⟨left, right, output⟩ memory (leaveFrame frame final)
        [.scalar (.i32 value)] := by
  refine ⟨framed.after_leaveFrame owned, value, rfl, reported, ?_⟩
  show read (leaveFrame frame final) output 32 1 = _
  rw [(leaveFrame_preserves_memory_below frame final _ owned).read output outputOld, readback, result]

end UInt256Model.Safety

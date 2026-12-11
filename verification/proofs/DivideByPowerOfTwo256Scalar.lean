import Extracted
import UInt256.Safety.MultiplyMethodContract
import Nethermind.Int256.DivideByPowerOfTwo

namespace Int256Proof.DivideByPowerOfTwo
open CIL.Safety UInt256Model.Safety Nethermind.Int256.Division

/-- The arguments of `DivideByPowerOfTwo*(in x, int bitShift, out q)`. -/
structure Input where
  x : Reference
  shift : BitVec 32
  q : Reference

/-- `DivideByPowerOfTwo{64·(whole+1)}`: `q` is `x` shifted right by `64·whole + bitShift`. -/
def powerOfTwo (whole : Nat) : MethodContract Input Unit where
  args i := [.reference (.address i.x), .scalar (.i32 i.shift), .reference (.address i.q)]
  results _ := []
  pre i m := ValidCall m [⟨i.x, 32⟩] [⟨i.q, 32⟩] ∧ i.shift.toNat < 64 ∧ (whole = 0 → 1 ≤ i.shift.toNat)
  footprint i := [(i.q, 32)]
  post i initial final _ :=
    read final i.q 32 1 = .ok (numberBytes (inputValue initial i.x >>> (64 * whole + i.shift.toNat)).toNat 32)

bind_method store storeBody := "System.Void Nethermind.Int256.UInt256::StoreLimbs(Nethermind.Int256.UInt256&,System.UInt64,System.UInt64,System.UInt64,System.UInt64)"

theorem store_holds : wordContract.Holds Extracted.program store := by
  first
  | rintro ⟨this, u0, u1, u2, u3⟩ m ⟨formed, writable⟩
    obtain ⟨m1, written⟩ := write_succeeds (r := this) (alignment := 1)
      (bytes := numberBytes (CIL.Vector.pack256 u0 u1 u2 u3).toNat 32) (by simpa [numberBytes_length] using writable)
    cil_contract_steps [written, access_reference_valid _ _ _ _ _ writable]
    have readback := write_readback _ _ _ _ _ written
    rw [numberBytes_length, pack256_eq_words] at readback
    exact ⟨Confined.write_within written ⟨_, List.mem_singleton_self _, rfl, by simp, by simp [numberBytes_length]⟩,
      (), rfl, readback⟩
  | have limbs : wordContract.Holds Extracted.program (store + 1) := by
      rintro ⟨this, u0, u1, u2, u3⟩ m ⟨formed, writable⟩
      have valid : ValidCall m [] [⟨this, 32⟩] := ⟨formed, by simp, by simpa using writable⟩
      cil_contract_steps []
      obtain ⟨framed, readback⟩ := four_limb_writes written written_1 written_2 written_3 storedCall_3.wellFormed
        (storedCall_3.writable _ (by simp))
      exact ⟨framed, (), rfl, readback⟩
    rintro ⟨this, u0, u1, u2, u3⟩ m ⟨formed, writable⟩
    cil_contract_steps [limbs, access_reference_valid _ _ _ _ _ writable]
    exact ⟨call.framed, (), rfl, call.post⟩

/-- `StoreLowLimb(out res, r0)` stores `r0` and three zero limbs. -/
def lowLimbContract : MethodContract (Reference × BitVec 64) Unit where
  args input := [.reference (.address input.1), .scalar (.i64 input.2)]
  results _ := []
  pre input memory := memory.WellFormed ∧ access memory input.1 32 1 true = .ok ()
  footprint input := [(input.1, 32)]
  post input _ final _ := read final input.1 32 1 = .ok (limbBytes input.2 0 0 0)

bind_method low lowBody := "System.Void Nethermind.Int256.UInt256::StoreLowLimb(Nethermind.Int256.UInt256&,System.UInt64)"

theorem low_holds : lowLimbContract.Holds Extracted.program low := by
  rintro ⟨this, value⟩ m ⟨formed, writable⟩
  have valid : ValidCall m [] [⟨this, 32⟩] := ⟨formed, by simp, by simpa using writable⟩
  cil_contract_steps [store_holds, wordContract]
  exact ⟨call.framed, (), rfl, call.post⟩

bind_entry entry (memory : Memory) (x : Reference) (shift : BitVec 32) (q : Reference)
    (wellFormed : memory.WellFormed) :=
  Extracted.method0 with [.reference (.address x), .scalar (.i32 shift), .reference (.address q)]
    from memory allocating wellFormed

set_option maxHeartbeats 4000000 in
theorem scalar_correctness : (powerOfTwo 3).Holds Extracted.program 0 := by
  rintro ⟨x, shift, q⟩ memory ⟨valid, small, -⟩
  have enter := entry.checked memory x shift q valid.wellFormed
  repeat obtain ⟨_, enter⟩ : ∃ _, _ := enter
  have frame := enter.frame [(q, 32)]
  cil_contract_steps (snapshots := frame.snapshots) [enter.setup, low_holds, lowLimbContract]
  have masks : ∀ k : Fin 64, (BitVec.ofNat 32 k.val &&& 63#32).toNat % 64 = k.val ∧
      (1 ≤ k.val → ((64 : BitVec 32) - BitVec.ofNat 32 k.val &&& 63#32).toNat % 64 = 64 - k.val) := by
    decide +kernel
  have same : BitVec.ofNat 32 shift.toNat = shift := BitVec.eq_of_toNat_eq (by simp)
  obtain ⟨low, high⟩ := masks ⟨shift.toNat, small⟩
  dsimp only at low high small
  rw [same] at low high
  have packed : ∀ a0 a1 a2 a3 : BitVec 64, UInt256Proof.Shift.pack a0 a1 a2 a3 = words a0 a1 a2 a3 :=
    fun _ _ _ _ => rfl
  refine ⟨frameConfined, (), rfl, frameReadback.trans ?_⟩
  dsimp only
  rw [low, limbBytes, inputValue_words, show 64 * 3 + shift.toNat = 192 + shift.toNat by omega]
  rw [← packed, ← packed, UInt256Proof.Shift.right_words_three _ _ _ _ _ small]

end Int256Proof.DivideByPowerOfTwo

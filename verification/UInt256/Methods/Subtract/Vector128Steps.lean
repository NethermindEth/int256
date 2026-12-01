import UInt256.Methods.AddSubtract.ScalarSteps
import UInt256.Methods.Subtract.VectorMethodSteps
import UInt256.Safety.WideComparison

/-! The 128-bit `SubtractVector128` against the scalar helper contract: its fast path is the 256-bit fast
    path on two halves, so its guard and readback reduce to the `SubtractImpl` lemmas. -/

namespace UInt256Proof.Vector128
open CIL CIL.Vector CIL.Safety UInt256Model.Safety

/-- The low 128 bits of a 256-bit value, as a `Vector128` load of its first 16 bytes reads them. -/
abbrev low (x : V256) : V128 := pack128 (lane64 x 0) (lane64 x 1)

/-- The high 128 bits of a 256-bit value. -/
abbrev high (x : V256) : V128 := pack128 (lane64 x 2) (lane64 x 3)

/-- SSSE3 PALIGNR by 8 bytes joins the high lane of `low` and the low lane of `high`. -/
theorem sse_incoming_high (a b c d : W64) : ssseAlignBytes (pack128 c d) (pack128 a b) 8 = pack128 b c := by
  simp only [ssseAlignBytes, pack128]
  ext i hi
  simp only [BitVec.getElem_extractLsb']
  grind

theorem pack128_split (x : V256) : x = high x ++ low x :=
  (pack256_lanes x).symm.trans rfl

/-- The two 16-byte halves of a 32-byte input are the halves of its value. -/
theorem halves_value (bytes : List (BitVec 8)) (sized : bytes.length = 32) :
    BitVec.ofNat 128 (byteNumber (bytes.take 16)) = low (BitVec.ofNat 256 (byteNumber bytes)) ∧
      BitVec.ofNat 128 (byteNumber ((bytes.drop 16).take 16)) = high (BitVec.ofNat 256 (byteNumber bytes)) := by
  obtain ⟨split, lowBound, highBound⟩ := UInt256Proof.WideComparison.halves bytes sized
  have whole := congrArg BitVec.toNat (pack128_split (BitVec.ofNat 256 (byteNumber bytes)))
  rw [append_toNat, BitVec.toNat_ofNat] at whole
  have lt1 := (low (BitVec.ofNat 256 (byteNumber bytes))).isLt
  have lt2 := (high (BitVec.ofNat 256 (byteNumber bytes))).isLt
  constructor <;> apply BitVec.eq_of_toNat_eq <;> rw [BitVec.toNat_ofNat] <;> omega

theorem mask64_or_mask64 (p q : Bool) : mask64 p ||| mask64 q = mask64 (p || q) := by
  cases p <;> cases q <;> decide

theorem mask64_zero_iff (p : Bool) : mask64 p = 0 ↔ p = false := by
  cases p <;> decide

theorem sub_beq_zero (x y : W64) : (x - y == 0) = (x == y) := by
  by_cases h : x = y
  · subst h; simp
  · have : ¬ x - y = 0 := by bv_omega
    rw [beq_eq_false_iff_ne.mpr this, beq_eq_false_iff_ne.mpr h]

theorem and_zero64 (x : W64) : x &&& (0 : W64) = 0 := by ext i; simp

theorem zero_or64 (x : W64) : (0 : W64) ||| x = x := by ext i; simp

/-- The 128-bit propagate test is the 256-bit fast guard of `SubtractImpl`, whatever shuffle forms the incoming borrows. -/
theorem fast_guard (a b : V256) (inLow inHigh : V128)
    (inLowIs : inLow = pack128 0 (mask64 ((lane64 a 0).ult (lane64 b 0))))
    (inHighIs : inHigh = pack128 (mask64 ((lane64 a 1).ult (lane64 b 1))) (mask64 ((lane64 a 2).ult (lane64 b 2))))
    (guard : zip128 (fun x y => mask64 (x == y)) (zip128 (· - ·) (low a) (low b)) 0#128 &&& inLow |||
      zip128 (fun x y => mask64 (x == y)) (zip128 (· - ·) (high a) (high b)) 0#128 &&& inHigh = 0#128) :
    zip256 (fun x y => mask64 (x == y)) a b &&&
      pack256 0 (mask64 ((lane64 a 0).ult (lane64 b 0))) (mask64 ((lane64 a 1).ult (lane64 b 1)))
        (mask64 ((lane64 a 2).ult (lane64 b 2))) = 0 := by
  subst inLowIs inHighIs
  have l0 := congrArg (lane64 · 0) guard
  have l1 := congrArg (lane64 · 1) guard
  simp only [zip128, lane64_or, lane64_and, lane128_0, lane128_1, lane128_zero, mask64_and_mask64, mask64_or_mask64,
    sub_beq_zero, and_zero64, zero_or64, mask64_zero_iff, Bool.or_eq_false_iff] at l0 l1
  have zero256 : ∀ i, lane64 (0 : V256) i = 0 := fun i => by simp [lane64]
  apply eq_of_lane64_eq256
  intro i lane
  rw [lane64_and, lane64_zip256 _ _ _ lane, zero256]
  match i, lane with
  | 0, _ => rw [lane256_0, and_zero64]
  | 1, _ => rw [lane256_1, mask64_and_mask64, l1.1]; rfl
  | 2, _ => rw [lane256_2, mask64_and_mask64, l0]; rfl
  | 3, _ => rw [lane256_3, mask64_and_mask64, l1.2]; rfl

/-- The 32 little-endian bytes of a value are the bytes of its low half, then its high half. -/
theorem numberBytes_halves (x : V256) :
    numberBytes x.toNat 32 = numberBytes (low x).toNat 16 ++ numberBytes (high x).toNat 16 := by
  have both := numberBytes_byteNumber (numberBytes (low x).toNat 16 ++ numberBytes (high x).toNat 16)
  rw [List.length_append, numberBytes_length, numberBytes_length, byteNumber_append, numberBytes_length,
    byteNumber_numberBytes, byteNumber_numberBytes] at both
  rw [← both]
  have split := congrArg BitVec.toNat (pack128_split x)
  rw [append_toNat] at split
  have := (low x).isLt
  have := (high x).isLt
  congr 1
  simp only [show (256 : Nat) ^ 16 = 2 ^ 128 by decide] at *
  omega

/-- Two 16-byte stores to the halves of a 32-byte output write it, confined to it. -/
theorem two_half_writes {m m1 m2 : CIL.Safety.Memory} {this : Reference} {lo hi : Nat}
    (w0 : write m this (numberBytes lo 16) 1 = .ok m1)
    (w1 : write m1 { this with offset := this.offset + 16 } (numberBytes hi 16) 1 = .ok m2)
    (formed : m.WellFormed) (writable : access m this 32 1 true = .ok ()) :
    Confined [(this, 32)] m m2 ∧ read m2 this 32 1 = .ok (numberBytes lo 16 ++ numberBytes hi 16) := by
  have framed := (Confined.write_within (footprint := [(this, 32)]) w0
      ⟨(this, 32), List.mem_singleton_self _, rfl, by simp, by simp [numberBytes_length]⟩).trans
    (Confined.write_within (footprint := [(this, 32)]) w1
      ⟨(this, 32), List.mem_singleton_self _, rfl, by simp, by simp [numberBytes_length]⟩)
  obtain ⟨allocation, ready⟩ :=
    access_requirements ((framed.access_write this (formed.access_bound writable) 32 1).trans writable)
  have r0 := write_readback _ _ _ _ _ w0
  have r1 := write_readback _ _ _ _ _ w1
  rw [numberBytes_length] at r0 r1
  have kept := write_preserves_disjoint_read w1 r0 (Or.inr (Or.inl (by simp)))
  exact ⟨framed, read_append (left := 16) (right := 16) ready.access kept r1⟩

theorem mask64_positive (p : Bool) : (if 0#64 < mask64 p then (1#32) else 0#32) = if p then 1 else 0 := by
  cases p <;> decide

/-- Under the 128-bit guard the two stored halves are the difference and the top lane's borrow is the flag. -/
theorem fast_difference (a b : V256) (inLow inHigh : V128)
    (inLowIs : inLow = pack128 0 (mask64 ((lane64 a 0).ult (lane64 b 0))))
    (inHighIs : inHigh = pack128 (mask64 ((lane64 a 1).ult (lane64 b 1))) (mask64 ((lane64 a 2).ult (lane64 b 2))))
    (guard : zip128 (fun x y => mask64 (x == y)) (zip128 (· - ·) (low a) (low b)) 0#128 &&& inLow |||
      zip128 (fun x y => mask64 (x == y)) (zip128 (· - ·) (high a) (high b)) 0#128 &&& inHigh = 0#128) :
    numberBytes (zip128 (· + ·) (zip128 (· - ·) (low a) (low b)) inLow).toNat 16 ++
        numberBytes (zip128 (· + ·) (zip128 (· - ·) (high a) (high b)) inHigh).toNat 16 =
      numberBytes (a - b).toNat 32 ∧
    (if 0#64 < lane64 (zip128 (fun x y => mask64 (BitVec.ult x y)) (high a) (high b)) 1 then (1#32) else 0#32) =
      UInt256Proof.AddSubtractScalar.flagWord (UInt256Proof.AddSubtractScalar.subFlag a b) := by
  have fast := fast_guard a b inLow inHigh inLowIs inHighIs guard
  have value := UInt256Proof.SubtractVector.fast_value a b fast
  have flag := UInt256Proof.SubtractVector.fast_flag a b fast
  subst inLowIs inHighIs
  constructor
  · rw [← value, numberBytes_halves]
    simp only [low, high, zip128, zip256, lane128_0, lane128_1, lane256_0, lane256_1, lane256_2, lane256_3]
  · simp only [zip128, lane128_1, mask64_positive, flag, UInt256Proof.AddSubtractScalar.flagWord_eq,
      UInt256Proof.AddSubtractScalar.subFlag]


set_option hygiene false in
/-- `SubtractVector128`: the walk reads both 16-byte halves of each input, then either stores the two
    speculative halves or falls back to four `SubtractWithBorrow` steps and `StoreLimbs`. -/
macro "sub_vector128" : tactic => `(tactic| (
  scalar_frame (vectorEntry.checked memory left right output)
  have leftRead := valid.input_snapshot ⟨left, 32⟩ (by simp)
  have rightRead := valid.input_snapshot ⟨right, 32⟩ (by simp)
  have leftIn := (preserved.read left leftOld 32 1).trans leftRead
  have rightIn := (preserved.read right rightOld 32 1).trans rightRead
  -- The walker does not split a 32-byte read into the 16-byte halves the Vector128 loads take.
  have leftLo := read_slice_bytes_zero formed leftIn 16 (by decide) (by decide)
  have rightLo := read_slice_bytes_zero formed rightIn 16 (by decide) (by decide)
  have leftHi := read_slice_bytes formed leftIn 16 16 (by decide) (by decide)
  have rightHi := read_slice_bytes formed rightIn 16 16 (by decide) (by decide)
  have leftLoadLo := loadValue_of_read (by decide) leftLo
  have rightLoadLo := loadValue_of_read (by decide) rightLo
  have leftLoadHi := loadValue_of_read (by decide) leftHi
  have rightLoadHi := loadValue_of_read (by decide) rightHi
  have d12 := homes.distinct 11 12 _ _ _ _ (by decide) rfl rfl
  have d13 := homes.distinct 11 13 _ _ _ _ (by decide) rfl rfl
  have d14 := homes.distinct 11 14 _ _ _ _ (by decide) rfl rfl
  have d15 := homes.distinct 11 15 _ _ _ _ (by decide) rfl rfl
  cil_contract_steps (snapshots := frame.snapshots) [enter.setup, validIn, leftIn, rightIn, leftLoadLo, rightLoadLo,
    leftLoadHi, rightLoadHi, borrow_holds, stored]
  split
  next guard =>
    cil_contract_steps (snapshots := localSnapshots_9) [borrow_holds, stored, leftIn, rightIn, d12, d13, d14, d15]
    obtain ⟨leftLow, leftHigh⟩ := halves_value ((⟨left, 32⟩ : ArgumentView).bytes memory) (by simp)
    obtain ⟨rightLow, rightHigh⟩ := halves_value ((⟨right, 32⟩ : ArgumentView).bytes memory) (by simp)
    simp only [leftLow, leftHigh, rightLow, rightHigh] at guard written_1 written_2 ⊢
    obtain ⟨bytes, flag⟩ := fast_difference _ _ _ _
      (by first
        | (simp only [zip128, lane128_0, lane128_1, sse_incoming_low]; done)
        | (simp only [zip128, lane128_0, lane128_1, adv_incoming_zero]; done))
      (by first
        | (simp only [zip128, lane128_0, lane128_1, sse_incoming_high]; done)
        | (simp only [zip128, lane128_0, lane128_1, adv_incoming]; done))
      guard
    have validLast := ‹ValidCall storedLocal_9 _ _›
    obtain ⟨framed, readback⟩ := two_half_writes written_1 written_2 validLast.wellFormed
      (validLast.writable ⟨output, 32⟩ (by simp))
    have owned := fun id member => ((enterFrame_fresh _ _ _ _ _ enter.setup).2 id member).1
    obtain ⟨framed, readback⟩ := frame_finish outputOld preserved (by omega) framed owned readback
    refine ⟨framed, _, rfl, ?_, readback.trans ?_⟩ <;>
      rw [UInt256Proof.WideComparison.inputValue_byteNumber, UInt256Proof.WideComparison.inputValue_byteNumber]
    · exact flag
    · exact congrArg Except.ok bytes
  next guard =>
    cil_contract_steps (snapshots := localSnapshots_9) [borrow_holds, stored, leftIn, rightIn, d12, d13, d14, d15]
    chain_finish borrow_chain))

set_option hygiene false in
/-- `SubtractScalar` on a Vector128 profile: the narrow right delegation, else `SubtractVector128`. -/
macro "sub_scalar128" : tactic => `(tactic| (
  scalar_frame (scalarEntry.checked memory left right output)
  cil_contract_steps (snapshots := frame.snapshots) [enter.setup, validIn, operand_holds, vector_holds, stored]
  split
  next rightWide =>
    cil_contract_steps (snapshots := localSnapshots) [operand_holds, vector_holds, stored]
    obtain ⟨reported, readback⟩ := call_1.post
    have owned := fun id member => ((enterFrame_fresh _ _ _ _ _ enter.setup).2 id member).1
    obtain ⟨framed, readback⟩ := frame_finish outputOld preserved
      (show memory.nextIdentity ≤ storedLocal.nextIdentity by omega) call_1.framed owned readback
    refine ⟨framed, _, rfl, ?_, readback.trans ?_⟩ <;>
      simp only [reported, flagWord_extend, inputValue_below preserved leftOld, inputValue_below preserved rightOld]
  next rightNarrow =>
    cil_contract_steps (snapshots := localSnapshots) [operand_holds, vector_holds, stored]
    narrow_leaf storedLocal right rightNarrow skip))

end UInt256Proof.Vector128

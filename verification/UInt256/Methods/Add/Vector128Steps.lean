import UInt256.Methods.Subtract.Vector128Steps

/-! The 128-bit `AddVector128` against the scalar helper contract: lane sums less the incoming carry masks, with
    the ARM two-hop repair of the high half. -/

namespace UInt256Proof.AddVector128
open CIL CIL.Vector CIL.Safety UInt256Model.Safety UInt256Proof.Vector128 UInt256Proof.AddSubtractScalar

theorem sub_mask_true (s : W64) : s - mask64 true = s + 1 := by
  simp [mask64]; bv_omega
theorem sub_mask_false (s : W64) : s - mask64 false = s := by simp [mask64]
theorem succ_ne_zero {s : W64} (h : s ≠ BitVec.allOnes 64) : s + 1 ≠ 0 := by
  intro e
  apply h
  have back : s = 0 - 1 := by rw [← e, BitVec.add_sub_cancel]
  rw [back]; decide

theorem succ_beq_zero (s : W64) : (s + 1 == 0) = (s == BitVec.allOnes 64) := by
  by_cases h : s = BitVec.allOnes 64
  · subst h; decide
  · rw [beq_eq_false_iff_ne.mpr (succ_ne_zero h), beq_eq_false_iff_ne.mpr h]

theorem allOnes_succ : (0xFFFFFFFFFFFFFFFF#64 : W64) + 1#64 = 0#64 := by decide
theorem mask64_false : mask64 false = 0#64 := rfl

/-- Lane-level ripple: the carry repair and flag of the 128-bit Add, as functions of the lane sums and carries. -/
theorem lane_repair (s1 s2 s3 : W64) (g0 g1 g2 g3 : Bool)
    (h1 : g1 = true → s1 ≠ BitVec.allOnes 64) (h2 : g2 = true → s2 ≠ BitVec.allOnes 64)
    (h3 : g3 = true → s3 ≠ BitVec.allOnes 64) :
    s2 - mask64 g1 - (mask64 (s1 - mask64 g0 == 0) &&& mask64 g0) =
        s2 + (if g1 || (s1 == BitVec.allOnes 64 && g0) then 1 else 0) ∧
      s3 - mask64 g2 - (mask64 (s2 - mask64 g1 == 0) &&& mask64 g1 |||
          mask64 (s2 - mask64 g1 == BitVec.allOnes 64) &&& (mask64 (s1 - mask64 g0 == 0) &&& mask64 g0)) =
        s3 + (if g2 || (s2 == BitVec.allOnes 64 && (g1 || (s1 == BitVec.allOnes 64 && g0))) then 1 else 0) ∧
      (mask64 g3 ||| (mask64 (s3 - mask64 g2 == 0) &&& mask64 g2 |||
          mask64 (s3 - mask64 g2 == BitVec.allOnes 64) &&&
            (mask64 (s2 - mask64 g1 == 0) &&& mask64 g1 |||
              mask64 (s2 - mask64 g1 == BitVec.allOnes 64) &&& (mask64 (s1 - mask64 g0 == 0) &&& mask64 g0)))) =
        mask64 (g3 || (s3 == BitVec.allOnes 64 &&
          (g2 || (s2 == BitVec.allOnes 64 && (g1 || (s1 == BitVec.allOnes 64 && g0)))))) := by
  cases g0 <;> cases g1 <;> cases g2 <;> cases g3 <;>
    simp only [sub_mask_true, sub_mask_false, succ_beq_zero, mask64_and_mask64, mask64_or_mask64,
      Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or, Bool.true_or] at * <;>
    by_cases e1 : s1 = BitVec.allOnes 64 <;> by_cases e2 : s2 = BitVec.allOnes 64 <;>
    by_cases e3 : s3 = BitVec.allOnes 64 <;> simp_all [allOnes_succ, sub_mask_true, Bool.beq_eq_decide_eq, mask64_false]


/-- Lane `i` generates a carry: its wrapped sum is below its left lane. -/
abbrev generated (a b : V256) (i : Nat) : Bool := (lane64 a i + lane64 b i).ult (lane64 a i)

theorem generated_not_full (a b : V256) (i : Nat) :
    generated a b i = true → lane64 a i + lane64 b i ≠ BitVec.allOnes 64 := by
  intro g e
  have := generate_not_propagate (lane64 a i) (lane64 b i) g
  rw [e] at this
  simp at this

/-- The lanes of a 256-bit sum and its carry out, as a ripple of the lane sums. -/
theorem sum_lanes (a b : V256) :
    lane64 (a + b) 0 = lane64 a 0 + lane64 b 0 ∧
    lane64 (a + b) 1 = lane64 a 1 + lane64 b 1 + (if generated a b 0 then 1 else 0) ∧
    lane64 (a + b) 2 = lane64 a 2 + lane64 b 2 + (if generated a b 1 ||
      (lane64 a 1 + lane64 b 1 == BitVec.allOnes 64 && generated a b 0) then 1 else 0) ∧
    lane64 (a + b) 3 = lane64 a 3 + lane64 b 3 + (if generated a b 2 ||
      (lane64 a 2 + lane64 b 2 == BitVec.allOnes 64 && (generated a b 1 ||
        (lane64 a 1 + lane64 b 1 == BitVec.allOnes 64 && generated a b 0))) then 1 else 0) ∧
    decide (2 ^ 256 ≤ a.toNat + b.toNat) = (generated a b 3 ||
      (lane64 a 3 + lane64 b 3 == BitVec.allOnes 64 && (generated a b 2 ||
        (lane64 a 2 + lane64 b 2 == BitVec.allOnes 64 && (generated a b 1 ||
          (lane64 a 1 + lane64 b 1 == BitVec.allOnes 64 && generated a b 0)))))) := by
  have c1 := carry_lane_succ a b 0
  have c2 := carry_lane_succ a b 1
  have c3 := carry_lane_succ a b 2
  have c4 := carry_lane_succ a b 3
  rw [carry_lane_zero, Bool.and_false, Bool.or_false] at c1
  rw [c1] at c2
  rw [c2] at c3
  rw [c3] at c4
  rw [show 64 * (3 + 1) = 256 from rfl, carry_width] at c4
  refine ⟨?_, ?_, ?_, ?_, c4⟩
  · rw [lane64_add a b 0 (by decide), carry_lane_zero]; simp
  · rw [lane64_add a b 1 (by decide)]; rw [show 64 * 1 = 64 * (0 + 1) from rfl, c1]
  · rw [lane64_add a b 2 (by decide)]; rw [show 64 * 2 = 64 * (1 + 1) from rfl, c2]
  · rw [lane64_add a b 3 (by decide)]; rw [show 64 * 3 = 64 * (2 + 1) from rfl, c3]


theorem and128 (a b c d : W64) : pack128 a b &&& pack128 c d = pack128 (a &&& c) (b &&& d) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [pack128, BitVec.getLsbD_and, BitVec.getLsbD_append]
  split <;> intros <;> rfl

theorem or128 (a b c d : W64) : pack128 a b ||| pack128 c d = pack128 (a ||| c) (b ||| d) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [pack128, BitVec.getLsbD_or, BitVec.getLsbD_append]
  split <;> intros <;> rfl

theorem zero128 : (0 : V128) = pack128 0 0 := by decide
theorem ones128 : ~~~(pack128 (0 : W64) 0) = pack128 (BitVec.allOnes 64) (BitVec.allOnes 64) := by decide
theorem sub_zero64 (x : W64) : x - 0 = x := by simp
theorem or_zero64 (x : W64) : x ||| 0 = x := by simp


/-- One half of the speculative sum: lane sums less the incoming carry masks. -/
abbrev speculative (x y incoming : V128) : V128 := zip128 (fun x y => x - y) (zip128 (fun x y => x + y) x y) incoming

/-- Lanes whose speculative sum wrapped to zero on an incoming carry. -/
abbrev propagated (sum incoming : V128) : V128 := zip128 (fun a b => mask64 (a == b)) sum 0 &&& incoming

/-- The ARM high-half repair: the carries the low half and lane 2 still owe, with a second hop through a full lane 2. -/
abbrev repair (sumHigh second : V128) : V128 :=
  second ||| advExtract64 0 (zip128 (fun a b => mask64 (a == b)) sumHigh (~~~0) &&& second) 1

theorem halves_sum (a b : V256) (inLow inHigh : V128)
    (inLowIs : inLow = pack128 0 (mask64 (generated a b 0)))
    (inHighIs : inHigh = pack128 (mask64 (generated a b 1)) (mask64 (generated a b 2)))
    (second : V128)
    (secondIs : second = advExtract64 (propagated (speculative (low a) (low b) inLow) inLow)
      (propagated (speculative (high a) (high b) inHigh) inHigh) 1) :
    numberBytes (speculative (low a) (low b) inLow).toNat 16 ++
        numberBytes (zip128 (fun x y => x - y) (speculative (high a) (high b) inHigh)
          (repair (speculative (high a) (high b) inHigh) second)).toNat 16 =
      numberBytes (a + b).toNat 32 ∧
    lane64 (zip128 (fun a b => mask64 (BitVec.ult a b)) (zip128 (fun x y => x + y) (high a) (high b)) (high a) |||
        (propagated (speculative (high a) (high b) inHigh) inHigh |||
          zip128 (fun a b => mask64 (a == b)) (speculative (high a) (high b) inHigh) (~~~0) &&&
            repair (speculative (high a) (high b) inHigh) second)) 1 =
      mask64 (decide (2 ^ 256 ≤ a.toNat + b.toNat)) := by
  subst inLowIs inHighIs secondIs
  obtain ⟨l0, l1, l2, l3, flag⟩ := sum_lanes a b
  obtain ⟨r2, r3, rf⟩ := lane_repair (lane64 a 1 + lane64 b 1) (lane64 a 2 + lane64 b 2) (lane64 a 3 + lane64 b 3)
    (generated a b 0) (generated a b 1) (generated a b 2) (generated a b 3)
    (generated_not_full a b 1) (generated_not_full a b 2) (generated_not_full a b 3)
  simp only [speculative, propagated, repair, low, high, zip128_pack128, adv_incoming, and128, or128,
    zero128, ones128]
  refine ⟨?_, ?_⟩
  · rw [numberBytes_halves (a + b)]
    simp only [low, high, l0, l1, l2, l3, sub_zero64, or_zero64]
    rw [r2, r3, sub_mask64]
  · rw [flag, lane128_1]
    exact rf

theorem sub_zero128 (s : V128) : zip128 (fun x y => x - y) s 0 = s := by
  apply eq_of_lane64_eq128
  intro i lane
  simp only [zip128, zero128]
  match i, lane with
  | 0, _ => simp
  | 1, _ => simp

theorem and_zero128 (x : V128) : x &&& 0 = 0 := by simp
theorem zero_or128 (x : V128) : 0 ||| x = x := by simp
theorem or_zero128 (x : V128) : x ||| 0 = x := by simp
theorem adv_zero_zero : advExtract64 (0 : V128) 0 1 = 0 := by decide

theorem repair_quiet (s : V128) : repair s 0 = 0 := by
  simp only [repair, and_zero128, adv_zero_zero, zero_or128]

/-- With no carry owed to the high half, the speculative halves are the sum. -/
theorem fast_sum (a b : V256) (inLow inHigh : V128)
    (inLowIs : inLow = pack128 0 (mask64 (generated a b 0)))
    (inHighIs : inHigh = pack128 (mask64 (generated a b 1)) (mask64 (generated a b 2)))
    (guard : advExtract64 (propagated (speculative (low a) (low b) inLow) inLow)
      (propagated (speculative (high a) (high b) inHigh) inHigh) 1 = 0) :
    numberBytes (speculative (low a) (low b) inLow).toNat 16 ++
        numberBytes (speculative (high a) (high b) inHigh).toNat 16 =
      numberBytes (a + b).toNat 32 := by
  have whole := (halves_sum a b inLow inHigh inLowIs inHighIs _ rfl).1
  rwa [guard, repair_quiet, sub_zero128] at whole

/-- With no lane propagating, the speculative halves are the sum and the top lane's carry is the flag. -/
theorem fast_carry (a b : V256) (inLow inHigh : V128)
    (inLowIs : inLow = pack128 0 (mask64 (generated a b 0)))
    (inHighIs : inHigh = pack128 (mask64 (generated a b 1)) (mask64 (generated a b 2)))
    (guard : propagated (speculative (low a) (low b) inLow) inLow |||
      propagated (speculative (high a) (high b) inHigh) inHigh = 0) :
    numberBytes (speculative (low a) (low b) inLow).toNat 16 ++
        numberBytes (speculative (high a) (high b) inHigh).toNat 16 =
      numberBytes (a + b).toNat 32 ∧
    (if 0#64 < lane64 (zip128 (fun a b => mask64 (BitVec.ult a b)) (zip128 (fun x y => x + y) (high a) (high b))
        (high a)) 1 then 1#32 else 0#32) =
      UInt256Proof.AddSubtractScalar.flagWord (UInt256Proof.AddSubtractScalar.addFlag a b) := by
  obtain ⟨quietLow, quietHigh⟩ := BitVec.or_eq_zero_iff.mp guard
  have second : advExtract64 (propagated (speculative (low a) (low b) inLow) inLow)
      (propagated (speculative (high a) (high b) inHigh) inHigh) 1 = 0 := by
    rw [quietLow, quietHigh]; decide
  refine ⟨fast_sum a b inLow inHigh inLowIs inHighIs second, ?_⟩
  have flag := (halves_sum a b inLow inHigh inLowIs inHighIs _ rfl).2
  rw [second, repair_quiet, and_zero128, or_zero128] at flag
  simp only [quietHigh, BitVec.or_zero] at flag
  rw [flag, mask64_positive, UInt256Proof.AddSubtractScalar.flagWord_eq, UInt256Proof.AddSubtractScalar.addFlag]


/-- The repaired carry-out of the top lane, as the overflow flag word. -/
theorem repair_flag (a b : V256) (inLow inHigh : V128)
    (inLowIs : inLow = pack128 0 (mask64 (generated a b 0)))
    (inHighIs : inHigh = pack128 (mask64 (generated a b 1)) (mask64 (generated a b 2)))
    (second : V128)
    (secondIs : second = advExtract64 (propagated (speculative (low a) (low b) inLow) inLow)
      (propagated (speculative (high a) (high b) inHigh) inHigh) 1) :
    (if 0#64 < lane64 (zip128 (fun a b => mask64 (BitVec.ult a b)) (zip128 (fun x y => x + y) (high a) (high b))
        (high a) |||
        (propagated (speculative (high a) (high b) inHigh) inHigh |||
          zip128 (fun a b => mask64 (a == b)) (speculative (high a) (high b) inHigh) (~~~0) &&&
            repair (speculative (high a) (high b) inHigh) second)) 1 then 1#32 else 0#32) =
      UInt256Proof.AddSubtractScalar.flagWord (UInt256Proof.AddSubtractScalar.addFlag a b) := by
  rw [(halves_sum a b inLow inHigh inLowIs inHighIs second secondIs).2, mask64_positive,
    UInt256Proof.AddSubtractScalar.flagWord_eq, UInt256Proof.AddSubtractScalar.addFlag]

/-- The ARM repair path's readback: both halves stored early, private stores, then the high half stored again. -/
theorem repair_readback {m0 m m1 m2 m2' m3 : CIL.Safety.Memory} {this : Reference} {lo hi hi' watermark : Nat}
    (w0 : write m this (numberBytes lo 16) 1 = .ok m1)
    (w1 : write m1 { this with offset := this.offset + 16 } (numberBytes hi 16) 1 = .ok m2)
    (between : MemoryBelow watermark m2 m2') (old : this.allocation < watermark)
    (w2 : write m2' { this with offset := this.offset + 16 } (numberBytes hi' 16) 1 = .ok m3)
    (framed : Confined [(this, 32)] m0 m3) (formed : m0.WellFormed) (writable : access m0 this 32 1 true = .ok ()) :
    read m3 this 32 1 = .ok (numberBytes lo 16 ++ numberBytes hi' 16) := by
  obtain ⟨allocation, ready⟩ :=
    access_requirements ((framed.access_write this (formed.access_bound writable) 32 1).trans writable)
  have r0 := write_readback _ _ _ _ _ w0
  have r2 := write_readback _ _ _ _ _ w2
  rw [numberBytes_length] at r0 r2
  have kept := write_preserves_disjoint_read w1 r0 (Or.inr (Or.inl (by simp)))
  rw [← between.read this old] at kept
  exact read_append (left := 16) (right := 16) ready.access
    (write_preserves_disjoint_read w2 kept (Or.inr (Or.inl (by simp)))) r2

/-- A 16-byte store to the high half of a 32-byte output stays within it. -/
theorem high_write_within {m m' : CIL.Safety.Memory} {this : Reference} {v : Nat}
    (w : write m { this with offset := this.offset + 16 } (numberBytes v 16) 1 = .ok m') : Confined [(this, 32)] m m' :=
  Confined.write_within (footprint := [(this, 32)]) w
    ⟨(this, 32), List.mem_singleton_self _, rfl, by simp, by simp [numberBytes_length]⟩

theorem ripple_arm_n2 (l0 l1 l2 l3 b : BitVec 64) (h0 : l0 + b < l0) (h1 : l1 + 1#64 = 0#64) (h2 : ¬l2 + 1#64 = 0#64) :
    words (l0 + b) (l1 + 1#64) (l2 + 1#64) l3 = words l0 l1 l2 l3 + b.setWidth 256 ∧
      ¬2 ^ 256 ≤ (words l0 l1 l2 l3).toNat + (b.setWidth 256).toNat := by
  rw [h1]; exact ripple_n2 l0 l1 l2 l3 b h0 h1 h2

/-- The ARM ripple's last step: limb 3 is incremented unconditionally and its wrap is the carry out. -/
theorem ripple_arm_3 (l0 l1 l2 l3 b : BitVec 64) (h0 : l0 + b < l0) (h1 : l1 + 1#64 = 0#64) (h2 : l2 + 1#64 = 0#64) :
    words (l0 + b) (l1 + 1#64) (l2 + 1#64) (l3 + 1#64) = words l0 l1 l2 l3 + b.setWidth 256 ∧
      (2 ^ 256 ≤ (words l0 l1 l2 l3).toNat + (b.setWidth 256).toNat ↔ l3 + 1#64 = 0#64) := by
  rw [h1, h2]
  by_cases h3 : l3 + 1#64 = 0#64
  · have r := ripple_c3 l0 l1 l2 l3 b h0 h1 h2 h3
    rw [h3]; exact ⟨r.1, iff_of_true r.2 rfl⟩
  · exact ⟨(ripple_n3 l0 l1 l2 l3 b h0 h1 h2 h3).1, iff_of_false (ripple_n3 l0 l1 l2 l3 b h0 h1 h2 h3).2 h3⟩

/-- A helper contract for a call whose caller discards the returned flag. -/
def discardingHelper (operation : BitVec 256 → BitVec 256 → BitVec 256) (detect : BitVec 32) :
    MethodContract BinaryInput (BitVec 32) where
  args i := [.reference (.address i.left), .reference (.address i.right), .reference (.address i.output),
    .scalar (.i32 detect)]
  results v := [.scalar (.i32 v)]
  pre i m := ValidCall m [⟨i.left, 32⟩, ⟨i.right, 32⟩] [⟨i.output, 32⟩]
  footprint i := [(i.output, 32)]
  post i initial final _ := True ∧
    read final i.output 32 1 = .ok (numberBytes (operation (inputValue initial i.left) (inputValue initial i.right)).toNat 32)


set_option hygiene false in
/-- `AddVector128` on ARM up to the guard split: both halves stored early, carry masks staged in locals. -/
macro "arm_vector_enter" : tactic => `(tactic| (
  scalar_frame (vectorEntry.checked memory left right output)
  have leftRead := valid.input_snapshot ⟨left, 32⟩ (by simp)
  have rightRead := valid.input_snapshot ⟨right, 32⟩ (by simp)
  have leftIn := (preserved.read left leftOld 32 1).trans leftRead
  have rightIn := (preserved.read right rightOld 32 1).trans rightRead
  have leftLo := read_slice_bytes_zero formed leftIn 16 (by decide) (by decide)
  have rightLo := read_slice_bytes_zero formed rightIn 16 (by decide) (by decide)
  have leftHi := read_slice_bytes formed leftIn 16 16 (by decide) (by decide)
  have rightHi := read_slice_bytes formed rightIn 16 16 (by decide) (by decide)
  have leftLoadLo := loadValue_of_read (by decide) leftLo
  have rightLoadLo := loadValue_of_read (by decide) rightLo
  have leftLoadHi := loadValue_of_read (by decide) leftHi
  have rightLoadHi := loadValue_of_read (by decide) rightHi
  have entryWritable := valid.writable ⟨output, 32⟩ (by simp)
  have entryFormed := valid.wellFormed
  cil_contract_steps (snapshots := frame.snapshots) [enter.setup, validIn, leftIn, rightIn, leftLoadLo, rightLoadLo,
    leftLoadHi, rightLoadHi]
  have owned := fun id member => ((enterFrame_fresh _ _ _ _ _ enter.setup).2 id member).1
  obtain ⟨leftLow, leftHigh⟩ := halves_value ((⟨left, 32⟩ : ArgumentView).bytes memory) (by simp)
  obtain ⟨rightLow, rightHigh⟩ := halves_value ((⟨right, 32⟩ : ArgumentView).bytes memory) (by simp)
  have early := two_half_writes written_1 written_2 validIn.wellFormed (validIn.writable ⟨output, 32⟩ (by simp))
  have entered := (Confined.ofMemoryBelow (footprint := [(output, 32)]) preserved (Nat.le_refl _) (by omega)).trans
    early.1
  split))

set_option hygiene false in
/-- The ARM quiet branch: the early half stores are the result; leaves the flag and byte goals. -/
macro "arm_vector_quiet" : tactic => `(tactic| (
  cil_contract_steps (snapshots := localSnapshots_13) [leftIn, rightIn]
  simp only [leftLow, leftHigh, rightLow, rightHigh] at guard written_1 written_2 early entered ⊢
  have framed := ((entered.then_below localBelow_11 localGrown_11).then_below localBelow_12 localGrown_12).then_below
    localBelow_13 localGrown_13
  have readback := ((localBelow_11.trans (localBelow_12.trans localBelow_13)).read output outputOld 32 1).trans early.2
  obtain ⟨framed, readback⟩ := frame_finish outputOld (MemoryBelow.refl _ memory) (Nat.le_refl _) framed owned readback
  refine ⟨framed, _, rfl, ?_, readback.trans ?_⟩ <;>
    try rw [UInt256Proof.WideComparison.inputValue_byteNumber, UInt256Proof.WideComparison.inputValue_byteNumber]))

set_option hygiene false in
/-- The ARM repair branch: the high half is stored again; leaves the flag and byte goals. -/
macro "arm_vector_repaired" : tactic => `(tactic| (
  cil_contract_steps (snapshots := localSnapshots_13) [leftIn, rightIn]
  simp only [leftLow, leftHigh, rightLow, rightHigh] at written_1 written_2 written_3 early entered ⊢
  have framed := (((((((((entered.then_below localBelow_11 localGrown_11).then_below localBelow_12
    localGrown_12).then_below localBelow_13 localGrown_13).then_below localBelow_14 localGrown_14).then_below
    localBelow_15 localGrown_15).then_below localBelow_16 localGrown_16).then_below localBelow_17
    localGrown_17).then_below localBelow_18 localGrown_18).then_below localBelow_19 localGrown_19).trans
    (high_write_within written_3)
  have between := localBelow_11.trans (localBelow_12.trans (localBelow_13.trans (localBelow_14.trans
    (localBelow_15.trans (localBelow_16.trans (localBelow_17.trans (localBelow_18.trans localBelow_19)))))))
  have readback := repair_readback written_1 written_2 between outputOld written_3 framed entryFormed entryWritable
  obtain ⟨framed, readback⟩ := frame_finish outputOld (MemoryBelow.refl _ memory) (Nat.le_refl _) framed owned readback
  refine ⟨framed, _, rfl, ?_, readback.trans ?_⟩ <;>
    try rw [UInt256Proof.WideComparison.inputValue_byteNumber, UInt256Proof.WideComparison.inputValue_byteNumber]))

/-- The incoming carry of the low half: none into lane 0, lane 0's carry into lane 1. -/
macro "incoming_low" : tactic => `(tactic| first
  | (simp only [low, zip128_pack128]; done)
  | (simp only [low, zip128_pack128, adv_incoming_zero]; done)
  | (simp only [low, zip128_pack128, zero128, adv_incoming]; done)
  | (simp only [low, zip128_pack128, sse_incoming_low]; done))

/-- The incoming carry of the high half: the carries out of lanes 1 and 2. -/
macro "incoming_high" : tactic => `(tactic| first
  | (simp only [low, high, zip128_pack128, adv_incoming]; done)
  | (simp only [low, high, zip128_pack128, sse_incoming_high]; done))

set_option hygiene false in
/-- ARM `AddVector128` with the flag discarded (detect 0). -/
macro "add_vector128_arm" : tactic => `(tactic| (
  arm_vector_enter
  next guard =>
    arm_vector_quiet
    · exact True.intro
    · exact congrArg Except.ok (fast_sum _ _ _ _ (by incoming_low) (by incoming_high) guard)
  next guard =>
    arm_vector_repaired
    · exact True.intro
    · exact congrArg Except.ok (halves_sum _ _ _ _ (by incoming_low) (by incoming_high) _ rfl).1))

set_option hygiene false in
/-- ARM `AddVector128` reporting the carry out (detect 1). -/
macro "add_vector128_arm_carry" : tactic => `(tactic| (
  arm_vector_enter
  next guard =>
    arm_vector_quiet
    · exact (fast_carry _ _ _ _ (by incoming_low) (by incoming_high) guard).2
    · exact congrArg Except.ok (fast_carry _ _ _ _ (by incoming_low) (by incoming_high) guard).1
  next guard =>
    arm_vector_repaired
    · exact repair_flag _ _ _ _ (by incoming_low) (by incoming_high) _ rfl
    · exact congrArg Except.ok (halves_sum _ _ _ _ (by incoming_low) (by incoming_high) _ rfl).1))

set_option hygiene false in
/-- ARM `AddScalarUInt64`: limb 0 adds the word, then each carry increments the next limb; limb 3's wrap is the flag. -/
macro "add_operand_arm" : tactic => `(tactic| (
  rintro ⟨source, word, output⟩ memory (valid : ValidCall memory [⟨source, 32⟩] [⟨output, 32⟩])
  store_order
  have enter := operandEntry.checked memory source word output valid.wellFormed
  repeat obtain ⟨_, enter⟩ : ∃ _, _ := enter
  have frame := enter.frame [(output, 32)]
  have homes := frame.homes
  have formed := frame.wellFormed
  have outputOld : output.allocation < memory.nextIdentity := valid.output_bound (output := ⟨output, 32⟩) (by simp)
  have validIn := valid.after_enterFrame enter.setup
  have preserved := enter.entryMemory.kept
  have grown := enter.entryMemory.grown
  let W := (⟨source, 32⟩ : ArgumentView).word memory
  cil_contract_steps (snapshots := frame.snapshots) [enter.setup, validIn, stored]
  split
  next n0 =>
    cil_contract_steps (snapshots := localSnapshots_5) [stored]
    operand_leaf ripple_n0 _ (W 8) (W 16) (W 24) _ (BitVec.not_lt.mpr n0)
  next c0 =>
    cil_contract_steps (snapshots := localSnapshots_5) [stored]
    split
    next n1 =>
      cil_contract_steps (snapshots := localSnapshots_6) [stored]
      operand_leaf ripple_n1 _ (W 8) (W 16) (W 24) _ (BitVec.not_le.mp c0) n1
    next c1 =>
      cil_contract_steps (snapshots := localSnapshots_6) [stored]
      split
      next n2 =>
        cil_contract_steps (snapshots := localSnapshots_7) [stored]
        operand_leaf ripple_arm_n2 _ (W 8) (W 16) (W 24) _ (BitVec.not_le.mp c0) (Decidable.of_not_not c1) n2
      next c2 =>
        cil_contract_steps (snapshots := localSnapshots_7) [stored]
        case precondition => simp only [limbStore]; exact ValidCall.word_pre validIn
        case postcondition =>
          have r := ripple_arm_3 _ (W 8) (W 16) (W 24) _ (BitVec.not_le.mp c0) (Decidable.of_not_not c1)
            (Decidable.of_not_not c2)
          have owned := fun id member => ((enterFrame_fresh _ _ _ _ _ enter.setup).2 id member).1
          obtain ⟨framed, readback⟩ := frame_finish outputOld preserved (by omega) call_1.framed owned call_1.post
          refine ⟨framed, _, rfl, ?_, readback.trans ?_⟩
          · rw [flagWord_eq, addFlag, inputValue_words]
            by_cases h3 : W 24 + 1#64 = 0#64
            · rw [ite_eq_left_of_eq_true _ _ (eq_true h3), decide_eq_true (r.2.mpr h3)]; rfl
            · rw [ite_eq_right_of_eq_false _ _ (eq_false h3), decide_eq_false (mt r.2.mp h3)]; rfl
          · rw [inputValue_words]; exact congrArg (fun v : BitVec 256 => Except.ok (numberBytes v.toNat 32)) r.1))

set_option hygiene false in
/-- The wide-operand finish of an `AddScalar`: the vector call's result and flag are the method's. -/
macro "add_wide_finish " stored:ident : tactic => `(tactic| (
  obtain ⟨reported, readback⟩ := call_1.post
  have owned := fun id member => ((enterFrame_fresh _ _ _ _ _ enter.setup).2 id member).1
  obtain ⟨framed, readback⟩ := frame_finish outputOld preserved
    (show memory.nextIdentity ≤ ($stored).nextIdentity by omega) call_1.framed owned readback
  refine ⟨framed, _, rfl, ?_, readback.trans ?_⟩ <;>
    first
    | exact True.intro
    | simp only [reported, flagWord_extend, inputValue_below preserved leftOld, inputValue_below preserved rightOld]))

set_option hygiene false in
/-- ARM `AddScalar`: both operands wide take `AddVector128`; a narrow operand takes `AddScalarUInt64`. -/
macro "add_scalar128_arm" : tactic => `(tactic| (
  scalar_frame (scalarEntry.checked memory left right output)
  cil_contract_steps (snapshots := frame.snapshots) [enter.setup, validIn, operand_holds, vector_holds, stored]
  split
  next rightWide =>
    cil_contract_steps (snapshots := localSnapshots) [operand_holds, vector_holds, stored]
    split
    next leftWide =>
      cil_contract_steps (snapshots := localSnapshots) [operand_holds, vector_holds, stored]
      add_wide_finish storedLocal
    next leftNarrow =>
      cil_contract_steps (snapshots := localSnapshots) [operand_holds, vector_holds, stored]
      narrow_leaf storedLocal_1 left leftNarrow (first | rw [addFlag, addFlag, Nat.add_comm] | rw [BitVec.add_comm])
  next rightNarrow =>
    cil_contract_steps (snapshots := localSnapshots) [operand_holds, vector_holds, stored]
    narrow_leaf storedLocal right rightNarrow skip))

set_option hygiene false in
/-- SSE `AddVector128`: quiet carries store both halves, otherwise four `AddWithCarry` steps and `StoreLimbs`. -/
macro "add_vector128_sse" : tactic => `(tactic| (
  scalar_frame (vectorEntry.checked memory left right output detect)
  have leftRead := valid.input_snapshot ⟨left, 32⟩ (by simp)
  have rightRead := valid.input_snapshot ⟨right, 32⟩ (by simp)
  have leftIn := (preserved.read left leftOld 32 1).trans leftRead
  have rightIn := (preserved.read right rightOld 32 1).trans rightRead
  have leftLo := read_slice_bytes_zero formed leftIn 16 (by decide) (by decide)
  have rightLo := read_slice_bytes_zero formed rightIn 16 (by decide) (by decide)
  have leftHi := read_slice_bytes formed leftIn 16 16 (by decide) (by decide)
  have rightHi := read_slice_bytes formed rightIn 16 16 (by decide) (by decide)
  have leftLoadLo := loadValue_of_read (by decide) leftLo
  have rightLoadLo := loadValue_of_read (by decide) rightLo
  have leftLoadHi := loadValue_of_read (by decide) leftHi
  have rightLoadHi := loadValue_of_read (by decide) rightHi
  have d16 := homes.distinct 15 16 _ _ _ _ (by decide) rfl rfl
  have d17 := homes.distinct 15 17 _ _ _ _ (by decide) rfl rfl
  have d18 := homes.distinct 15 18 _ _ _ _ (by decide) rfl rfl
  have d19 := homes.distinct 15 19 _ _ _ _ (by decide) rfl rfl
  cil_contract_steps (snapshots := frame.snapshots) [enter.setup, validIn, leftIn, rightIn, leftLoadLo, rightLoadLo,
    leftLoadHi, rightLoadHi, carry_holds, stored]
  split
  next guard =>
    cil_contract_steps (snapshots := localSnapshots_13) [carry_holds, stored, leftIn, rightIn, d16, d17, d18, d19]
    obtain ⟨leftLow, leftHigh⟩ := halves_value ((⟨left, 32⟩ : ArgumentView).bytes memory) (by simp)
    obtain ⟨rightLow, rightHigh⟩ := halves_value ((⟨right, 32⟩ : ArgumentView).bytes memory) (by simp)
    simp only [leftLow, leftHigh, rightLow, rightHigh] at guard written_1 written_2 ⊢
    have validLast := ‹ValidCall storedLocal_13 _ _›
    obtain ⟨framed, readback⟩ := two_half_writes written_1 written_2 validLast.wellFormed
      (validLast.writable ⟨output, 32⟩ (by simp))
    have owned := fun id member => ((enterFrame_fresh _ _ _ _ _ enter.setup).2 id member).1
    obtain ⟨framed, readback⟩ := frame_finish outputOld preserved (by omega) framed owned readback
    refine ⟨framed, _, rfl, ?_, readback.trans ?_⟩ <;>
      rw [UInt256Proof.WideComparison.inputValue_byteNumber, UInt256Proof.WideComparison.inputValue_byteNumber]
    · exact (fast_carry _ _ _ _ (by incoming_low) (by incoming_high) guard).2
    · exact congrArg Except.ok (fast_carry _ _ _ _ (by incoming_low) (by incoming_high) guard).1
  next guard =>
    cil_contract_steps (snapshots := localSnapshots_13) [carry_holds, stored, leftIn, rightIn, d16, d17, d18, d19]
    chain_finish carry_chain))

set_option hygiene false in
/-- SSE `AddScalar`: a narrow operand takes `AddScalarUInt64`, otherwise `AddVector128` with the bool detect. -/
macro "add_scalar128_sse" : tactic => `(tactic| (
  scalar_frame (scalarEntry.checked memory left right output detect)
  cil_contract_steps (snapshots := frame.snapshots)
    [enter.setup, validIn, operand_holds, vector_holds (CIL.NarrowKind.unsigned8.extend detect), stored]
  split
  next rightWide =>
    cil_contract_steps (snapshots := localSnapshots)
      [operand_holds, vector_holds (CIL.NarrowKind.unsigned8.extend detect), stored]
    split
    next leftWide =>
      cil_contract_steps (snapshots := localSnapshots_1)
        [operand_holds, vector_holds (CIL.NarrowKind.unsigned8.extend detect), stored]
      add_wide_finish storedLocal_1
    next leftNarrow =>
      cil_contract_steps (snapshots := localSnapshots_1)
        [operand_holds, vector_holds (CIL.NarrowKind.unsigned8.extend detect), stored]
      narrow_leaf storedLocal_1 left leftNarrow (first | rw [addFlag, addFlag, Nat.add_comm] | rw [BitVec.add_comm])
  next rightNarrow =>
    cil_contract_steps (snapshots := localSnapshots)
      [operand_holds, vector_holds (CIL.NarrowKind.unsigned8.extend detect), stored]
    narrow_leaf storedLocal right rightNarrow skip))

end UInt256Proof.AddVector128

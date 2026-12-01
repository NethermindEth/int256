import CIL
import UInt256.Safety.AddSubtractMethodContract
import UInt256.LookupTable

/-! The vector `SubtractImpl` against `reportingBinary`: the speculative borrow lanes, the cascade table
    read through `BroadcastLookup`, and tactics that step each extraction; hygiene is off so they see
    the names a proof binds (`implBody`, `lookupBody`, `lookupIndex`, `lookupSite`, `entry`). -/

namespace UInt256Proof.SubtractVector
open CIL.Vector CIL.Safety UInt256Model.Safety

/-- `BroadcastLookup` returns a span over the static table, reading back `bytes` and keeping the world. -/
def lookupContract (bytes : List (BitVec 8)) (program : CIL.Program) : MethodContract Unit Reference where
  args _ := []
  results reference := [.bufferSpan ⟨.address reference, 512, 1, false⟩]
  pre _ memory := memory.WellFormed ∧ StaticWorldValid (programStaticDescriptors program) memory
  footprint _ := []
  post _ _ final reference := final.WellFormed ∧
    StaticWorldValid (programStaticDescriptors program) final ∧ read final reference 512 1 = .ok bytes ∧
    SpanView.validate ⟨.address reference, 512, 1, false⟩ final = .ok ()

/-- The 16 rows of the carry table: row i holds lane j = bit j of i. -/
@[irreducible] def cascadeTable : List (BitVec 8) :=
  (List.range 16).flatMap fun i => numberBytes (UInt256Proof.SIMD.cascadeVector (BitVec.ofNat 32 i)).toNat 32
theorem table_rows : ∀ index : Fin 16,
    (cascadeTable.drop (32 * index.val)).take 32 =
      numberBytes (UInt256Proof.SIMD.cascadeVector (BitVec.ofNat 32 index.val)).toNat 32 := by
  decide +kernel

theorem masked_bound (index : BitVec 32) : (index &&& 15#32).toNat < 16 := by
  rw [BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- A masked index selects one in-bounds 32-byte row, which decodes to its cascade vector. -/
theorem table_row (memory : Memory) (reference : Reference) (wf : memory.WellFormed)
    (loaded : read memory reference 512 1 = .ok cascadeTable) (index : BitVec 32) :
    add memory reference 32 (BitVec.ofInt 64 ((BitVec.setWidth 64 (index &&& 15#32)).toNat : Int)) =
        .ok { reference with offset := reference.offset + 32 * (index &&& 15#32).toNat } ∧
      loadValue memory (.address { reference with offset := reference.offset + 32 * (index &&& 15#32).toNat }) 32 =
        .ok (.v256 (UInt256Proof.SIMD.cascadeVector (index &&& 15#32))) := by
  have small := masked_bound index
  have ready := read_access loaded
  obtain ⟨allocation, requirements⟩ := access_requirements ready
  have offset : BitVec.ofInt 64 ((BitVec.setWidth 64 (index &&& 15#32)).toNat : Int) =
      BitVec.ofNat 64 (index &&& 15#32).toNat := by
    rw [BitVec.ofInt_natCast]
    congr 1
  refine ⟨?_, ?_⟩
  · rw [offset]
    exact requirements.add_slice wf 32 (index &&& 15#32).toNat 32 (by decide) (by omega)
  · have row := read_slice_bytes wf loaded (32 * (index &&& 15#32).toNat) 32 (by decide) (by omega)
    rw [table_rows ⟨(index &&& 15#32).toNat, small⟩] at row
    have same : BitVec.ofNat 32 (index &&& 15#32).toNat = index &&& 15#32 := by simp
    rw [same] at row
    simpa [numericOfWidth] using load_scalar_of_read (by decide) row

theorem bextr_bit (x : CIL.W32) :
    (BitVec.setWidth 32 (BitVec.setWidth 8 (CIL.Vector.bextr32 x 4 1))).toNat ≤ 1 := by
  have h : ((x >>> 4) &&& BitVec.ofNat 32 (2 ^ min 1 (32 - 4) - 1)).toNat ≤ 1 := by
    rw [BitVec.toNat_and]; exact Nat.le_trans Nat.and_le_right (by decide)
  simp only [CIL.Vector.bextr32, show ¬ (4 ≥ 32) from by decide, ite_false, BitVec.toNat_setWidth]
  exact Nat.le_trans (Nat.mod_le _ _) (Nat.le_trans (Nat.mod_le _ _) h)
section Lanes
open CIL

/-- Lane flags of the cascade: bit `i` is the borrow into lane `i` of `a - b`. -/
theorem slow_borrow (a b : V256) {i : Nat} (lane : i ≤ 4) :
    (moveMask64 (zip256 (fun x y => mask64 (x == y)) a b) ^^^
      (moveMask64 (zip256 (fun x y => mask64 (x == y)) a b) +
        2 * moveMask64 (zip256 (fun x y => mask64 (BitVec.ult x y)) a b))).getLsbD i =
      subBorrow (64 * i) a b := by
  rw [two_mul_eq_shiftLeft]
  exact cascade_sub256 a b lane

/-- The table row selected by the masked cascade subtracts every borrow into lanes 1 to 3. -/
theorem slow_value (a b : V256) :
    zip256 (· - ·) (zip256 (· - ·) a b)
      (UInt256Proof.SIMD.cascadeVector ((moveMask64 (zip256 (fun x y => mask64 (x == y)) a b) ^^^
        (moveMask64 (zip256 (fun x y => mask64 (x == y)) a b) +
          2 * moveMask64 (zip256 (fun x y => mask64 (BitVec.ult x y)) a b))) &&& 15#32)) = a - b := by
  rw [sub256_lanes a b, UInt256Proof.SIMD.cascadeVector]
  simp only [BitVec.getLsbD_and, slow_borrow a b (show 0 ≤ 4 by decide), slow_borrow a b (show 1 ≤ 4 by decide),
    slow_borrow a b (show 2 ≤ 4 by decide), slow_borrow a b (show 3 ≤ 4 by decide), show subBorrow (64 * 0) a b = false from subBorrow_lane_zero a b, show (15#32).getLsbD 0 = true from rfl, show (15#32).getLsbD 1 = true from rfl,
    show (15#32).getLsbD 2 = true from rfl, show (15#32).getLsbD 3 = true from rfl, Bool.and_true, Bool.false_eq_true,
    ite_false, Nat.reduceMul]

/-- The returned slow-path flag is bit 4 of the cascade sum, the borrow out of `a - b`. -/
theorem slow_flag (a b : V256) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (bextr32 (moveMask64 (zip256 (fun x y => mask64 (x == y)) a b) +
        2 * moveMask64 (zip256 (fun x y => mask64 (BitVec.ult x y)) a b)) 4 1)) =
      if a.toNat < b.toNat then 1 else 0 := by
  have top := slow_borrow a b (show 4 ≤ 4 by decide)
  rw [BitVec.getLsbD_xor, getLsbD_moveMask64, show (64 * 4 : Nat) = 256 from rfl, subBorrow_width] at top
  simp only [show decide (4 < 4) = false from rfl, Bool.false_and, Bool.false_xor] at top
  generalize moveMask64 (zip256 (fun x y => mask64 (x == y)) a b) +
    2 * moveMask64 (zip256 (fun x y => mask64 (BitVec.ult x y)) a b) = sum at top
  have bit : sum.getLsbD 4 = decide (a.toNat < b.toNat) := by
    rw [top]; rfl
  apply BitVec.eq_of_getLsbD_eq
  intro i inWord
  by_cases borrow : a.toNat < b.toNat
  · simp only [borrow, ite_true]
    simp [bextr32, BitVec.getLsbD_setWidth, inWord]
    intro zero
    subst zero
    exact ⟨by decide, by simpa [borrow] using bit⟩
  · simp only [borrow, ite_false]
    simp [bextr32, BitVec.getLsbD_setWidth, inWord]
    intro _ set zero
    subst zero
    exact borrow (of_decide_eq_true (bit.symm.trans set))


theorem mask64_eq_zero {p : Bool} (zero : mask64 p = 0) : p = false := by
  cases p
  · rfl
  · exact absurd zero (by decide)

theorem add_mask64 (x : W64) (p : Bool) : x + mask64 p = x - (if p then 1 else 0) := by
  cases p <;> simp [mask64] <;> bv_omega

/-- A lane flag of the fast guard: no borrow out of lane `i` reaches an equal lane `i + 1`. -/
theorem fast_isolated (a b : V256) {i : Nat} (lane : i < 3)
    (guard : zip256 (fun x y => mask64 (x == y)) a b &&&
      pack256 0 (mask64 ((lane64 a 0).ult (lane64 b 0))) (mask64 ((lane64 a 1).ult (lane64 b 1)))
        (mask64 ((lane64 a 2).ult (lane64 b 2))) = 0) :
    (lane64 a (i + 1) == lane64 b (i + 1) && (lane64 a i).ult (lane64 b i)) = false := by
  have selected := congrArg (lane64 · (i + 1)) guard
  simp only [lane64_and, lane64_zip256 _ _ _ (show i + 1 < 4 by omega)] at selected
  apply mask64_eq_zero
  rw [← mask64_and_mask64]
  have zero : lane64 (0 : V256) (i + 1) = 0 := by simp [lane64]
  match i, lane with
  | 0, _ => rw [lane256_1] at selected; exact selected.trans zero
  | 1, _ => rw [lane256_2] at selected; exact selected.trans zero
  | 2, _ => rw [lane256_3] at selected; exact selected.trans zero

/-- Under the fast guard every lane's borrow out is its own comparison. -/
theorem fast_borrows (a b : V256)
    (guard : zip256 (fun x y => mask64 (x == y)) a b &&&
      pack256 0 (mask64 ((lane64 a 0).ult (lane64 b 0))) (mask64 ((lane64 a 1).ult (lane64 b 1)))
        (mask64 ((lane64 a 2).ult (lane64 b 2))) = 0) :
    ∀ i < 4, subBorrow (64 * (i + 1)) a b = (lane64 a i).ult (lane64 b i) := by
  have b0 : subBorrow (64 * (0 + 1)) a b = (lane64 a 0).ult (lane64 b 0) :=
    subBorrow_lane_succ_of_isolated a b 0 (by rw [subBorrow_lane_zero, Bool.and_false])
  have b1 : subBorrow (64 * (1 + 1)) a b = (lane64 a 1).ult (lane64 b 1) :=
    subBorrow_lane_succ_of_isolated a b 1 (by rw [show 64 * 1 = 64 * (0 + 1) from rfl, b0]; exact fast_isolated a b (by decide) guard)
  have b2 : subBorrow (64 * (2 + 1)) a b = (lane64 a 2).ult (lane64 b 2) :=
    subBorrow_lane_succ_of_isolated a b 2 (by rw [show 64 * 2 = 64 * (1 + 1) from rfl, b1]; exact fast_isolated a b (by decide) guard)
  have b3 : subBorrow (64 * (3 + 1)) a b = (lane64 a 3).ult (lane64 b 3) :=
    subBorrow_lane_succ_of_isolated a b 3 (by rw [show 64 * 3 = 64 * (2 + 1) from rfl, b2]; exact fast_isolated a b (by decide) guard)
  intro i lane
  match i, lane with
  | 0, _ => exact b0
  | 1, _ => exact b1
  | 2, _ => exact b2
  | 3, _ => exact b3

/-- Under the fast guard the speculative difference plus the incoming masks is `a - b`. -/
theorem fast_value (a b : V256)
    (guard : zip256 (fun x y => mask64 (x == y)) a b &&&
      pack256 0 (mask64 ((lane64 a 0).ult (lane64 b 0))) (mask64 ((lane64 a 1).ult (lane64 b 1)))
        (mask64 ((lane64 a 2).ult (lane64 b 2))) = 0) :
    zip256 (· + ·) (zip256 (· - ·) a b)
      (pack256 0 (mask64 ((lane64 a 0).ult (lane64 b 0))) (mask64 ((lane64 a 1).ult (lane64 b 1)))
        (mask64 ((lane64 a 2).ult (lane64 b 2)))) = a - b := by
  have borrows := fast_borrows a b guard
  rw [sub256_lanes a b, borrows 0 (by decide), borrows 1 (by decide), borrows 2 (by decide)]
  apply eq_of_lane64_eq256
  intro i lane
  simp only [lane64_zip256 _ _ _ lane]
  match i, lane with
  | 0, _ => simp only [lane256_0]; simp
  | 1, _ => simp only [lane256_1]; exact add_mask64 _ _
  | 2, _ => simp only [lane256_2]; exact add_mask64 _ _
  | 3, _ => simp only [lane256_3]; exact add_mask64 _ _

/-- Under the fast guard the top lane's comparison is the borrow out of `a - b`. -/
theorem fast_flag (a b : V256)
    (guard : zip256 (fun x y => mask64 (x == y)) a b &&&
      pack256 0 (mask64 ((lane64 a 0).ult (lane64 b 0))) (mask64 ((lane64 a 1).ult (lane64 b 1)))
        (mask64 ((lane64 a 2).ult (lane64 b 2))) = 0) :
    (lane64 a 3).ult (lane64 b 3) = decide (a.toNat < b.toNat) := by
  rw [← fast_borrows a b guard 3 (by decide), show 64 * (3 + 1) = 256 from rfl, subBorrow_width]
  rfl

theorem allOnes64 : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64) = BitVec.allOnes 64 := rfl

/-- The AVX2 incoming mask: lane `i + 1` receives lane `i`'s comparison, lane 0 none. -/
theorem permute_incoming (a b : V256) :
    permute4x64 (zip256 (fun x y => mask64 (BitVec.ult x y)) a b) 144#8 &&&
      pack256 0#64 0xFFFFFFFFFFFFFFFF#64 0xFFFFFFFFFFFFFFFF#64 0xFFFFFFFFFFFFFFFF#64 =
      pack256 0 (mask64 ((lane64 a 0).ult (lane64 b 0))) (mask64 ((lane64 a 1).ult (lane64 b 1)))
        (mask64 ((lane64 a 2).ult (lane64 b 2))) := by
  apply eq_of_lane64_eq256
  intro i lane
  rw [lane64_and, lane64_permute4x64 _ _ lane]
  match i, lane with
  | 0, _ => simp [lane256_0, lane64_zip256]
  | 1, _ =>
    simp [lane256_1, lane64_zip256, allOnes64, show (144#8).extractLsb' (2 * 1) 2 = 0#2 from rfl]
    generalize BitVec.ult _ _ = p
    cases p <;> decide
  | 2, _ =>
    simp [lane256_2, lane64_zip256, allOnes64, show (144#8).extractLsb' (2 * 2) 2 = 1#2 from rfl]
    generalize BitVec.ult _ _ = p
    cases p <;> decide
  | 3, _ =>
    simp [lane256_3, lane64_zip256, allOnes64, show (144#8).extractLsb' (2 * 3) 2 = 2#2 from rfl]
    generalize BitVec.ult _ _ = p
    cases p <;> decide

/-- The fast path's flag: bit 3 of the less-than mask is the top lane's comparison. -/
theorem fast_reported (a b : V256) :
    (if 0 < moveMask64 (zip256 (fun x y => mask64 (BitVec.ult x y)) a b) &&& 8#32 then (1#32) else 0#32) =
      if (lane64 a 3).ult (lane64 b 3) then 1 else 0 := by
  rw [show (8#32) = BitVec.twoPow 32 3 from by decide, BitVec.and_twoPow,
    getLsbD_moveMask64_compare _ _ _ (show 3 < 4 by decide)]
  cases (lane64 a 3).ult (lane64 b 3) <;> decide

/-- Widening a 0-or-1 flag from its byte storage keeps it. -/
theorem extend_flag (p : Prop) [Decidable p] :
    NarrowKind.unsigned8.extend (if p then (1 : BitVec 32) else 0) = if decide p = true then 1 else 0 := by
  by_cases h : p <;> simp [h] <;> rfl

/-- A returned Bool flag survives its byte storage. -/
theorem extend_bit (b : Bool) :
    NarrowKind.unsigned8.extend (if b = true then (1 : BitVec 32) else 0) = if b = true then 1 else 0 := by
  cases b <;> rfl

/-- The AVX-512 borrow mask: the sign of the 0x8E borrow table, broadcast, is the lane comparison. -/
theorem ternary_borrow (a b : V256) :
    map256 (fun x => x.sshiftRight 63) (ternaryLogic a b (zip256 (· - ·) a b) 142#8) =
      zip256 (fun x y => mask64 (BitVec.ult x y)) a b := by
  apply eq_of_lane64_eq256
  intro i lane
  rw [lane64_map256 _ _ lane, lane64_zip256 _ _ _ lane, arithmetic_sign_mask, show (142#8 : BitVec 8) = 0x8E from rfl,
    ternary_subtract, lane64_or,
    lane64_andNot, lane64_andNot, lane64_xor, lane64_zip256 _ _ _ lane, ← ternary_subtract, msb_ternary_subtract]

/-- The AVX-512 incoming mask: lane `i + 1` receives lane `i`'s comparison, lane 0 none. -/
theorem align_incoming (a b : V256) :
    alignRight64 (zip256 (fun x y => mask64 (BitVec.ult x y)) a b) 0#256 3 =
      pack256 0 (mask64 ((lane64 a 0).ult (lane64 b 0))) (mask64 ((lane64 a 1).ult (lane64 b 1)))
        (mask64 ((lane64 a 2).ult (lane64 b 2))) := by
  rw [← pack256_lanes (zip256 _ a b)]
  simp only [lane64_zip256 _ _ _ (show 0 < 4 by decide), lane64_zip256 _ _ _ (show 1 < 4 by decide),
    lane64_zip256 _ _ _ (show 2 < 4 by decide), lane64_zip256 _ _ _ (show 3 < 4 by decide)]
  exact avx512_incoming _ _ _ _

/-- `align_incoming` with the zero vector as the stored result spells it. -/
theorem align_incoming' (a b : V256) :
    alignRight64 (zip256 (fun x y => mask64 (BitVec.ult x y)) a b) 0 3 =
      pack256 0 (mask64 ((lane64 a 0).ult (lane64 b 0))) (mask64 ((lane64 a 1).ult (lane64 b 1)))
        (mask64 ((lane64 a 2).ult (lane64 b 2))) := by
  rw [← pack256_lanes (zip256 _ a b)]
  simp only [lane64_zip256 _ _ _ (show 0 < 4 by decide), lane64_zip256 _ _ _ (show 1 < 4 by decide),
    lane64_zip256 _ _ _ (show 2 < 4 by decide), lane64_zip256 _ _ _ (show 3 < 4 by decide)]
  exact avx512_incoming _ _ _ _

/-- The blended AVX2 incoming mask: a zero blend of the permuted comparisons, lane 0 cleared. -/
theorem blend_incoming (a b : V256) :
    blend32 (permute4x64 (zip256 (fun x y => mask64 (BitVec.ult x y)) a b) 144#8) 0#256 3#8 =
      pack256 0 (mask64 ((lane64 a 0).ult (lane64 b 0))) (mask64 ((lane64 a 1).ult (lane64 b 1)))
        (mask64 ((lane64 a 2).ult (lane64 b 2))) := by
  rw [← pack256_lanes (zip256 _ a b)]
  simp only [lane64_zip256 _ _ _ (show 0 < 4 by decide), lane64_zip256 _ _ _ (show 1 < 4 by decide),
    lane64_zip256 _ _ _ (show 2 < 4 by decide), lane64_zip256 _ _ _ (show 3 < 4 by decide)]
  exact (congrArg (blend32 · 0 3) (avx2_permute_incoming _ _ _ _)).trans (avx2_blend_incoming _ _ _ _)

/-- `blend_incoming` with the zero vector as the stored result spells it. -/
theorem blend_incoming' (a b : V256) :
    blend32 (permute4x64 (zip256 (fun x y => mask64 (BitVec.ult x y)) a b) 144#8) 0 3#8 =
      pack256 0 (mask64 ((lane64 a 0).ult (lane64 b 0))) (mask64 ((lane64 a 1).ult (lane64 b 1)))
        (mask64 ((lane64 a 2).ult (lane64 b 2))) :=
  blend_incoming a b

end Lanes

/-- The table getter's read-only byte view over the whole 512-byte static table is valid. -/
theorem table_view_valid {m : Memory} {r : Reference} {a : Allocation} (present : m.allocations r.allocation = some a)
    (live : a.live = true) (size : a.layout.size = 512) (offset : r.offset = 0)
    (readable : access m r 512 1 false = .ok ()) :
    SpanView.validate ⟨.address r, 512, 1, false⟩ m = .ok () := by
  obtain ⟨a', req⟩ := access_requirements readable
  have same : a' = a := by have h := req.present; rw [present] at h; exact (Option.some.inj h).symm
  subst same
  have none : (a'.layout.referenceSlots.any fun slot => decide (r.offset < slot.1 + slot.2 ∧ slot.1 < r.offset + 512)) = false := by
    rw [List.any_eq_false]; intro slot member; simpa using req.layout slot member
  simp only [SpanView.validate, liveAllocation, present, live, offset, nativeLimit] at none ⊢
  simp only [Nat.zero_add] at none
  simp [size]
  rw [none]
  rfl

set_option hygiene false in
/-- The `BroadcastLookup` getter: `ldsflda` of the table, a 512-byte span, `ret`. -/
macro "subtract_lookup" : tactic => `(tactic| (
    rintro ⟨⟩ memory ⟨formed, world⟩
    obtain ⟨descriptor, sites, bytes, plain⟩ : ∃ d, lookupBody.staticSites = [(0, d)] ∧
        d.bytes = cascadeTable ∧ d.opaqueValue = false := ⟨_, rfl, by decide +kernel, by decide +kernel⟩
    have selected := program_static_sites_valid Extracted.program lookupIndex _ lookupIndex.found (0, descriptor)
      (by simp [sites])
    obtain ⟨after, reference, resolved, afterWorld, binding⟩ :=
      staticReference_valid_result descriptor _ memory formed world selected (fun h => absurd h (by simp [plain]))
    obtain ⟨offset, allocation, present, live, _, size, _, contents, loaded, known⟩ := binding
    rw [known plain, bytes] at loaded
    have length : cascadeTable.length = 512 := by decide +kernel
    rw [length] at loaded
    have afterFormed := staticReference_preserves_wellFormed _ _ _ _ formed resolved
    have address := staticAddress_resolved (body := lookupBody) (pc := 0) (by simp [CIL.Method.staticAt, sites]) resolved
    have readable := read_access loaded
    rw [bytes, length] at size
    have viewValid := table_view_valid present live size offset readable
    apply WP.enter (body := lookupBody) lookupIndex.found rfl rfl
    apply WP.step rfl rfl (by rw [step_ldsflda_eq, address])
    apply WP.step rfl rfl (by rfl)
    apply WP.step rfl rfl (by
      rw [step_newobj_memory (link := rfl) (found := by rfl) (count := rfl)]
      simp [Except.mapError, Pure.pure, Except.pure, Bind.bind, Except.bind, modelStep_memory, viewOperands, spanView, Value.hasUnspecified, CIL.Value.hasUnspecified, CIL.SpanConstructor.operation, viewOperandCount, CIL.MemoryOp.argumentCount, CIL.ArrayElement.width, staticInstruction, memoryInstruction, otherMemoryInstruction, checkedAt, viewValid, unspecifiedOperands]
      exact ⟨rfl, rfl, rfl, rfl⟩)
    have narrow : lookupBody.returnNarrow = none := rfl
    have returns : lookupBody.returnsValue = true := rfl
    have left : leaveFrame { activation := memory.nextIdentity, locals := [], owned := [] } after = after := by
      simp [leaveFrame]
    apply WP.returned rfl rfl (by
      rw [step_ret_eq]
      simp [unspecifiedOperands, Value.hasUnspecified, returnFrom, narrow, returns, checkedValue, checkedAt, viewValid]
      rfl)
    · simp [left, checkedValue, checkedAt, viewValid]
      rfl
    · rw [left]
      exact ⟨Confined.ofMemoryBelow (staticReference_preserves_memory_below _ _ _ _ resolved) (Nat.le_refl _)
        (staticReference_extends_allocations _ _ _ _ resolved).next, reference, rfl, afterFormed, afterWorld, loaded, viewValid⟩))

set_option hygiene false in
/-- `SubtractImpl` to both returns; `guarded`, `incoming` and `borrow` rewrite the profile's masks in the fast-path
    guard, the stored sum and the borrow to lane comparisons. -/
macro "subtract_impl" " [" guarded:Lean.Parser.Tactic.rwRule,* "]" " [" incoming:Lean.Parser.Tactic.rwRule,* "]"
    " [" borrow:Lean.Parser.Tactic.rwRule,* "]" : tactic => `(tactic| (
    rintro ⟨left, right, output⟩ memory ⟨valid, world⟩
    simp only [List.map, wordView] at valid
    have leftRead := valid.input_snapshot ⟨left, 32⟩ (by simp)
    have rightRead := valid.input_snapshot ⟨right, 32⟩ (by simp)
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, entered, enter⟩ :=
      entry.checked memory left right output valid.wellFormed
    have frame := enter.frame [(output, 32)]
    have homes := frame.homes
    have formed := frame.wellFormed
    have snapshots := frame.snapshots
    have leftOld : left.allocation < memory.nextIdentity := valid.input_bound (input := ⟨left, 32⟩) (by simp)
    have rightOld : right.allocation < memory.nextIdentity := valid.input_bound (input := ⟨right, 32⟩) (by simp)
    have leftIn := (enter.entryMemory.kept.read left leftOld 32 1).trans leftRead
    have rightIn := (enter.entryMemory.kept.read right rightOld 32 1).trans rightRead
    have grownE := enter.entryMemory.grown
    have owned : ∀ id ∈ [h0.allocation, h1.allocation, h2.allocation, h3.allocation, h4.allocation, h5.allocation,
        h6.allocation, h7.allocation, h8.allocation], memory.nextIdentity ≤ id := by
      simp [enter.numeric0.fresh, enter.numeric1.fresh, enter.numeric2.fresh, enter.numeric3.fresh, enter.numeric4.fresh,
        enter.numeric5.fresh, enter.numeric6.fresh, enter.numeric7.fresh, enter.numeric8.fresh]
    have worldE := enter.staticWorld _ valid.wellFormed world
    have outputOld : output.allocation < memory.nextIdentity := valid.output_bound (output := ⟨output, 32⟩) (by simp)
    have validEntered := valid.after_enterFrame enter.setup
    cil_contract_steps (snapshots := snapshots) [enter.setup, binaryArguments, leftIn, rightIn, leftOld, rightOld,
      validEntered, outputOld]
    have kept : MemoryBelow memory.nextIdentity memory storedLocal_4 := enter.entryMemory.kept.trans
      (localBelow.trans (localBelow_1.trans (localBelow_2.trans (localBelow_3.trans localBelow_4))))
    have lv : inputValue memory left = BitVec.ofNat 256 (byteNumber ((⟨left, 32⟩ : ArgumentView).bytes memory)) := rfl
    have rv : inputValue memory right = BitVec.ofNat 256 (byteNumber ((⟨right, 32⟩ : ArgumentView).bytes memory)) := rfl
    split
    next guard =>
      cil_contract_steps (snapshots := localSnapshots_5) [storedCall, outputOld]
      have framed := ((Confined.ofMemoryBelow kept (Nat.le_refl _) (by omega)).trans
        (Confined.write_within written ⟨_, List.mem_singleton_self _, rfl, by simp, by simp [numberBytes_length]⟩)).then_below
          localBelow_5 localGrown_5
      rw [$guarded,*] at guard
      refine reporting_finish outputOld framed readback ?_ ?_ ?_
      · exact owned
      · rw [$incoming,*]
        rw [fast_value _ _ guard, lv, rv]
      · rw [$borrow,*]
        rw [fast_reported, fast_flag _ _ guard, lv, rv]
    next guard =>
      cil_contract_steps (snapshots := localSnapshots_5) [storedCall, outputOld]
      cil_contract_call lookup_holds () at lookupSite []
      case precondition => exact ⟨localFormed_10, worldE⟩
      intro final table call
      obtain ⟨finalFormed, finalWorld, tableRead, tableView⟩ := call.post
      have snap11 := LocalSnapshots.after_confined_below localSnapshots_10 homes localFormed_10 call.framed (by simp [lookupContract])
      rename ValidCall storedLocal_10 _ _ => valid10
      have validF := valid10.after_confined call.framed finalFormed (by simp [lookupContract])
      rename WritableHomes storedLocal_10 _ _ _ => homes10
      have homesF := homes10.after_confined call.framed localFormed_10
      cil_contract_steps (snapshots := snap11) [validF, outputOld, tableRead, tableView, read_reference_valid _ _ _ _ _ tableRead, table_row final table finalFormed tableRead, bextr_bit]
      have f1 := (Confined.ofMemoryBelow (footprint := [(output, 32)]) kept (Nat.le_refl _) (by omega)).trans
        (Confined.write_within written ⟨_, List.mem_singleton_self _, rfl, by simp, by simp [numberBytes_length]⟩)
      have f2 := (f1.then_below (by assumption) (by omega)).trans (call.framed.widen (by simp [lookupContract]))
      have f3 := (f2.then_below localBelow_11 localGrown_11).trans
        (Confined.write_within written_1 ⟨_, List.mem_singleton_self _, rfl, by simp, by simp [numberBytes_length]⟩)
      refine reporting_finish outputOld f3 readback_1 ?_ ?_ ?_
      · exact owned
      · rw [$borrow,*]
        rw [slow_value, lv, rv]
      · rw [$borrow,*]
        rw [slow_flag, extend_flag, lv, rv]))

set_option hygiene false in
/-- `Subtract` discards the reported borrow of `SubtractImpl`. -/
macro "subtract_discard" : tactic => `(tactic| (
  rintro ⟨left, right, output⟩ memory call
  have pre := call
  obtain ⟨valid, world⟩ := call
  simp only [List.map, wordView] at valid
  cil_contract_steps [impl_holds, pre, binaryArguments] with middle value called
  exact ⟨called.framed, (), rfl, called.post.2⟩))

set_option hygiene false in
/-- `SubtractUnderflow` returns the reported borrow of `SubtractImpl` through its bool storage. -/
macro "subtract_report" : tactic => `(tactic| (
  rintro ⟨left, right, output⟩ memory call
  have pre := call
  obtain ⟨valid, world⟩ := call
  simp only [List.map, wordView] at valid
  cil_contract_steps [impl_holds, pre, binaryArguments] with middle value called
  obtain ⟨chosen, readback⟩ := called.post
  exact ⟨called.framed, _, rfl, by rw [chosen, extend_bit], readback⟩))

end UInt256Proof.SubtractVector

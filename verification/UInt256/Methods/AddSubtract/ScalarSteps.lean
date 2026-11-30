import CIL
import UInt256.Safety.AddSubtractMethodContract
import UInt256.Safety.ScalarResultContract

/-! Scalar `Add` helpers as LeanCIL contracts: the word step, the limb store, the one-word operand path
    and the limb chain, with tactics that step each extraction; hygiene is off so they see the names a proof
    binds (`carryEntry`, `operandEntry`, `scalarEntry`, `storeBody`, `*_holds`). -/

namespace UInt256Proof.AddSubtractScalar
open CIL.Safety UInt256Model.Safety

-- Missing from LeanCIL's allocation simplifier: a null managed-reference local allocates nothing.
theorem makeLocal_reference_null (activation : Nat) (memory : Memory) :
    makeLocal activation .reference .nullRef memory = .ok (.root (some .null), [], memory) := rfl

-- Stepping does not derive the form of an output's field address, which `call AsRef` needs.
theorem limb_form {m : Memory} {this : Reference} (valid : ValidCall m [] [⟨this, 32⟩]) (k : Nat)
    (inside : k + 8 ≤ 32) : form m { this with offset := this.offset + k } = .ok { this with offset := this.offset + k } := by
  obtain ⟨_, ready⟩ := access_requirements (valid.writable ⟨this, 32⟩ (by simp))
  exact access_reference_valid _ _ _ _ _ (ready.slice valid.wellFormed k 8 (by decide) inside).access

/-- A 0/1 flag word; irreducible so stepping does not evaluate the operand values inside it. -/
@[irreducible] def flagWord (b : Bool) : BitVec 32 := if b then 1 else 0

theorem flagWord_eq (b : Bool) : flagWord b = if b then 1 else 0 := by unfold flagWord; rfl

theorem flagWord_extend (b : Bool) : CIL.NarrowKind.unsigned8.extend (flagWord b) = flagWord b := by
  unfold flagWord; split <;> rfl

/-- The carry `AddWithCarry` stores: one for each of its two word additions that wraps. -/
@[irreducible] def carryOut (x y c : BitVec 64) : BitVec 64 :=
  (if x + y < x then 1 else 0) + (if x + y + c < x + y then 1 else 0)

theorem carry_step (x y c : BitVec 64) (small : c.toNat ≤ 1) :
    (x + y + c).toNat + 2 ^ 64 * (carryOut x y c).toNat = x.toNat + y.toNat + c.toNat ∧ (carryOut x y c).toNat ≤ 1 := by
  have := x.isLt; have := y.isLt
  unfold carryOut
  split <;> split <;> simp_all [BitVec.lt_def, BitVec.toNat_add] <;> omega

/-- Four chained word additions are the 256-bit sum; the last carry reports its overflow. -/
theorem carry_chain (l0 l1 l2 l3 r0 r1 r2 r3 : BitVec 64) :
    words (l0 + r0 + 0) (l1 + r1 + carryOut l0 r0 0) (l2 + r2 + carryOut l1 r1 (carryOut l0 r0 0))
        (l3 + r3 + carryOut l2 r2 (carryOut l1 r1 (carryOut l0 r0 0))) = words l0 l1 l2 l3 + words r0 r1 r2 r3 ∧
      ((0 : BitVec 64) < carryOut l3 r3 (carryOut l2 r2 (carryOut l1 r1 (carryOut l0 r0 0))) ↔
        2 ^ 256 ≤ (words l0 l1 l2 l3).toNat + (words r0 r1 r2 r3).toNat) := by
  obtain ⟨s0, b0⟩ := carry_step l0 r0 0 (by simp)
  obtain ⟨s1, b1⟩ := carry_step l1 r1 _ b0
  obtain ⟨s2, b2⟩ := carry_step l2 r2 _ b1
  obtain ⟨s3, b3⟩ := carry_step l3 r3 _ b2
  have := l0.isLt; have := l1.isLt; have := l2.isLt; have := l3.isLt
  have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt
  have z : (0 : BitVec 64).toNat = 0 := rfl
  refine ⟨BitVec.eq_of_toNat_eq ?_, ?_⟩
  · rw [BitVec.toNat_add, words_toNat, words_toNat, words_toNat]; omega
  · rw [BitVec.lt_def, words_toNat, words_toNat]; omega

/-- Zero high words leave the low word's value. -/
theorem words_narrow (w0 w1 w2 w3 : BitVec 64) (h : w1 ||| w2 ||| w3 = 0) : words w0 w1 w2 w3 = w0.setWidth 256 := by
  have z : w1 = 0 ∧ w2 = 0 ∧ w3 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> ext i hi <;> have := congrArg (·.getLsbD i) h <;> simp_all
  obtain ⟨rfl, rfl, rfl⟩ := z
  apply BitVec.eq_of_toNat_eq
  rw [words_toNat, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := w0.isLt; omega)]
  rfl

set_option hygiene false in
/-- The increment or decrement ripple of a one-word add or subtract, closed by limb arithmetic. -/
macro "ripple_omega" : tactic => `(tactic| (
  have := l0.isLt; have := l1.isLt; have := l2.isLt; have := l3.isLt; have := b.isLt
  have z : (0 : BitVec 64).toNat = 0 := rfl
  have m : (-1 : BitVec 64).toNat = 2 ^ 64 - 1 := rfl
  simp only [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_eq, BitVec.toNat_ofNat] at *
  refine ⟨?_, ?_⟩ <;>
    simp only [BitVec.toNat_add, BitVec.toNat_sub, words_toNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat, z, m,
      Nat.mod_eq_of_lt (show b.toNat < 2 ^ 256 by omega)] <;> omega))

theorem ripple_n0 (l0 l1 l2 l3 b : BitVec 64) (h0 : ¬l0 + b < l0) :
    words (l0 + b) l1 l2 l3 = words l0 l1 l2 l3 + b.setWidth 256 ∧
      ¬2 ^ 256 ≤ (words l0 l1 l2 l3).toNat + (b.setWidth 256).toNat := by ripple_omega
theorem ripple_n1 (l0 l1 l2 l3 b : BitVec 64) (h0 : l0 + b < l0) (h1 : ¬l1 + 1#64 = 0#64) :
    words (l0 + b) (l1 + 1#64) l2 l3 = words l0 l1 l2 l3 + b.setWidth 256 ∧
      ¬2 ^ 256 ≤ (words l0 l1 l2 l3).toNat + (b.setWidth 256).toNat := by ripple_omega
theorem ripple_n2 (l0 l1 l2 l3 b : BitVec 64) (h0 : l0 + b < l0) (h1 : l1 + 1#64 = 0#64) (h2 : ¬l2 + 1#64 = 0#64) :
    words (l0 + b) 0 (l2 + 1#64) l3 = words l0 l1 l2 l3 + b.setWidth 256 ∧
      ¬2 ^ 256 ≤ (words l0 l1 l2 l3).toNat + (b.setWidth 256).toNat := by ripple_omega
theorem ripple_n3 (l0 l1 l2 l3 b : BitVec 64) (h0 : l0 + b < l0) (h1 : l1 + 1#64 = 0#64) (h2 : l2 + 1#64 = 0#64)
    (h3 : ¬l3 + 1#64 = 0#64) :
    words (l0 + b) 0 0 (l3 + 1#64) = words l0 l1 l2 l3 + b.setWidth 256 ∧
      ¬2 ^ 256 ≤ (words l0 l1 l2 l3).toNat + (b.setWidth 256).toNat := by ripple_omega
theorem ripple_c3 (l0 l1 l2 l3 b : BitVec 64) (h0 : l0 + b < l0) (h1 : l1 + 1#64 = 0#64) (h2 : l2 + 1#64 = 0#64)
    (h3 : l3 + 1#64 = 0#64) :
    words (l0 + b) 0 0 0 = words l0 l1 l2 l3 + b.setWidth 256 ∧
      2 ^ 256 ≤ (words l0 l1 l2 l3).toNat + (b.setWidth 256).toNat := by ripple_omega

theorem ripple_down_n0 (l0 l1 l2 l3 b : BitVec 64) (h0 : ¬l0 < b) :
    words (l0 - b) l1 l2 l3 = words l0 l1 l2 l3 - b.setWidth 256 ∧
      ¬(words l0 l1 l2 l3).toNat < (b.setWidth 256).toNat := by ripple_omega
theorem ripple_down_n1 (l0 l1 l2 l3 b : BitVec 64) (h0 : l0 < b) (h1 : ¬l1 = 0#64) :
    words (l0 - b) (l1 - 1#64) l2 l3 = words l0 l1 l2 l3 - b.setWidth 256 ∧
      ¬(words l0 l1 l2 l3).toNat < (b.setWidth 256).toNat := by ripple_omega
theorem ripple_down_n2 (l0 l1 l2 l3 b : BitVec 64) (h0 : l0 < b) (h1 : l1 = 0#64) (h2 : ¬l2 = 0#64) :
    words (l0 - b) (-1) (l2 - 1#64) l3 = words l0 l1 l2 l3 - b.setWidth 256 ∧
      ¬(words l0 l1 l2 l3).toNat < (b.setWidth 256).toNat := by ripple_omega
theorem ripple_down_n3 (l0 l1 l2 l3 b : BitVec 64) (h0 : l0 < b) (h1 : l1 = 0#64) (h2 : l2 = 0#64)
    (h3 : ¬l3 = 0#64) :
    words (l0 - b) (-1) (-1) (l3 - 1#64) = words l0 l1 l2 l3 - b.setWidth 256 ∧
      ¬(words l0 l1 l2 l3).toNat < (b.setWidth 256).toNat := by ripple_omega
theorem ripple_down_c3 (l0 l1 l2 l3 b : BitVec 64) (h0 : l0 < b) (h1 : l1 = 0#64) (h2 : l2 = 0#64)
    (h3 : l3 = 0#64) :
    words (l0 - b) (-1) (-1) (-1) = words l0 l1 l2 l3 - b.setWidth 256 ∧
      (words l0 l1 l2 l3).toNat < (b.setWidth 256).toNat := by ripple_omega

/-- The borrow `SubtractWithBorrow` stores: set when the word subtraction underflows. -/
@[irreducible] def borrowOut (x y b : BitVec 64) : BitVec 64 :=
  (if x < y then 1 else 0) ||| (b &&& (if x = y then 1 else 0))

theorem borrow_step (x y b : BitVec 64) (small : b.toNat ≤ 1) :
    (x - y - b).toNat + y.toNat + b.toNat = x.toNat + 2 ^ 64 * (borrowOut x y b).toNat ∧ (borrowOut x y b).toNat ≤ 1 := by
  have := x.isLt; have := y.isLt
  have hb : b = 0 ∨ b = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp small with h | h
    · exact .inl (BitVec.eq_of_toNat_eq (by simpa using h))
    · exact .inr (BitVec.eq_of_toNat_eq (by simpa using h))
  unfold borrowOut
  rcases hb with rfl | rfl <;> split <;> split <;> simp_all [BitVec.lt_def, BitVec.toNat_sub, BitVec.toNat_eq] <;> omega

/-- Four chained word subtractions are the 256-bit difference; the last borrow reports its underflow. -/
theorem borrow_chain (l0 l1 l2 l3 r0 r1 r2 r3 : BitVec 64) :
    words (l0 - r0 - 0) (l1 - r1 - borrowOut l0 r0 0) (l2 - r2 - borrowOut l1 r1 (borrowOut l0 r0 0))
        (l3 - r3 - borrowOut l2 r2 (borrowOut l1 r1 (borrowOut l0 r0 0))) = words l0 l1 l2 l3 - words r0 r1 r2 r3 ∧
      ((0 : BitVec 64) < borrowOut l3 r3 (borrowOut l2 r2 (borrowOut l1 r1 (borrowOut l0 r0 0))) ↔
        (words l0 l1 l2 l3).toNat < (words r0 r1 r2 r3).toNat) := by
  obtain ⟨s0, b0⟩ := borrow_step l0 r0 0 (by simp)
  obtain ⟨s1, b1⟩ := borrow_step l1 r1 _ b0
  obtain ⟨s2, b2⟩ := borrow_step l2 r2 _ b1
  obtain ⟨s3, b3⟩ := borrow_step l3 r3 _ b2
  have := l0.isLt; have := l1.isLt; have := l2.isLt; have := l3.isLt
  have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt
  have z : (0 : BitVec 64).toNat = 0 := rfl
  refine ⟨BitVec.eq_of_toNat_eq ?_, ?_⟩
  · rw [BitVec.toNat_sub, words_toNat, words_toNat, words_toNat]; omega
  · rw [BitVec.lt_def, words_toNat, words_toNat]; omega

/-- The overflow predicate of a 256-bit add. -/
def addFlag (l r : BitVec 256) : Bool := decide (2 ^ 256 ≤ l.toNat + r.toNat)

/-- The underflow predicate of a 256-bit subtract. -/
def subFlag (l r : BitVec 256) : Bool := decide (l.toNat < r.toNat)

/-- Arguments of a word step, with the carry the home holds on entry. -/
structure StepInput where
  x : BitVec 64
  y : BitVec 64
  carry : Reference
  sum : Reference
  incoming : BitVec 64

/-- A word step writes `value` to the sum home and `next` to the carry home. -/
def stepContract (value next : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64) : MethodContract StepInput Unit where
  args i := [.scalar (.i64 i.x), .scalar (.i64 i.y), .reference (.address i.carry), .reference (.address i.sum)]
  results _ := []
  pre i m := m.WellFormed ∧ access m i.carry 8 1 true = .ok () ∧
    read m i.carry 8 1 = .ok (numberBytes i.incoming.toNat 8) ∧ access m i.sum 8 1 true = .ok () ∧
    i.carry.allocation ≠ i.sum.allocation
  footprint i := [(i.carry, 8), (i.sum, 8)]
  post i _ after _ := read after i.sum 8 1 = .ok (numberBytes (value i.x i.y i.incoming).toNat 8) ∧
    read after i.carry 8 1 = .ok (numberBytes (next i.x i.y i.incoming).toNat 8)

/-- Whether a limb store takes its words from the top limb down. -/
def storesLastFirst (body : CIL.Method) : Bool :=
  match (body.code[5]? : Option CIL.Instruction) with
  | some (CIL.Instruction.ldarg 4) => true
  | _ => false

/-- A limb store writes its four word arguments to the output, in the order `reversed` selects. -/
def limbStore (reversed : Bool) : MethodContract WordInput Unit where
  args := wordContract.args
  results _ := []
  pre := wordContract.pre
  footprint := wordContract.footprint
  post i _ final _ := read final i.this 32 1 =
    .ok (bif reversed then limbBytes i.u3 i.u2 i.u1 i.u0 else limbBytes i.u0 i.u1 i.u2 i.u3)

/-- Reference arguments of a one-word helper. -/
structure OperandInput where
  source : Reference
  word : BitVec 64
  output : Reference

/-- A helper combining a 256-bit operand with a zero-extended word, reporting `flag`. -/
def operandContract (operation : BitVec 256 → BitVec 256 → BitVec 256) (flag : BitVec 256 → BitVec 256 → Bool) :
    MethodContract OperandInput (BitVec 32) where
  args i := [.reference (.address i.source), .scalar (.i64 i.word), .reference (.address i.output)]
  results v := [.scalar (.i32 v)]
  pre i m := ValidCall m [⟨i.source, 32⟩] [⟨i.output, 32⟩]
  footprint i := [(i.output, 32)]
  post i initial final v := v = flagWord (flag (inputValue initial i.source) (i.word.setWidth 256)) ∧
    read final i.output 32 1 = .ok (numberBytes (operation (inputValue initial i.source) (i.word.setWidth 256)).toNat 32)

/-- The limb helper behind an entry; `detect` is its trailing int argument, when it has one. -/
def binaryHelper (operation : BitVec 256 → BitVec 256 → BitVec 256) (flag : BitVec 256 → BitVec 256 → Bool)
    (detect : Option (BitVec 32)) : MethodContract BinaryInput (BitVec 32) where
  args i := match detect with
    | some d => [.reference (.address i.left), .reference (.address i.right), .reference (.address i.output), .scalar (.i32 d)]
    | none => binaryArguments i.left i.right i.output
  results v := [.scalar (.i32 v)]
  pre i m := ValidCall m [⟨i.left, 32⟩, ⟨i.right, 32⟩] [⟨i.output, 32⟩]
  footprint i := [(i.output, 32)]
  post i initial final v := v = flagWord (flag (inputValue initial i.left) (inputValue initial i.right)) ∧
    read final i.output 32 1 = .ok (numberBytes (operation (inputValue initial i.left) (inputValue initial i.right)).toNat 32)

theorem ValidCall.word_pre {m : Memory} {inputs : List ArgumentView} {o : Reference} {u0 u1 u2 u3 : BitVec 64}
    (valid : ValidCall m inputs [⟨o, 32⟩]) : wordContract.pre ⟨o, u0, u1, u2, u3⟩ m :=
  ⟨valid.wellFormed, valid.writable ⟨o, 32⟩ (by simp)⟩

/-- Caller memory kept below the frame, then a call confined to the output, then the frame retires. -/
theorem frame_finish {memory before final : Memory} {frame : Frame} {output : Reference} {bytes : List (BitVec 8)}
    (outputOld : output.allocation < memory.nextIdentity) (preserved : MemoryBelow memory.nextIdentity memory before)
    (grows : memory.nextIdentity ≤ before.nextIdentity) (framed : Confined [(output, 32)] before final)
    (owned : ∀ id ∈ frame.owned, memory.nextIdentity ≤ id) (readback : read final output 32 1 = .ok bytes) :
    Confined [(output, 32)] memory (leaveFrame frame final) ∧ read (leaveFrame frame final) output 32 1 = .ok bytes := by
  refine ⟨((Confined.ofMemoryBelow preserved (Nat.le_refl _) grows).trans framed).after_leaveFrame owned, ?_⟩
  rw [(leaveFrame_preserves_memory_below frame final _ owned).read output outputOld]
  exact readback


set_option hygiene false in
/-- `AddWithCarry` against `stepContract`; its two homes are private, so only the carry and sum homes change. -/
macro "add_carry" " [" facts:term,* "]" : tactic => `(tactic| (
  rintro ⟨x, y, carry, sum, c⟩ memory ⟨formed, carryWritable, carryRead, sumWritable, apart⟩
  have valid : ValidCall memory [⟨carry, 8⟩] [⟨carry, 8⟩, ⟨sum, 8⟩] :=
    ⟨formed, by simpa using ⟨_, carryRead⟩, by simpa using ⟨carryWritable, sumWritable⟩⟩
  have enter := carryEntry.checked memory x y carry sum formed
  repeat obtain ⟨_, enter⟩ : ∃ _, _ := enter
  have frame := enter.frame [(carry, 8), (sum, 8)]
  have homes := frame.homes
  have enteredFormed := frame.wellFormed
  have carryOld := formed.access_bound carryWritable
  have carryIn := (enter.entryMemory.kept.read carry carryOld 8 1).trans carryRead
  have validIn := valid.after_enterFrame enter.setup
  cil_contract_steps (snapshots := frame.snapshots) [enter.setup, carryIn, validIn, $facts,*]
  have grownE := enter.entryMemory.grown
  -- A call before the carry load ends the walk; resume with the carry home read through it.
  try (
    have pairKept := (call.framed.nil_memoryBelow.weaken grownE).trans localBelow
    have carryMid := (pairKept.read carry carryOld 8 1).trans carryIn
    have validMid := valid.after_memoryBelow (enter.entryMemory.kept.trans pairKept) localFormed
    cil_contract_steps (snapshots := localSnapshots) [carryMid, validMid]
    have pairPost : output = x + y := call.post
    subst pairPost)
  have sumOld := formed.access_bound sumWritable
  have owned := fun id member => ((enterFrame_fresh _ _ _ _ _ enter.setup).2 id member).1
  have kept : MemoryBelow memory.nextIdentity memory storedLocal_1 := by
    first | exact enter.entryMemory.kept.trans (localBelow.trans localBelow_1) | exact enter.entryMemory.kept.trans pairKept
  simp only [Nat.add_zero] at written written_1 readback readback_1
  have framed := ((Confined.ofMemoryBelow (footprint := [(carry, 8), (sum, 8)]) kept (Nat.le_refl _) (by omega)).trans
    (Confined.write_within written ⟨_, List.mem_cons_self .., rfl, by simp, by simp [numberBytes_length]⟩)).trans
    (Confined.write_within written_1 ⟨_, by simp, rfl, by simp, by simp [numberBytes_length]⟩)
  have keep := leaveFrame_preserves_memory_below _ stored_1 _ owned
  refine ⟨framed.after_leaveFrame owned, (), rfl, (keep.read sum sumOld 8 1).trans readback_1,
    (keep.read carry carryOld 8 1).trans ((write_preserves_disjoint_read written_1 readback (Or.inl apart)).trans ?_)⟩
  rw [carryOut]
  dsimp only
  split <;> split <;> rfl))

set_option hygiene false in
/-- `SubtractWithBorrow` against `stepContract`: it writes the difference, rereads the borrow, then writes it. -/
macro "sub_borrow" " [" facts:term,* "]" : tactic => `(tactic| (
  rintro ⟨x, y, carry, sum, c⟩ memory ⟨formed, carryWritable, carryRead, sumWritable, apart⟩
  have valid : ValidCall memory [⟨carry, 8⟩] [⟨carry, 8⟩, ⟨sum, 8⟩] :=
    ⟨formed, by simpa using ⟨_, carryRead⟩, by simpa using ⟨carryWritable, sumWritable⟩⟩
  cil_contract_steps [carryRead, valid, $facts,*]
  -- A pure call computing the difference ends the walk; its contract keeps memory, so resume.
  try (obtain ⟨pairValue, pairSame⟩ := call.post; subst pairSame pairValue; cil_contract_steps [carryRead, valid])
  have carryMid : read stored carry 8 1 = .ok (numberBytes c.toNat 8) :=
    write_preserves_disjoint_read written carryRead (Or.inl apart)
  cil_contract_steps [carryMid]
  simp only [Nat.add_zero] at written written_1 readback readback_1
  have framed := (Confined.write_within (footprint := [(carry, 8), (sum, 8)]) written
    ⟨(sum, 8), by simp, rfl, Nat.le_refl _, by simp [numberBytes_length]⟩).trans
    (Confined.write_within (footprint := [(carry, 8), (sum, 8)]) written_1
      ⟨(carry, 8), by simp, rfl, Nat.le_refl _, by simp [numberBytes_length]⟩)
  refine ⟨framed, (), rfl, write_preserves_disjoint_read written_1 readback (Or.inl (Ne.symm apart)), readback_1.trans ?_⟩
  rw [borrowOut]
  dsimp only
  split <;> split <;> rfl))

set_option hygiene false in
/-- `StoreLimbs` writes each limb through `AsRef` of its field address. -/
macro "limb_store" : tactic => `(tactic| (
  rintro ⟨this, u0, u1, u2, u3⟩ m ⟨formed, writable⟩
  have valid : ValidCall m [] [⟨this, 32⟩] := ⟨formed, by simp, by simpa using writable⟩
  cil_contract_steps [limb_form valid 0 (by decide)]
  cil_contract_steps [limb_form storedCall 8 (by decide)]
  cil_contract_steps [limb_form storedCall_1 16 (by decide)]
  cil_contract_steps [limb_form storedCall_2 24 (by decide)]
  obtain ⟨framed, readback⟩ := four_limb_writes written written_1 written_2 written_3 storedCall_3.wellFormed
    (storedCall_3.writable _ (by simp))
  exact ⟨framed, (), rfl, readback⟩))

set_option hygiene false in
/-- Fixes the `StoreLimbs` argument order to a literal so walks never reduce `storesLastFirst`. -/
macro "store_order" : tactic => `(tactic| (
  have stored := store_holds
  cases order : storesLastFirst storeBody <;> rw [order] at stored <;>
    first | exact absurd order (by decide) | skip))

set_option hygiene false in
/-- One leaf of the one-word ripple: `StoreLimbs` and the 0/1 return. -/
macro "operand_leaf " ripple:term : tactic => `(tactic| (
  case precondition => simp only [limbStore]; exact ValidCall.word_pre validIn
  case postcondition =>
    have r := $ripple
    have owned := fun id member => ((enterFrame_fresh _ _ _ _ _ enter.setup).2 id member).1
    obtain ⟨framed, readback⟩ := frame_finish outputOld preserved (by omega) call_1.framed owned call_1.post
    refine ⟨framed, _, rfl, ?_, readback.trans ?_⟩
    · rw [flagWord_eq]
      first | rw [addFlag] | rw [subFlag]
      rw [inputValue_words]
      first | rw [decide_eq_false r.2]; rfl | rw [decide_eq_true r.2]; rfl
    · rw [inputValue_words]; exact congrArg (fun v : BitVec 256 => Except.ok (numberBytes v.toNat 32)) r.1))

set_option hygiene false in
/-- A one-word helper: the word step and the ripple, one `StoreLimbs` per exit; `s0`..`s3` name the snapshots
    each ripple level resumes from and `n0`..`c3` the ripple lemmas. -/
macro "scalar_operand " n0:ident n1:ident n2:ident n3:ident c3:ident s0:ident s1:ident s2:ident s3:ident : tactic =>
    `(tactic| (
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
  next c0 =>
    cil_contract_steps (snapshots := $s0) [stored]
    split
    next n1 =>
      cil_contract_steps (snapshots := $s1) [stored]
      operand_leaf $n1 _ (W 8) (W 16) (W 24) _ c0 n1
    next c1 =>
      cil_contract_steps (snapshots := $s1) [stored]
      split
      next n2 =>
        cil_contract_steps (snapshots := $s2) [stored]
        operand_leaf $n2 _ (W 8) (W 16) (W 24) _ c0 (Decidable.of_not_not c1) n2
      next c2 =>
        cil_contract_steps (snapshots := $s2) [stored]
        split
        next n3 =>
          cil_contract_steps (snapshots := $s3) [stored]
          operand_leaf $n3 _ (W 8) (W 16) (W 24) _ c0 (Decidable.of_not_not c1) (Decidable.of_not_not c2) n3
        next c3 =>
          cil_contract_steps (snapshots := $s3) [stored]
          operand_leaf $c3 _ (W 8) (W 16) (W 24) _ c0 (Decidable.of_not_not c1) (Decidable.of_not_not c2)
            (Decidable.of_not_not c3)
  next n0 =>
    cil_contract_steps (snapshots := $s0) [stored]
    operand_leaf $n0 _ (W 8) (W 16) (W 24) _ n0))

set_option hygiene false in
/-- `AddScalarUInt64`: five locals stored before the carry test, one more per increment. -/
macro "add_operand" : tactic => `(tactic| scalar_operand ripple_n0 ripple_n1 ripple_n2 ripple_n3 ripple_c3
  localSnapshots_4 localSnapshots_5 localSnapshots_6 localSnapshots_7)

set_option hygiene false in
/-- `SubtractScalarUInt64`: four locals stored before the borrow test, none in the decrement ripple. -/
macro "sub_operand" : tactic => `(tactic| scalar_operand ripple_down_n0 ripple_down_n1 ripple_down_n2 ripple_down_n3
  ripple_down_c3 localSnapshots_3 localSnapshots_3 localSnapshots_3 localSnapshots_3)

set_option hygiene false in
/-- A narrow operand delegates to `AddScalarUInt64` with its low word; `swap` commutes when it is the left one. -/
macro "narrow_leaf " stored:ident narrow:ident wide:ident swap:tactic : tactic => `(tactic| (
  case precondition => exact ValidCall.mono ‹_› (by simp) (by simp)
  case postcondition =>
    obtain ⟨reported, readback⟩ := call_1.post
    have owned := fun id member => ((enterFrame_fresh _ _ _ _ _ enter.setup).2 id member).1
    obtain ⟨framed, readback⟩ := frame_finish outputOld preserved (show memory.nextIdentity ≤ ($stored).nextIdentity by omega)
      call_1.framed owned readback
    refine ⟨framed, _, rfl, ?_, readback.trans ?_⟩ <;>
      simp only [reported, flagWord_extend, inputValue_below preserved leftOld, inputValue_below preserved rightOld,
        inputValue_words memory $narrow, words_narrow _ _ _ _ (Decidable.of_not_not $wide)] <;>
      $swap))

set_option hygiene false in
/-- Enters a limb helper's frame and names what its walks and leaves use. -/
macro "scalar_frame " checked:term : tactic => `(tactic| (
  rintro ⟨left, right, output⟩ memory (valid : ValidCall memory [⟨left, 32⟩, ⟨right, 32⟩] [⟨output, 32⟩])
  store_order
  have enter := $checked valid.wellFormed
  repeat obtain ⟨_, enter⟩ : ∃ _, _ := enter
  have frame := enter.frame [(output, 32)]
  have homes := frame.homes
  have formed := frame.wellFormed
  have leftOld : left.allocation < memory.nextIdentity := valid.input_bound (input := ⟨left, 32⟩) (by simp)
  have rightOld : right.allocation < memory.nextIdentity := valid.input_bound (input := ⟨right, 32⟩) (by simp)
  have outputOld : output.allocation < memory.nextIdentity := valid.output_bound (output := ⟨output, 32⟩) (by simp)
  have validIn := valid.after_enterFrame enter.setup
  have preserved := enter.entryMemory.kept
  have grown := enter.entryMemory.grown))

set_option hygiene false in
/-- The four-step limb chain and `StoreLimbs`, closed by `chain` on the words each step read. -/
macro "chain_finish " chain:ident : tactic => `(tactic| (
  case precondition => simp only [limbStore]; exact ValidCall.word_pre ‹ValidCall called_4 _ _›
  case postcondition =>
    have grows : memory.nextIdentity ≤ called_4.nextIdentity := by
      have := call_1.framed.1; have := call_2.framed.1; have := call_3.framed.1; have := call_4.framed.1
      omega
    have owned := fun id member => ((enterFrame_fresh _ _ _ _ _ enter.setup).2 id member).1
    obtain ⟨framed, readback⟩ := frame_finish outputOld preserved grows call_5.framed owned call_5.post
    have chain := $chain ((⟨left, 32⟩ : ArgumentView).word memory 0) ((⟨left, 32⟩ : ArgumentView).word memory 8)
      ((⟨left, 32⟩ : ArgumentView).word memory 16) ((⟨left, 32⟩ : ArgumentView).word memory 24)
      ((⟨right, 32⟩ : ArgumentView).word memory 0) ((⟨right, 32⟩ : ArgumentView).word memory 8)
      ((⟨right, 32⟩ : ArgumentView).word memory 16) ((⟨right, 32⟩ : ArgumentView).word memory 24)
    have kept1 := ‹MemoryBelow memory.nextIdentity memory called_1›
    have kept2 := ‹MemoryBelow memory.nextIdentity memory called_2›
    have kept3 := ‹MemoryBelow memory.nextIdentity memory called_3›
    refine ⟨framed, _, rfl, ?_, readback.trans ?_⟩ <;>
      simp only [ArgumentView.word_below kept1 ⟨left, 32⟩ leftOld, ArgumentView.word_below kept1 ⟨right, 32⟩ rightOld,
        ArgumentView.word_below kept2 ⟨left, 32⟩ leftOld, ArgumentView.word_below kept2 ⟨right, 32⟩ rightOld,
        ArgumentView.word_below kept3 ⟨left, 32⟩ leftOld, ArgumentView.word_below kept3 ⟨right, 32⟩ rightOld,
        inputValue_words, flagWord_eq, addFlag, subFlag]
    · exact ite_congr (propext (chain.2.trans decide_eq_true_iff.symm)) (fun _ => rfl) (fun _ => rfl)
    · exact congrArg (fun v : BitVec 256 => Except.ok (numberBytes v.toNat 32)) chain.1))

set_option hygiene false in
/-- `AddScalar`: the two narrow delegations, then four `AddWithCarry` steps and `StoreLimbs`. -/
macro "add_scalar" : tactic => `(tactic| (
  scalar_frame (scalarEntry.checked memory left right output detect)
  have d3 := homes.distinct 2 3 _ _ _ _ (by decide) rfl rfl
  have d4 := homes.distinct 2 4 _ _ _ _ (by decide) rfl rfl
  have d5 := homes.distinct 2 5 _ _ _ _ (by decide) rfl rfl
  have d6 := homes.distinct 2 6 _ _ _ _ (by decide) rfl rfl
  cil_contract_steps (snapshots := frame.snapshots) [enter.setup, validIn, operand_holds, carry_holds, stored]
  split
  next rightWide =>
    cil_contract_steps (snapshots := localSnapshots) [operand_holds, carry_holds, stored]
    split
    next leftWide =>
      cil_contract_steps (snapshots := localSnapshots_1) [operand_holds, carry_holds, stored, d3, d4, d5, d6]
      chain_finish carry_chain
    next leftNarrow =>
      cil_contract_steps (snapshots := localSnapshots_1) [operand_holds, carry_holds, stored]
      narrow_leaf storedLocal_1 left leftNarrow (first | rw [addFlag, addFlag, Nat.add_comm] | rw [BitVec.add_comm])
  next rightNarrow =>
    cil_contract_steps (snapshots := localSnapshots) [operand_holds, carry_holds, stored]
    narrow_leaf storedLocal right rightNarrow skip))

set_option hygiene false in
/-- `SubtractScalar`: the narrow right delegation, then four `SubtractWithBorrow` steps and `StoreLimbs`. -/
macro "sub_scalar" : tactic => `(tactic| (
  scalar_frame (scalarEntry.checked memory left right output)
  have d2 := homes.distinct 1 2 _ _ _ _ (by decide) rfl rfl
  have d3 := homes.distinct 1 3 _ _ _ _ (by decide) rfl rfl
  have d4 := homes.distinct 1 4 _ _ _ _ (by decide) rfl rfl
  have d5 := homes.distinct 1 5 _ _ _ _ (by decide) rfl rfl
  cil_contract_steps (snapshots := frame.snapshots) [enter.setup, validIn, operand_holds, borrow_holds, stored]
  split
  next rightWide =>
    cil_contract_steps (snapshots := localSnapshots) [operand_holds, borrow_holds, stored, d2, d3, d4, d5]
    chain_finish borrow_chain
  next rightNarrow =>
    cil_contract_steps (snapshots := localSnapshots) [operand_holds, borrow_holds, stored]
    narrow_leaf storedLocal right rightNarrow skip))

set_option hygiene false in
/-- A dispatcher that enters its frame and returns its limb helper's flag. -/
macro "scalar_impl" : tactic => `(tactic| (
  scalar_frame (implEntry.checked memory left right output)
  cil_contract_steps (snapshots := frame.snapshots) [enter.setup, validIn, scalar_holds]
  have owned := fun id member => ((enterFrame_fresh _ _ _ _ _ enter.setup).2 id member).1
  obtain ⟨reported, readback⟩ := call_1.post
  first
    | exact ⟨call_1.framed, _, rfl, by simp only [reported, flagWord_extend], readback⟩
    | obtain ⟨framed, readback⟩ := frame_finish outputOld preserved grown call_1.framed owned readback
      refine ⟨framed, _, rfl, ?_, readback.trans ?_⟩ <;>
        simp only [reported, flagWord_extend, inputValue_below preserved leftOld, inputValue_below preserved rightOld]))

set_option hygiene false in
/-- An entry that enters its frame, calls the limb helper and returns its flag (`report`) or nothing. -/
macro "scalar_entry " helper:term : tactic => `(tactic| (
  rintro ⟨left, right, output⟩ memory ⟨valid, world⟩
  simp only [List.map, wordView] at valid
  have checked := entry.checked memory left right output valid.wellFormed
  repeat obtain ⟨_, checked⟩ : ∃ _, _ := checked
  have frame := checked.frame [(output, 32)]
  have homes := frame.homes
  have formed := frame.wellFormed
  have leftOld : left.allocation < memory.nextIdentity := valid.input_bound (input := ⟨left, 32⟩) (by simp)
  have rightOld : right.allocation < memory.nextIdentity := valid.input_bound (input := ⟨right, 32⟩) (by simp)
  have outputOld : output.allocation < memory.nextIdentity := valid.output_bound (output := ⟨output, 32⟩) (by simp)
  have validIn := valid.after_enterFrame checked.setup
  have preserved := checked.entryMemory.kept
  have grown := checked.entryMemory.grown
  cil_contract_steps (snapshots := frame.snapshots) [checked.setup, validIn, $helper]
  have owned := fun id member => ((enterFrame_fresh _ _ _ _ _ checked.setup).2 id member).1
  obtain ⟨reported, readback⟩ := call_1.post
  first
    | exact ⟨call_1.framed, (), rfl, readback⟩
    | exact ⟨call_1.framed, _, rfl, by rw [reported, flagWord_extend, flagWord_eq]; first | rw [addFlag] | rw [subFlag], readback⟩
    | obtain ⟨framed, readback⟩ := frame_finish outputOld preserved grown call_1.framed owned readback
      first
        | exact ⟨framed, (), rfl, readback.trans (by rw [inputValue_below preserved leftOld, inputValue_below preserved rightOld])⟩
        | exact ⟨framed, _, rfl, by
              rw [reported, flagWord_extend, flagWord_eq, inputValue_below preserved leftOld, inputValue_below preserved rightOld]
              first | rw [addFlag] | rw [subFlag],
            readback.trans (by rw [inputValue_below preserved leftOld, inputValue_below preserved rightOld])⟩))

end UInt256Proof.AddSubtractScalar

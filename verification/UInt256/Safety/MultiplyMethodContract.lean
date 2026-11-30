import CIL
import UInt256.Safety.BinaryMethodContract

/-! Extraction-independent multiply contracts, arithmetic and walk helpers, and the byte refutation
    of `wrappingBinary` that the multiply rejected fixtures state. -/

namespace UInt256Model.Safety
open CIL.Safety
/-- A run whose output byte `byteIndex` differs from the product's refutes the contract. -/
theorem wrappingBinary_byte_refuted {operation : BitVec 256 → BitVec 256 → BitVec 256} {program : CIL.Program}
    {method : Nat} (fuel : Nat) (memory : Memory) (left right output : Reference) (byteIndex : Nat) (actual : BitVec 8)
    (call : CallingConditions program memory [left, right] [output])
    (observed : (invoke program fuel method (binaryArguments left right output) memory).map
      (fun outcome => (inputValue outcome.1 output).extractLsb' (8 * byteIndex) 8) = .ok actual)
    (different : actual ≠ (operation (inputValue memory left) (inputValue memory right)).extractLsb' (8 * byteIndex) 8) :
    (wrappingBinary operation program).Refuted program method := by
  cases ran : invoke program fuel method (binaryArguments left right output) memory with
  | error _ => simp [ran, Except.map] at observed
  | ok outcome =>
    simp only [ran, Except.map, Except.ok.injEq] at observed
    exact .of_return (input := ⟨left, right, output⟩) call ran fun ⟨_, _, _, post⟩ =>
      different (observed.symm.trans (congrArg (BitVec.extractLsb' (8 * byteIndex) 8) (inputValue_of_encoded_read post)))

end UInt256Model.Safety

namespace UInt256Proof.Multiply
open CIL.Safety UInt256Model.Safety

theorem words_value (w0 w1 w2 w3 : BitVec 64) :
    (words w0 w1 w2 w3).toNat = w0.toNat + 2 ^ 64 * (w1.toNat + 2 ^ 64 * (w2.toNat + 2 ^ 64 * w3.toNat)) := by
  simp only [words, append_toNat]; omega

theorem pack256_eq_words (u0 u1 u2 u3 : BitVec 64) : CIL.Vector.pack256 u0 u1 u2 u3 = words u0 u1 u2 u3 := by
  apply BitVec.eq_of_toNat_eq
  simp only [CIL.Vector.pack256, words, append_toNat]
  omega



def carryOf (x y : BitVec 64) : BitVec 64 := if x + y < x then 1 else 0

theorem carry_nat (x y : BitVec 64) : (x + y).toNat + 2 ^ 64 * (carryOf x y).toNat = x.toNat + y.toNat := by
  have := x.isLt; have := y.isLt
  unfold carryOf; split <;> rename_i h <;> simp only [BitVec.lt_def, BitVec.toNat_add] at h <;> simp <;> omega

theorem carry_le (x y : BitVec 64) : (carryOf x y).toNat ≤ 1 := by unfold carryOf; split <;> simp

theorem mul_nat (a b : BitVec 64) :
    (a * b).toNat + 2 ^ 64 * (CIL.WideMultiply.high64 a b).toNat = a.toNat * b.toNat := by
  have bound := Nat.mul_lt_mul'' a.isLt b.isLt
  simp only [CIL.WideMultiply.high64, BitVec.toNat_ofNat, BitVec.toNat_mul]; omega

theorem polynomial_split (a0 a1 a2 a3 b0 b1 b2 b3 r : Nat) :
    (a0 + r * (a1 + r * (a2 + r * a3))) * (b0 + r * (b1 + r * (b2 + r * b3))) =
      a0 * b0 + r * (a0 * b1 + a1 * b0) + r ^ 2 * (a0 * b2 + a1 * b1 + a2 * b0) +
        r ^ 3 * (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) +
        r ^ 4 * (a1 * b3 + a2 * b2 + a3 * b1 + r * (a2 * b3 + a3 * b2) + r ^ 2 * (a3 * b3)) := by
  grind

/-- The schoolbook columns of a 256-bit product; partial products above bit 256 drop out. -/
theorem words_mul_toNat (x0 x1 x2 x3 y0 y1 y2 y3 : BitVec 64) :
    (words x0 x1 x2 x3 * words y0 y1 y2 y3).toNat =
      (x0.toNat * y0.toNat + 2 ^ 64 * (x0.toNat * y1.toNat + x1.toNat * y0.toNat) +
        2 ^ 128 * (x0.toNat * y2.toNat + x1.toNat * y1.toNat + x2.toNat * y0.toNat) +
        2 ^ 192 * (x0.toNat * y3.toNat + x1.toNat * y2.toNat + x2.toNat * y1.toNat + x3.toNat * y0.toNat)) % 2 ^ 256 := by
  rw [BitVec.toNat_mul, words_value, words_value, polynomial_split]
  simp only [show ((2 : Nat) ^ 64) ^ 2 = 2 ^ 128 by decide, show ((2 : Nat) ^ 64) ^ 3 = 2 ^ 192 by decide,
    show ((2 : Nat) ^ 64) ^ 4 = 2 ^ 256 by decide]
  omega

/-- A left-nested sum of three words with its counted carries as the high word. -/
theorem add3 (a b c : BitVec 64) :
    (a + b + c).toNat + 2 ^ 64 * (0#64 + carryOf a b + carryOf (a + b) c).toNat = a.toNat + b.toNat + c.toNat ∧
      (0#64 + carryOf a b + carryOf (a + b) c).toNat ≤ 2 := by
  have := carry_nat a b; have := carry_nat (a + b) c; have := carry_le a b; have := carry_le (a + b) c
  simp only [BitVec.toNat_add, show (0#64 : BitVec 64).toNat = 0 from rfl] at *
  omega

/-- One more word on a counted sum adds its carry to the count. -/
theorem add_next {s c : BitVec 64} {k n : Nat} (d : BitVec 64)
    (sum : s.toNat + 2 ^ 64 * c.toNat = k ∧ c.toNat ≤ n) (small : n < 8) :
    (s + d).toNat + 2 ^ 64 * (c + carryOf s d).toNat = k + d.toNat ∧ (c + carryOf s d).toNat ≤ n + 1 := by
  have := carry_nat s d; have := carry_le s d
  simp only [BitVec.toNat_add] at *
  omega

theorem close4x4 {p00 p01 p10 p02 p11 p20 p03 p12 p21 p30 L00 L01 L10 L02 L11 L20 H00 H01 H10 H02 H11 H20
    r1 c1 r2 c2 r3 : Nat}
    (m00 : L00 + 2 ^ 64 * H00 = p00) (m01 : L01 + 2 ^ 64 * H01 = p01) (m10 : L10 + 2 ^ 64 * H10 = p10)
    (m02 : L02 + 2 ^ 64 * H02 = p02) (m11 : L11 + 2 ^ 64 * H11 = p11) (m20 : L20 + 2 ^ 64 * H20 = p20)
    (s1 : r1 + 2 ^ 64 * c1 = H00 + L01 + L10) (s2 : r2 + 2 ^ 64 * c2 = c1 + H01 + H10 + L02 + L11 + L20)
    (s3 : r3 = (p03 + p12 + p21 + p30 + H02 + H11 + H20 + c2) % 2 ^ 64)
    (b0 : L00 < 2 ^ 64) (b1 : r1 < 2 ^ 64) (b2 : r2 < 2 ^ 64) :
    L00 + 2 ^ 64 * (r1 + 2 ^ 64 * (r2 + 2 ^ 64 * r3)) =
      (p00 + 2 ^ 64 * (p01 + p10) + 2 ^ 128 * (p02 + p11 + p20) + 2 ^ 192 * (p03 + p12 + p21 + p30)) % 2 ^ 256 := by
  omega

/-- The schoolbook 4x4 product, with the first column's two low words added in either order. -/
theorem product4x4_with (x0 x1 x2 x3 y0 y1 y2 y3 a b : BitVec 64)
    (first : a.toNat + b.toNat = (x0 * y1).toNat + (x1 * y0).toNat) :
    let h00 := CIL.WideMultiply.high64 x0 y0
    let h01 := CIL.WideMultiply.high64 x0 y1
    let h10 := CIL.WideMultiply.high64 x1 y0
    let h02 := CIL.WideMultiply.high64 x0 y2
    let h11 := CIL.WideMultiply.high64 x1 y1
    let h20 := CIL.WideMultiply.high64 x2 y0
    let c1 := 0#64 + carryOf h00 a + carryOf (h00 + a) b
    let c2 := 0#64 + carryOf c1 h01 + carryOf (c1 + h01) h10 + carryOf (c1 + h01 + h10) (x0 * y2) +
      carryOf (c1 + h01 + h10 + x0 * y2) (x1 * y1) + carryOf (c1 + h01 + h10 + x0 * y2 + x1 * y1) (x2 * y0)
    words (x0 * y0) (h00 + a + b) (c1 + h01 + h10 + x0 * y2 + x1 * y1 + x2 * y0)
        (x0 * y3 + x1 * y2 + x2 * y1 + x3 * y0 + h02 + h11 + (h20 + c2)) =
      words x0 x1 x2 x3 * words y0 y1 y2 y3 := by
  intro h00 h01 h10 h02 h11 h20 c1 c2
  apply BitVec.eq_of_toNat_eq
  rw [words_mul_toNat, words_value]
  have s1 : _ + 2 ^ 64 * c1.toNat = _ := (add3 h00 a b).1
  rw [Nat.add_assoc, first, ← Nat.add_assoc] at s1
  have s2 : _ + 2 ^ 64 * c2.toNat = _ :=
    (add_next (x2 * y0) (add_next (x1 * y1) (add_next (x0 * y2) (add3 c1 h01 h10) (by decide)) (by decide)) (by decide)).1
  clear_value c1 c2
  refine close4x4 (mul_nat x0 y0) (mul_nat x0 y1) (mul_nat x1 y0) (mul_nat x0 y2) (mul_nat x1 y1) (mul_nat x2 y0)
    s1 s2 ?_ (x0 * y0).isLt (BitVec.isLt _) (BitVec.isLt _)
  simp only [h02, h11, h20, BitVec.toNat_add, BitVec.toNat_mul, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

/-- `MultiplyLimbs4x4` adds `x0 * y1` before `x1 * y0` in the first column. -/
theorem product4x4 (x0 x1 x2 x3 y0 y1 y2 y3 : BitVec 64) :
    let h00 := CIL.WideMultiply.high64 x0 y0
    let h01 := CIL.WideMultiply.high64 x0 y1
    let h10 := CIL.WideMultiply.high64 x1 y0
    let h02 := CIL.WideMultiply.high64 x0 y2
    let h11 := CIL.WideMultiply.high64 x1 y1
    let h20 := CIL.WideMultiply.high64 x2 y0
    let c1 := 0#64 + carryOf h00 (x0 * y1) + carryOf (h00 + x0 * y1) (x1 * y0)
    let c2 := 0#64 + carryOf c1 h01 + carryOf (c1 + h01) h10 + carryOf (c1 + h01 + h10) (x0 * y2) +
      carryOf (c1 + h01 + h10 + x0 * y2) (x1 * y1) + carryOf (c1 + h01 + h10 + x0 * y2 + x1 * y1) (x2 * y0)
    words (x0 * y0) (h00 + x0 * y1 + x1 * y0) (c1 + h01 + h10 + x0 * y2 + x1 * y1 + x2 * y0)
        (x0 * y3 + x1 * y2 + x2 * y1 + x3 * y0 + h02 + h11 + (h20 + c2)) =
      words x0 x1 x2 x3 * words y0 y1 y2 y3 :=
  product4x4_with x0 x1 x2 x3 y0 y1 y2 y3 (x0 * y1) (x1 * y0) rfl

/-- The fixture order: `x1 * y0` before `x0 * y1`. -/
theorem product4x4_swap (x0 x1 x2 x3 y0 y1 y2 y3 : BitVec 64) :
    let h00 := CIL.WideMultiply.high64 x0 y0
    let h01 := CIL.WideMultiply.high64 x0 y1
    let h10 := CIL.WideMultiply.high64 x1 y0
    let h02 := CIL.WideMultiply.high64 x0 y2
    let h11 := CIL.WideMultiply.high64 x1 y1
    let h20 := CIL.WideMultiply.high64 x2 y0
    let c1 := 0#64 + carryOf h00 (x1 * y0) + carryOf (h00 + x1 * y0) (x0 * y1)
    let c2 := 0#64 + carryOf c1 h01 + carryOf (c1 + h01) h10 + carryOf (c1 + h01 + h10) (x0 * y2) +
      carryOf (c1 + h01 + h10 + x0 * y2) (x1 * y1) + carryOf (c1 + h01 + h10 + x0 * y2 + x1 * y1) (x2 * y0)
    words (x0 * y0) (h00 + x1 * y0 + x0 * y1) (c1 + h01 + h10 + x0 * y2 + x1 * y1 + x2 * y0)
        (x0 * y3 + x1 * y2 + x2 * y1 + x3 * y0 + h02 + h11 + (h20 + c2)) =
      words x0 x1 x2 x3 * words y0 y1 y2 y3 :=
  product4x4_with x0 x1 x2 x3 y0 y1 y2 y3 (x1 * y0) (x0 * y1) (Nat.add_comm _ _)

theorem zero_words (x : BitVec 64) : x * 0 = 0 ∧ 0 * x = 0 ∧ x + 0 = x ∧ 0 + x = x ∧ carryOf x 0 = 0 ∧
    CIL.WideMultiply.high64 x 0 = 0 ∧ CIL.WideMultiply.high64 0 x = 0 := by
  simp [carryOf, CIL.WideMultiply.high64]

theorem product2x2 (x0 x1 y0 y1 : BitVec 64) :
    let h00 := CIL.WideMultiply.high64 x0 y0
    let h01 := CIL.WideMultiply.high64 x0 y1
    let h10 := CIL.WideMultiply.high64 x1 y0
    let h11 := CIL.WideMultiply.high64 x1 y1
    let c1 := 0#64 + carryOf h00 (x0 * y1) + carryOf (h00 + x0 * y1) (x1 * y0)
    let c2 := 0#64 + carryOf c1 h01 + carryOf (c1 + h01) h10 + carryOf (c1 + h01 + h10) (x1 * y1)
    words (x0 * y0) (h00 + x0 * y1 + x1 * y0) (c1 + h01 + h10 + x1 * y1) (h11 + c2) =
      words x0 x1 0 0 * words y0 y1 0 0 := by
  simpa only [zero_words, BitVec.zero_add, BitVec.add_assoc] using product4x4 x0 x1 0 0 y0 y1 0 0

theorem product2x4 (x0 x1 y0 y1 y2 y3 : BitVec 64) :
    let h00 := CIL.WideMultiply.high64 x0 y0
    let h01 := CIL.WideMultiply.high64 x0 y1
    let h10 := CIL.WideMultiply.high64 x1 y0
    let h02 := CIL.WideMultiply.high64 x0 y2
    let h11 := CIL.WideMultiply.high64 x1 y1
    let c1 := 0#64 + carryOf h00 (x0 * y1) + carryOf (h00 + x0 * y1) (x1 * y0)
    let c2 := 0#64 + carryOf c1 h01 + carryOf (c1 + h01) h10 + carryOf (c1 + h01 + h10) (x0 * y2) +
      carryOf (c1 + h01 + h10 + x0 * y2) (x1 * y1)
    words (x0 * y0) (h00 + x0 * y1 + x1 * y0) (c1 + h01 + h10 + x0 * y2 + x1 * y1)
        (x0 * y3 + x1 * y2 + h02 + (h11 + c2)) =
      words x0 x1 0 0 * words y0 y1 y2 y3 := by
  simpa only [zero_words, BitVec.zero_add, BitVec.add_assoc] using product4x4 x0 x1 0 0 y0 y1 y2 y3

theorem homes_grows {memory : Memory} {lower : Nat} {kinds slots} {index : Nat}
    {kind : CIL.LocalKind} {home : Reference} (homes : CompleteWritableHomes memory lower kinds slots)
    (formed : memory.WellFormed) (slot : slots[index]? = some (.bytes kind home)) :
    lower ≤ memory.nextIdentity :=
  Nat.le_of_lt (Nat.lt_of_le_of_lt (homes.writable.home_bound index kind home slot)
    (formed.access_bound (homes.writable.writable_at slot)))

set_option hygiene false in
open Lean Elab Tactic Meta in
/-- Substitutes each callee result its post fixes (`output = e` in either conjunct of an `And` post). -/
elab "subst_call_posts" : tactic => do
  let mut done : List Name := []
  for _ in [0:64] do
    let next ← withMainContext do
      (← getLCtx).findDeclM? fun decl => do
        if decl.isImplementationDetail || done.contains decl.userName then return none
        unless (← instantiateMVars decl.type).isAppOf ``CallResult do return none
        let post ← whnf (← inferType (← mkAppM ``CallResult.post #[decl.toExpr]))
        return if post.isAppOf ``And then some decl.userName else none
    let some name := next | return
    done := name :: done
    try evalTactic (← `(tactic| first | obtain ⟨-, rfl⟩ := ($(mkIdent name)).post | obtain ⟨rfl, -⟩ := ($(mkIdent name)).post))
    catch _ => pure ()

/-- A kernel that changed only its own homes before `StoreProduct` returns with only the output changed. -/
theorem kernel_finish {m current final : Memory} {frame : Frame} {program : CIL.Program} {store : Nat}
    {out : Reference} {u0 u1 u2 u3 : BitVec 64} {kinds slots} {kind : CIL.LocalKind} {home : Reference}
    (chain : MemoryBelow m.nextIdentity m current) (homes : CompleteWritableHomes current m.nextIdentity kinds slots)
    (formed : current.WellFormed) (slot : slots[0]? = some (.bytes kind home))
    (call : CallResult wordContract program store ⟨out, u0, u1, u2, u3⟩ current final ())
    (owned : ∀ id ∈ frame.owned, m.nextIdentity ≤ id) (old : out.allocation < m.nextIdentity) :
    Confined [(out, 32)] m (leaveFrame frame final) ∧
      read (leaveFrame frame final) out 32 1 = .ok (limbBytes u0 u1 u2 u3) :=
  ⟨((Confined.ofMemoryBelow chain (Nat.le_refl _) (homes_grows homes formed slot)).trans call.framed).after_leaveFrame owned,
    ((leaveFrame_preserves_memory_below frame final _ owned).read out old 32 1).trans call.post⟩

/-- A 32-byte vector load of a readable view holds its four limbs. -/
theorem loaded_words (memory : Memory) (reference : Reference) :
    BitVec.ofNat 256 (CIL.Safety.byteNumber ((⟨reference, 32⟩ : ArgumentView).bytes memory)) =
      words ((⟨reference, 32⟩ : ArgumentView).word memory 0) ((⟨reference, 32⟩ : ArgumentView).word memory 8)
        ((⟨reference, 32⟩ : ArgumentView).word memory 16) ((⟨reference, 32⟩ : ArgumentView).word memory 24) := by
  rw [← inputValue_words]
  simp only [inputValue, UInt256Model.byteValue, ArgumentView.bytes]
  rw [byteNumber_snapshot (fun offset => (memory.cells reference.allocation offset).bits) reference.offset 32]

theorem narrow_low (a b : BitVec 64) :
    (a.setWidth 32).zeroExtend 64 * (b.setWidth 32).zeroExtend 64 +
      (((a.setWidth 32).zeroExtend 64 * ((b >>> 32).setWidth 32).zeroExtend 64 +
        ((a >>> 32).setWidth 32).zeroExtend 64 * (b.setWidth 32).zeroExtend 64) <<< 32) = a * b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, CIL.Vector.toNat_even_product]
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_mul, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := a.isLt; have := b.isLt
  generalize a.toNat = x at *
  generalize b.toNat = y at *
  have hx : x = x % 2^32 + 2^32 * (x / 2^32) := by omega
  have hy : y = y % 2^32 + 2^32 * (y / 2^32) := by omega
  have h1 : x / 2^32 % 2^32 = x / 2^32 := Nat.mod_eq_of_lt (by omega)
  have h2 : y / 2^32 % 2^32 = y / 2^32 := Nat.mod_eq_of_lt (by omega)
  rw [h1, h2]
  have key : x * y = x % 2^32 * (y % 2^32) + 2^32 * (x % 2^32 * (y / 2^32) + x / 2^32 * (y % 2^32)) + 2^64 * (x / 2^32 * (y / 2^32)) := by
    conv => lhs; rw [hx, hy]
    grind
  rw [key]
  generalize x % 2^32 * (y % 2^32) = p
  generalize x % 2^32 * (y / 2^32) = q
  generalize x / 2^32 * (y % 2^32) = r
  generalize x / 2^32 * (y / 2^32) = s
  omega

theorem top_avx512 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) :
    CIL.Vector.lane64 (CIL.Vector.multiplyLow64 (words a0 a1 a2 a3) (CIL.Vector.permute4x64 (words b0 b1 b2 b3) 27#8)) 0 +
        CIL.Vector.lane64 (CIL.Vector.multiplyLow64 (words a0 a1 a2 a3) (CIL.Vector.permute4x64 (words b0 b1 b2 b3) 27#8)) 1 +
        CIL.Vector.lane64 (CIL.Vector.multiplyLow64 (words a0 a1 a2 a3) (CIL.Vector.permute4x64 (words b0 b1 b2 b3) 27#8)) 2 +
        CIL.Vector.lane64 (CIL.Vector.multiplyLow64 (words a0 a1 a2 a3) (CIL.Vector.permute4x64 (words b0 b1 b2 b3) 27#8)) 3 =
      a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 := by
  simp only [← pack256_eq_words,
    CIL.Vector.permute4x64_reverse, CIL.Vector.multiplyLow64_pack256, CIL.Vector.lane256_0, CIL.Vector.lane256_1,
    CIL.Vector.lane256_2, CIL.Vector.lane256_3]

theorem top_avx2 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) :
    CIL.Vector.lane64 (CIL.Vector.zip256 (fun x1 x2 => x1 + x2) (CIL.Vector.multiplyEven32 (words a0 a1 a2 a3) (CIL.Vector.permute4x64 (words b0 b1 b2 b3) 27#8))
        (CIL.Vector.map256 (fun x => x <<< 32) (CIL.Vector.zip256 (fun x1 x2 => x1 + x2)
          (CIL.Vector.multiplyEven32 (words a0 a1 a2 a3) (CIL.Vector.map256 (fun x => x >>> 32) (CIL.Vector.permute4x64 (words b0 b1 b2 b3) 27#8)))
          (CIL.Vector.multiplyEven32 (CIL.Vector.map256 (fun x => x >>> 32) (words a0 a1 a2 a3)) (CIL.Vector.permute4x64 (words b0 b1 b2 b3) 27#8))))) 0 +
      CIL.Vector.lane64 (CIL.Vector.zip256 (fun x1 x2 => x1 + x2) (CIL.Vector.multiplyEven32 (words a0 a1 a2 a3) (CIL.Vector.permute4x64 (words b0 b1 b2 b3) 27#8))
        (CIL.Vector.map256 (fun x => x <<< 32) (CIL.Vector.zip256 (fun x1 x2 => x1 + x2)
          (CIL.Vector.multiplyEven32 (words a0 a1 a2 a3) (CIL.Vector.map256 (fun x => x >>> 32) (CIL.Vector.permute4x64 (words b0 b1 b2 b3) 27#8)))
          (CIL.Vector.multiplyEven32 (CIL.Vector.map256 (fun x => x >>> 32) (words a0 a1 a2 a3)) (CIL.Vector.permute4x64 (words b0 b1 b2 b3) 27#8))))) 1 +
      CIL.Vector.lane64 (CIL.Vector.zip256 (fun x1 x2 => x1 + x2) (CIL.Vector.multiplyEven32 (words a0 a1 a2 a3) (CIL.Vector.permute4x64 (words b0 b1 b2 b3) 27#8))
        (CIL.Vector.map256 (fun x => x <<< 32) (CIL.Vector.zip256 (fun x1 x2 => x1 + x2)
          (CIL.Vector.multiplyEven32 (words a0 a1 a2 a3) (CIL.Vector.map256 (fun x => x >>> 32) (CIL.Vector.permute4x64 (words b0 b1 b2 b3) 27#8)))
          (CIL.Vector.multiplyEven32 (CIL.Vector.map256 (fun x => x >>> 32) (words a0 a1 a2 a3)) (CIL.Vector.permute4x64 (words b0 b1 b2 b3) 27#8))))) 2 +
      CIL.Vector.lane64 (CIL.Vector.zip256 (fun x1 x2 => x1 + x2) (CIL.Vector.multiplyEven32 (words a0 a1 a2 a3) (CIL.Vector.permute4x64 (words b0 b1 b2 b3) 27#8))
        (CIL.Vector.map256 (fun x => x <<< 32) (CIL.Vector.zip256 (fun x1 x2 => x1 + x2)
          (CIL.Vector.multiplyEven32 (words a0 a1 a2 a3) (CIL.Vector.map256 (fun x => x >>> 32) (CIL.Vector.permute4x64 (words b0 b1 b2 b3) 27#8)))
          (CIL.Vector.multiplyEven32 (CIL.Vector.map256 (fun x => x >>> 32) (words a0 a1 a2 a3)) (CIL.Vector.permute4x64 (words b0 b1 b2 b3) 27#8))))) 3 =
      a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 := by
  simp only [← pack256_eq_words, CIL.Vector.permute4x64_reverse, CIL.Vector.map256_pack256, CIL.Vector.multiplyEven32_pack256,
    CIL.Vector.zip256_pack256, CIL.Vector.lane256_0, CIL.Vector.lane256_1, CIL.Vector.lane256_2,
    CIL.Vector.lane256_3, narrow_low]


theorem high_le (a b : BitVec 64) : (CIL.WideMultiply.high64 a b).toNat ≤ 2 ^ 64 - 2 := by
  have m := mul_nat a b
  have bound : a.toNat * b.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by have := a.isLt; omega) (by have := b.isLt; omega)
  generalize a.toNat * b.toNat = p at *
  omega

theorem carry_add {h c : BitVec 64} (hb : h.toNat ≤ 2 ^ 64 - 2) (cb : c.toNat ≤ 1) : (h + c).toNat = h.toNat + c.toNat := by
  rw [BitVec.toNat_add]; omega

theorem close_by_word {P0 P1 P2 P3 L0 L1 L2 H0 H1 H2 r1 k1 c1 r2 k2 c2 r3 : Nat}
    (m0 : L0 + 2^64*H0 = P0) (m1 : L1 + 2^64*H1 = P1) (m2 : L2 + 2^64*H2 = P2)
    (s1 : r1 + 2^64*k1 = L1 + H0) (e1 : c1 = H1 + k1) (s2 : r2 + 2^64*k2 = L2 + c1) (e2 : c2 = H2 + k2)
    (s3 : r3 = (P3 + c2) % 2^64) (b0 : L0 < 2^64) (b1 : r1 < 2^64) (b2 : r2 < 2^64) :
    L0 + 2^64*(r1 + 2^64*(r2 + 2^64*r3)) = (P0 + 2^64*(0 + P1) + 2^128*(0 + 0 + P2) + 2^192*(0 + 0 + 0 + P3)) % 2^256 := by
  omega

theorem product_by_word (x0 x1 x2 x3 y : BitVec 64) :
    let h0 := CIL.WideMultiply.high64 y x0
    let c1 := CIL.WideMultiply.high64 y x1 + carryOf (y * x1) h0
    let c2 := CIL.WideMultiply.high64 y x2 + carryOf (y * x2) c1
    words (y * x0) (y * x1 + h0) (y * x2 + c1) (x3 * y + c2) = words x0 x1 x2 x3 * words y 0 0 0 := by
  intro h0 c1 c2
  apply BitVec.eq_of_toNat_eq
  rw [words_mul_toNat, words_value]
  have e1 : c1.toNat = _ := carry_add (high_le y x1) (carry_le (y * x1) h0)
  have e2 : c2.toNat = _ := carry_add (high_le y x2) (carry_le (y * x2) c1)
  clear_value c1 c2
  have m0 := mul_nat y x0; rw [Nat.mul_comm y.toNat] at m0
  have m1 := mul_nat y x1; rw [Nat.mul_comm y.toNat] at m1
  have m2 := mul_nat y x2; rw [Nat.mul_comm y.toNat] at m2
  simp only [show (0 : BitVec 64).toNat = 0 from rfl, Nat.mul_zero]
  refine close_by_word m0 m1 m2 (carry_nat (y * x1) h0) e1 (carry_nat (y * x2) c1) e2 ?_
    (BitVec.isLt _) (BitVec.isLt _) (BitVec.isLt _)
  simp only [BitVec.toNat_add, BitVec.toNat_mul, Nat.mod_add_mod]

/-- A carry flag widened from its comparison is the carry of the addition. -/
theorem signExtend_flag (x y : BitVec 64) :
    BitVec.signExtend 64 (if x + y < x then 1#32 else 0#32) = carryOf x y := by
  unfold carryOf; split <;> rfl

/-- The caller's writable output stays writable at any memory that keeps the caller's allocations. -/
theorem word_pre_of_below {m current : Memory} {out : Reference} (chain : MemoryBelow m.nextIdentity m current)
    (formed : current.WellFormed) (old : out.allocation < m.nextIdentity) (writable : access m out 32 1 true = .ok ()) :
    current.WellFormed ∧ access current out 32 1 true = .ok () :=
  ⟨formed, (chain.access out old 32 1 true).trans writable⟩

/-- A readable 32-byte view encodes back to its own bytes. -/
theorem inputValue_numberBytes (memory : Memory) (reference : Reference) :
    numberBytes (inputValue memory reference).toNat 32 = (⟨reference, 32⟩ : ArgumentView).bytes memory := by
  have bound : CIL.Safety.byteNumber ((⟨reference, 32⟩ : ArgumentView).bytes memory) < 2 ^ 256 := by
    have h : CIL.Safety.byteNumber ((⟨reference, 32⟩ : ArgumentView).bytes memory) < 256 ^ 32 := by
      simpa using byteNumber_lt ((⟨reference, 32⟩ : ArgumentView).bytes memory)
    exact lt_of_lt_of_eq h (by decide)
  have roundTrip := numberBytes_byteNumber ((⟨reference, 32⟩ : ArgumentView).bytes memory)
  rw [ArgumentView.bytes_length] at roundTrip
  rw [inputValue_words, ← loaded_words, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound, roundTrip]

/-- Leaving a frame keeps a store that touched only the caller's output and the frame's own homes. -/
theorem frame_finish {m current final : Memory} {frame : Frame} {out : Reference}
    (chain : MemoryBelow m.nextIdentity m current) (grown : m.nextIdentity ≤ current.nextIdentity)
    (framed : Confined [(out, 32)] current final) (owned : ∀ id ∈ frame.owned, m.nextIdentity ≤ id)
    (old : out.allocation < m.nextIdentity) :
    Confined [(out, 32)] m (leaveFrame frame final) ∧ read (leaveFrame frame final) out 32 1 = read final out 32 1 :=
  ⟨((Confined.ofMemoryBelow chain (Nat.le_refl _) grown).trans framed).after_leaveFrame owned,
    (leaveFrame_preserves_memory_below frame final _ owned).read out old 32 1⟩

def multiply64 : MethodContract (CIL.W64 × CIL.W64 × Reference) CIL.W64 where
  args i := [.scalar (.i64 i.1), .scalar (.i64 i.2.1), .reference (.address i.2.2)]
  results h := [.scalar (.i64 h)]
  pre i m := m.WellFormed ∧ access m i.2.2 8 1 true = .ok ()
  footprint i := [(i.2.2, 8)]
  post i _ final h := read final i.2.2 8 1 = .ok (numberBytes (i.1 * i.2.1).toNat 8) ∧
    h = CIL.WideMultiply.high64 i.1 i.2.1


def addCarry : MethodContract (CIL.W64 × CIL.W64 × Reference × CIL.W64) CIL.W64 where
  args i := [.scalar (.i64 i.1), .scalar (.i64 i.2.1), .reference (.address i.2.2.1)]
  results s := [.scalar (.i64 s)]
  pre i m := m.WellFormed ∧ access m i.2.2.1 8 1 true = .ok () ∧
    read m i.2.2.1 8 1 = .ok (numberBytes i.2.2.2.toNat 8)
  footprint i := [(i.2.2.1, 8)]
  post i _ final s := s = i.1 + i.2.1 ∧
    read final i.2.2.1 8 1 = .ok (numberBytes (i.2.2.2 + carryOf i.1 i.2.1).toNat 8)

set_option hygiene false in
/-- Steps a schoolbook kernel bound as `entry` from its entry to `StoreProduct`, leaving the stored bytes to match. -/
macro "kernel_walk" entry:ident : tactic => do
  let frame := Lean.mkIdentFrom entry (entry.getId ++ `frame)
  `(tactic| (
  have homes := enter.completeHomes
  have enteredFormed := enter.wellFormed
  have entryMemory := enter.entryMemory
  have mFormed := valid.wellFormed
  have outFormed : form m out = .ok out := valid.output_formed ⟨out, 32⟩ (by simp)
  have outOld : out.allocation < m.nextIdentity := mFormed.form_bound outFormed
  have owned := fun id member => ((enterFrame_fresh _ _ _ _ _ enter.setup).2 id member).1
  have xFormed := valid.input_formed ⟨x, 32⟩ (by simp)
  have yFormed := valid.input_formed ⟨y, 32⟩ (by simp)
  apply WP.enter (by rfl) (by cil_checked_side [xFormed, yFormed, outFormed]) enter.setup
  have xRead := (enter.entryMemory.kept.read x (mFormed.form_bound xFormed) 32 1).trans (valid.input_snapshot ⟨x, 32⟩ (by simp))
  have yRead := (enter.entryMemory.kept.read y (mFormed.form_bound yFormed) 32 1).trans (valid.input_snapshot ⟨y, 32⟩ (by simp))
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [$frame, xRead, yRead, loadValue_of_read (by decide) xRead, loadValue_of_read (by decide) yRead, mul64_holds, addc_holds, store_holds]
  all_goals try exact ⟨valid.wellFormed, valid.writable ⟨out, 32⟩ (by simp)⟩
  subst_call_posts
  obtain ⟨framed, readback⟩ := kernel_finish (by assumption) (by assumption) (by assumption) rfl (by assumption) owned outOld
  refine ⟨framed, (), rfl, readback.trans ?_⟩
  rw [inputValue_words m x, inputValue_words m y]))

def kernel2x2 : MethodContract BinaryInput Unit where
  args input := binaryArguments input.left input.right input.output
  results _ := []
  pre input m := ValidCall m [⟨input.left, 32⟩, ⟨input.right, 32⟩] [⟨input.output, 32⟩] ∧
    (⟨input.left, 32⟩ : ArgumentView).word m 16 = 0 ∧ (⟨input.left, 32⟩ : ArgumentView).word m 24 = 0 ∧
    (⟨input.right, 32⟩ : ArgumentView).word m 16 = 0 ∧ (⟨input.right, 32⟩ : ArgumentView).word m 24 = 0
  footprint input := [(input.output, 32)]
  post input initial final _ := read final input.output 32 1 =
    .ok (numberBytes (inputValue initial input.left * inputValue initial input.right).toNat 32)

def kernel2x4 : MethodContract BinaryInput Unit where
  args input := binaryArguments input.left input.right input.output
  results _ := []
  pre input m := ValidCall m [⟨input.left, 32⟩, ⟨input.right, 32⟩] [⟨input.output, 32⟩] ∧
    (⟨input.left, 32⟩ : ArgumentView).word m 16 = 0 ∧ (⟨input.left, 32⟩ : ArgumentView).word m 24 = 0
  footprint input := [(input.output, 32)]
  post input initial final _ := read final input.output 32 1 =
    .ok (numberBytes (inputValue initial input.left * inputValue initial input.right).toNat 32)

def kernel4x4 : MethodContract BinaryInput Unit where
  args input := binaryArguments input.left input.right input.output
  results _ := []
  pre input m := ValidCall m [⟨input.left, 32⟩, ⟨input.right, 32⟩] [⟨input.output, 32⟩]
  footprint input := [(input.output, 32)]
  post input initial final _ := read final input.output 32 1 =
    .ok (numberBytes (inputValue initial input.left * inputValue initial input.right).toNat 32)

def byWordContract : MethodContract (Reference × CIL.W64 × Reference) Unit where
  args input := [.reference (.address input.1), .scalar (.i64 input.2.1), .reference (.address input.2.2)]
  results _ := []
  pre input m := ValidCall m [⟨input.1, 32⟩] [⟨input.2.2, 32⟩]
  footprint input := [(input.2.2, 32)]
  post input initial final _ := read final input.2.2 32 1 =
    .ok (numberBytes (inputValue initial input.1 * words input.2.1 0 0 0).toNat 32)

/-- One limb by one limb: `Multiply64` low and high words. -/
theorem product1x1 (x0 y0 : BitVec 64) :
    words (x0 * y0) (CIL.WideMultiply.high64 x0 y0) 0#64 0#64 = words x0 0#64 0#64 0#64 * words y0 0#64 0#64 0#64 := by
  have h : words (x0 * y0) (CIL.WideMultiply.high64 x0 y0) 0 0 = words x0 0 0 0 * words y0 0 0 0 := by
    simpa only [zero_words, BitVec.zero_add, BitVec.add_zero] using product4x4 x0 0 0 0 y0 0 0 0
  exact h

/-- Writes above the watermark leave an older input value unchanged. -/
theorem inputValue_kept {before after : Memory} {watermark : Nat} (kept : MemoryBelow watermark before after)
    (reference : Reference) (old : reference.allocation < watermark) :
    inputValue after reference = inputValue before reference := by
  rw [inputValue_words, inputValue_words, ← loaded_words, ← loaded_words, ArgumentView.bytes_below kept ⟨reference, 32⟩ old]

/-- A kernel call confined to the output, then the frame exit, leaves the output as the kernel wrote it. -/
theorem call_finish {α : Type} {c : MethodContract α Unit} {program : CIL.Program} {index : Nat} {input : α}
    {m current final : Memory} {frame : Frame} {out : Reference} {kinds slots} {kind : CIL.LocalKind} {home : Reference}
    (chain : MemoryBelow m.nextIdentity m current) (homes : CompleteWritableHomes current m.nextIdentity kinds slots)
    (formed : current.WellFormed) (slot : slots[0]? = some (.bytes kind home))
    (call : CallResult c program index input current final ()) (footprint : c.footprint input = [(out, 32)])
    (owned : ∀ id ∈ frame.owned, m.nextIdentity ≤ id) (old : out.allocation < m.nextIdentity) :
    Confined [(out, 32)] m (leaveFrame frame final) ∧ read (leaveFrame frame final) out 32 1 = read final out 32 1 ∧
      c.post input current final () :=
  ⟨((Confined.ofMemoryBelow chain (Nat.le_refl _) (homes_grows homes formed slot)).trans (footprint ▸ call.framed)).after_leaveFrame owned,
    (leaveFrame_preserves_memory_below frame final _ owned).read out old 32 1, call.post⟩


set_option hygiene false in
/-- Binds `Multiply` and its helpers in `Extracted` and proves each against its contract, ending with
    `multiply_holds`; `product` closes the 4x4 kernel in its column order. -/
macro "multiply_proofs" product:ident : command => `(
  bind_method mul64 mul64Body := "System.UInt64 Nethermind.Int256.UInt256::Multiply64(System.UInt64,System.UInt64,System.UInt64&)"
  bind_method addc addcBody := "System.UInt64 Nethermind.Int256.UInt256::AddAndCountCarry(System.UInt64,System.UInt64,System.UInt64&)"
  bind_method store storeBody := "System.Void Nethermind.Int256.UInt256::StoreProduct(Nethermind.Int256.UInt256&,System.UInt64,System.UInt64,System.UInt64,System.UInt64)"

  theorem mul64_holds : multiply64.Holds Extracted.program mul64 := by
    rintro ⟨a, b, low⟩ m ⟨formed, writable⟩
    have valid : ValidCall m [] [⟨low, 8⟩] := ⟨formed, by simp, by simpa using writable⟩
    dsimp only at writable
    obtain ⟨final, written, stored, readback⟩ := store_word64 (a * b) writable
    cil_contract_steps [stored]
    exact MethodContract.Holds.returns (Confined.write written (by simp [numberBytes_length])) ⟨readback, rfl⟩

  bind_entry addcEntry (memory : Memory) (x y : CIL.W64) (carry : Reference) (formed : memory.WellFormed) := addcBody
    with [.scalar (.i64 x), .scalar (.i64 y), .reference (.address carry)] from memory allocating formed

  theorem addc_holds : addCarry.Holds Extracted.program addc := by
    rintro ⟨x, y, carry, c⟩ m ⟨formed, writable, readable⟩
    have valid : ValidCall m [⟨carry, 8⟩] [⟨carry, 8⟩] := ⟨formed, by simpa using ⟨_, readable⟩, by simpa using writable⟩
    obtain ⟨home, entered, enter⟩ := addcEntry.checked m x y carry formed
    have homes := enter.completeHomes
    have enteredFormed := enter.wellFormed
    have formC : form m carry = .ok carry := access_reference_valid _ _ _ _ _ writable
    dsimp only at writable readable
    have old : carry.allocation < m.nextIdentity := formed.form_bound formC
    have readE : read entered carry 8 1 = .ok (numberBytes c.toNat 8) :=
      (enter.entryMemory.kept.read carry old 8 1).trans readable
    have validE := valid.after_enterFrame enter.setup
    apply WP.enter (by rfl) (by cil_checked_side [formC]) enter.setup
    cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [addcEntry.frame]
    cil_contract_steps (snapshots := localSnapshots) [load_word64_of_read readE]
    have owned := fun id member => ((enterFrame_fresh _ _ _ _ _ enter.setup).2 id member).1
    simp only [Nat.add_zero] at written readback
    refine ⟨((Confined.ofMemoryBelow (enter.entryMemory.kept.trans localBelow) (Nat.le_refl _)
      (Nat.le_trans enter.entryMemory.grown localGrown)).trans (Confined.write written (by simp [numberBytes_length]))).after_leaveFrame owned,
      x + y, rfl, rfl, ?_⟩
    refine ((leaveFrame_preserves_memory_below _ stored _ owned).read carry old 8 1).trans (readback.trans ?_)
    simp only [carryOf]; split <;> rfl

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
        obtain ⟨m1, a0, w0, -, c1⟩ := valid.store_word ⟨this, 32⟩ (by simp) 0 (by simp) u0
        obtain ⟨m2, a1, w1, -, c2⟩ := c1.store_word ⟨this, 32⟩ (by simp) 8 (by simp) u1
        obtain ⟨m3, a2, w2, -, c3⟩ := c2.store_word ⟨this, 32⟩ (by simp) 16 (by simp) u2
        obtain ⟨m4, a3, w3, -, c4⟩ := c3.store_word ⟨this, 32⟩ (by simp) 24 (by simp) u3
        simp only at w0 w1 w2 w3 a0 a1 a2 a3
        cil_contract_steps [w0, w1, w2, w3, add_formed a0, add_formed a1, add_formed a2, add_formed a3]
        obtain ⟨framed, readback⟩ := four_limb_writes w0 w1 w2 w3 c4.wellFormed (by simpa using c4.writable ⟨this, 32⟩ (by simp))
        exact ⟨framed, (), rfl, readback⟩
      rintro ⟨this, u0, u1, u2, u3⟩ m ⟨formed, writable⟩
      cil_contract_steps [limbs, access_reference_valid _ _ _ _ _ writable]
      exact ⟨call.framed, (), rfl, call.post⟩


  bind_method k22 k22Body := "System.Void Nethermind.Int256.UInt256::MultiplyLimbs2x2(Nethermind.Int256.UInt256&,Nethermind.Int256.UInt256&,Nethermind.Int256.UInt256&)"
  bind_method k24 k24Body := "System.Void Nethermind.Int256.UInt256::MultiplyLimbs2x4(Nethermind.Int256.UInt256&,Nethermind.Int256.UInt256&,Nethermind.Int256.UInt256&)"
  bind_method mul mulBody := "System.Void Nethermind.Int256.UInt256::Multiply(Nethermind.Int256.UInt256&,Nethermind.Int256.UInt256&,Nethermind.Int256.UInt256&)"
  bind_callee k44 k44Body := call 3 from mulBody [6]

  bind_entry k22Entry (memory : Memory) (x y out : Reference) (formed : memory.WellFormed) := k22Body
    with [.reference (.address x), .reference (.address y), .reference (.address out)] from memory allocating formed
  bind_entry k24Entry (memory : Memory) (x y out : Reference) (formed : memory.WellFormed) := k24Body
    with [.reference (.address x), .reference (.address y), .reference (.address out)] from memory allocating formed
  bind_entry k44Entry (memory : Memory) (x y out : Reference) (formed : memory.WellFormed) := k44Body
    with [.reference (.address x), .reference (.address y), .reference (.address out)] from memory allocating formed



  theorem k22_holds : kernel2x2.Holds Extracted.program k22 := by
    rintro ⟨x, y, out⟩ m ⟨valid, x2, x3, y2, y3⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, entered, enter⟩ := k22Entry.checked m x y out valid.wellFormed
    kernel_walk k22Entry
    dsimp only at x2 x3 y2 y3
    rw [x2, x3, y2, y3, ← product2x2]
    rfl

  theorem k24_holds : kernel2x4.Holds Extracted.program k24 := by
    rintro ⟨x, y, out⟩ m ⟨valid, x2, x3⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, entered, enter⟩ := k24Entry.checked m x y out valid.wellFormed
    kernel_walk k24Entry
    dsimp only at x2 x3
    rw [x2, x3, ← product2x4]
    rfl

  theorem k44_holds : kernel4x4.Holds Extracted.program k44 := by
    rintro ⟨x, y, out⟩ m valid
    change ValidCall _ _ _ at valid
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, entered, enter⟩ :=
      k44Entry.checked m x y out valid.wellFormed
    kernel_walk k44Entry
    try rw [loaded_words m x, loaded_words m y]
    try rw [top_avx512]
    try rw [top_avx2]
    rw [← $product]
    set_option maxHeartbeats 400000 in rfl

  bind_method mbw mbwBody := "System.Void Nethermind.Int256.UInt256::MultiplyByUInt64(Nethermind.Int256.UInt256&,System.UInt64,Nethermind.Int256.UInt256&)"
  bind_entry mbwEntry (memory : Memory) (x : Reference) (y : CIL.W64) (out : Reference) (formed : memory.WellFormed) := mbwBody
    with [.reference (.address x), .scalar (.i64 y), .reference (.address out)] from memory allocating formed

  theorem mbw_holds : byWordContract.Holds Extracted.program mbw := by
    rintro ⟨x, y, out⟩ m valid
    change ValidCall m [⟨x, 32⟩] [⟨out, 32⟩] at valid
    obtain ⟨_, _, _, _, _, _, _, _, _, entered, enter⟩ := mbwEntry.checked m x y out valid.wellFormed
    have homes := enter.completeHomes
    have enteredFormed := enter.wellFormed
    have entryMemory := enter.entryMemory
    have mFormed := valid.wellFormed
    have outFormed : form m out = .ok out := valid.output_formed ⟨out, 32⟩ (by simp)
    have outOld : out.allocation < m.nextIdentity := mFormed.form_bound outFormed
    have owned := fun id member => ((enterFrame_fresh _ _ _ _ _ enter.setup).2 id member).1
    have xFormed := valid.input_formed ⟨x, 32⟩ (by simp)
    have xRead := (enter.entryMemory.kept.read x (mFormed.form_bound xFormed) 32 1).trans (valid.input_snapshot ⟨x, 32⟩ (by simp))
    apply WP.enter (by rfl) (by cil_checked_side [xFormed, outFormed]) enter.setup
    cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [mbwEntry.frame, xRead, mul64_holds, store_holds]
    by_cases big : 1#64 < y
    · simp only [big, ↓reduceIte]
      cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [mbwEntry.frame, xRead, mul64_holds, store_holds]
      all_goals try exact ⟨valid.wellFormed, valid.writable ⟨out, 32⟩ (by simp)⟩
      subst_call_posts
      obtain ⟨framed, readback⟩ := kernel_finish (by first | assumption | exact enter.entryMemory.kept) (by assumption) (by assumption) rfl (by assumption) owned outOld
      refine ⟨framed, (), rfl, readback.trans ?_⟩
      rw [inputValue_words m x]
      simp only [signExtend_flag]
      rw [← product_by_word]
      rfl
    · simp only [big, ↓reduceIte]
      cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [mbwEntry.frame, xRead, mul64_holds, store_holds]
      by_cases zero : y = 0#64
      · simp only [zero, not_true_eq_false, ↓reduceIte]
        cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [mbwEntry.frame, xRead, mul64_holds, store_holds]
        all_goals try exact word_pre_of_below enter.entryMemory.kept enteredFormed outOld (valid.writable ⟨out, 32⟩ (by simp))
        obtain ⟨framed, readback⟩ := kernel_finish enter.entryMemory.kept (by assumption) enteredFormed rfl (by assumption) owned outOld
        refine ⟨framed, (), rfl, readback.trans ?_⟩
        dsimp only
        rw [show words 0#64 0 0 0 = 0#256 from by decide, BitVec.mul_zero]
        rfl
      · simp only [zero, not_false_eq_true, ↓reduceIte]
        cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [mbwEntry.frame, xRead, mul64_holds, store_holds]
        have one : y = 1#64 := by
          apply BitVec.eq_of_toNat_eq
          have h0 : y.toNat ≠ 0 := fun h => zero (BitVec.eq_of_toNat_eq (by simpa using h))
          simp only [BitVec.lt_def, BitVec.toNat_ofNat] at big
          simp only [BitVec.toNat_ofNat]
          omega
        generalize stack : (⟨x, 32⟩ : ArgumentView).bytes m = bytes
        have length : bytes.length = 32 := by rw [← stack, ArgumentView.bytes_length]
        have writable : access entered out 32 1 true = .ok () :=
          (enter.entryMemory.kept.access out outOld 32 1 true).trans (valid.writable ⟨out, 32⟩ (by simp))
        obtain ⟨stored, written⟩ := write_succeeds (bytes := bytes) (r := out) (alignment := 1) (by rwa [length])
        cil_contract_steps [written, length]
        have readback := write_readback _ _ _ _ _ written
        rw [length] at readback
        obtain ⟨framed, kept⟩ := frame_finish enter.entryMemory.kept enter.entryMemory.grown
          (Confined.write written (by simp [length])) owned outOld
        refine ⟨framed, (), rfl, kept.trans (readback.trans ?_)⟩
        dsimp only
        rw [one, show words 1#64 0 0 0 = 1#256 from by decide, BitVec.mul_one, inputValue_numberBytes, stack]



  bind_entry mulEntry (memory : Memory) (x y out : Reference) (formed : memory.WellFormed) := mulBody
    with [.reference (.address x), .reference (.address y), .reference (.address out)] from memory allocating formed

  theorem multiply_holds : (wrappingBinary (· * ·) Extracted.program).Holds Extracted.program mul := by
    rintro ⟨x, y, out⟩ m ⟨valid, world⟩
    simp only [List.map, wordView] at valid
    obtain ⟨_, _, _, _, _, _, _, _, entered, enter⟩ := mulEntry.checked m x y out valid.wellFormed
    have homes := enter.completeHomes
    have enteredFormed := enter.wellFormed
    have entryMemory := enter.entryMemory
    have mFormed := valid.wellFormed
    have outFormed : form m out = .ok out := valid.output_formed ⟨out, 32⟩ (by simp)
    have outOld : out.allocation < m.nextIdentity := mFormed.form_bound outFormed
    have owned := fun id member => ((enterFrame_fresh _ _ _ _ _ enter.setup).2 id member).1
    have xFormed := valid.input_formed ⟨x, 32⟩ (by simp)
    have yFormed := valid.input_formed ⟨y, 32⟩ (by simp)
    apply WP.enter (by rfl) (by cil_checked_side [xFormed, yFormed, outFormed]) enter.setup
    cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [mulEntry.frame, mul64_holds, store_holds, mbw_holds, k22_holds, k24_holds, k44_holds]
    split
    next wide =>
      have xOld := mFormed.form_bound xFormed
      have yOld := mFormed.form_bound yFormed
      have now := valid.after_below entryMemory.accessBelow (Nat.le_refl _) localFormed_5
      cil_contract_steps (snapshots := localSnapshots_5) [mulEntry.frame, mbw_holds, k22_holds, k24_holds, k44_holds]
      split
      next yWide =>
        cil_contract_steps (snapshots := localSnapshots_5) [mulEntry.frame, mbw_holds, k22_holds, k24_holds, k44_holds]
        split
        next xWide =>
          cil_contract_steps (snapshots := localSnapshots_5) [mulEntry.frame, mbw_holds, k22_holds, k24_holds, k44_holds]
          split
          next high =>
            cil_contract_steps (snapshots := localSnapshots_5) [mulEntry.frame, mbw_holds, k22_holds, k24_holds, k44_holds]
            split
            next xHigh =>
              cil_contract_steps (snapshots := localSnapshots_5) [mulEntry.frame, mbw_holds, k22_holds, k24_holds, k44_holds]
              split
              next yHigh =>
                cil_contract_steps (snapshots := localSnapshots_5) [mulEntry.frame, mbw_holds, k22_holds, k24_holds, k44_holds]
                all_goals try exact now
                obtain ⟨framed, kept, post⟩ := call_finish entryMemory (by assumption) localFormed_5 rfl call rfl owned outOld
                dsimp only [kernel2x2, kernel2x4, kernel4x4, byWordContract] at post
                refine ⟨framed, (), rfl, kept.trans (post.trans ?_)⟩
                dsimp only
                rw [inputValue_kept entryMemory x xOld, inputValue_kept entryMemory y yOld]
              next yLow =>
                have yLow := Decidable.of_not_not yLow
                simp only [BitVec.or_eq_zero_iff] at yLow
                obtain ⟨y2, y3⟩ := yLow
                cil_contract_steps (snapshots := localSnapshots_5) [mulEntry.frame, mbw_holds, k22_holds, k24_holds, k44_holds]
                all_goals try exact ⟨now.mono (by simp) (by simp), (ArgumentView.word_below entryMemory ⟨y, 32⟩ yOld 16).trans y2, (ArgumentView.word_below entryMemory ⟨y, 32⟩ yOld 24).trans y3⟩
                obtain ⟨framed, kept, post⟩ := call_finish entryMemory (by assumption) localFormed_5 rfl call rfl owned outOld
                dsimp only [kernel2x2, kernel2x4, kernel4x4, byWordContract] at post
                refine ⟨framed, (), rfl, kept.trans (post.trans ?_)⟩
                dsimp only
                rw [inputValue_kept entryMemory x xOld, inputValue_kept entryMemory y yOld, BitVec.mul_comm]
            next xLow =>
              have xLow := Decidable.of_not_not xLow
              simp only [BitVec.or_eq_zero_iff] at xLow
              obtain ⟨x2, x3⟩ := xLow
              cil_contract_steps (snapshots := localSnapshots_5) [mulEntry.frame, mbw_holds, k22_holds, k24_holds, k44_holds]
              all_goals try exact ⟨now, (ArgumentView.word_below entryMemory ⟨x, 32⟩ xOld 16).trans x2, (ArgumentView.word_below entryMemory ⟨x, 32⟩ xOld 24).trans x3⟩
              obtain ⟨framed, kept, post⟩ := call_finish entryMemory (by assumption) localFormed_5 rfl call rfl owned outOld
              dsimp only [kernel2x2, kernel2x4, kernel4x4, byWordContract] at post
              refine ⟨framed, (), rfl, kept.trans (post.trans ?_)⟩
              dsimp only
              rw [inputValue_kept entryMemory x xOld, inputValue_kept entryMemory y yOld]
          next low =>
            have low := Decidable.of_not_not low
            simp only [BitVec.or_eq_zero_iff] at low
            obtain ⟨⟨x2, x3⟩, y2, y3⟩ := low
            cil_contract_steps (snapshots := localSnapshots_5) [mulEntry.frame, mbw_holds, k22_holds, k24_holds, k44_holds]
            all_goals try exact ⟨now, (ArgumentView.word_below entryMemory ⟨x, 32⟩ xOld 16).trans x2, (ArgumentView.word_below entryMemory ⟨x, 32⟩ xOld 24).trans x3, (ArgumentView.word_below entryMemory ⟨y, 32⟩ yOld 16).trans y2, (ArgumentView.word_below entryMemory ⟨y, 32⟩ yOld 24).trans y3⟩
            obtain ⟨framed, kept, post⟩ := call_finish entryMemory (by assumption) localFormed_5 rfl call rfl owned outOld
            dsimp only [kernel2x2, kernel2x4, kernel4x4, byWordContract] at post
            refine ⟨framed, (), rfl, kept.trans (post.trans ?_)⟩
            dsimp only
            rw [inputValue_kept entryMemory x xOld, inputValue_kept entryMemory y yOld]
        next xNarrow =>
          have xNarrow := Decidable.of_not_not xNarrow
          simp only [BitVec.or_eq_zero_iff] at xNarrow
          obtain ⟨x1, x2, x3⟩ := xNarrow
          cil_contract_steps (snapshots := localSnapshots_5) [mulEntry.frame, mbw_holds, k22_holds, k24_holds, k44_holds]
          all_goals try exact now.mono (by simp) (by simp)
          obtain ⟨framed, kept, post⟩ := call_finish entryMemory (by assumption) localFormed_5 rfl call rfl owned outOld
          dsimp only [kernel2x2, kernel2x4, kernel4x4, byWordContract] at post
          refine ⟨framed, (), rfl, kept.trans (post.trans ?_)⟩
          dsimp only
          rw [inputValue_kept entryMemory y yOld, inputValue_words m x, x1, x2, x3, BitVec.mul_comm]
          rfl
      next yNarrow =>
        have yNarrow := Decidable.of_not_not yNarrow
        simp only [BitVec.or_eq_zero_iff] at yNarrow
        obtain ⟨y1, y2, y3⟩ := yNarrow
        cil_contract_steps (snapshots := localSnapshots_5) [mulEntry.frame, mbw_holds, k22_holds, k24_holds, k44_holds]
        all_goals try exact now.mono (by simp) (by simp)
        obtain ⟨framed, kept, post⟩ := call_finish entryMemory (by assumption) localFormed_5 rfl call rfl owned outOld
        dsimp only [kernel2x2, kernel2x4, kernel4x4, byWordContract] at post
        refine ⟨framed, (), rfl, kept.trans (post.trans ?_)⟩
        dsimp only
        rw [inputValue_kept entryMemory x xOld, inputValue_words m y, y1, y2, y3]
        rfl
    next narrow =>
      have narrow := Decidable.of_not_not narrow
      simp only [BitVec.or_eq_zero_iff] at narrow
      obtain ⟨⟨x1, x2, x3⟩, y1, y2, y3⟩ := narrow
      cil_contract_steps (snapshots := localSnapshots_5) [mulEntry.frame, mul64_holds, store_holds]
      all_goals try exact ⟨valid.wellFormed, valid.writable ⟨out, 32⟩ (by simp)⟩
      subst_call_posts
      obtain ⟨framed, readback⟩ := kernel_finish (by assumption) (by assumption) (by assumption) rfl (by assumption) owned outOld
      refine ⟨framed, (), rfl, readback.trans ?_⟩
      dsimp only
      rw [inputValue_words m x, inputValue_words m y, x1, x2, x3, y1, y2, y3, ← product1x1]
      rfl)

end UInt256Proof.Multiply

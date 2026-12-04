import CIL
import UInt256.Safety.OutputAccess
import UInt256.Safety.Calling
import UInt256.Safety.ArgumentValues

/-! The wrapping binary contract as a LeanCIL `MethodContract`, with the four-limb constructor
    contract and the byte lemmas its compiled-method proofs use. -/

namespace UInt256Model.Safety
open CIL.Safety

theorem append_toNat {m n : Nat} (x : BitVec m) (y : BitVec n) : (x ++ y).toNat = x.toNat * 2 ^ n + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

/-- Four 64-bit words, lowest first, as one 256-bit value. -/
def words (w0 w1 w2 w3 : BitVec 64) : BitVec 256 := w3 ++ w2 ++ w1 ++ w0

/-- Encoding peels whole low chunks first. -/
theorem numberBytes_add (value low high : Nat) :
    numberBytes value (low + high) = numberBytes value low ++ numberBytes (value / 256 ^ low) high := by
  induction low generalizing value with
  | zero => simp [numberBytes]
  | succ low ih =>
    rw [Nat.add_right_comm, numberBytes_succ, ih, numberBytes_succ, Nat.div_div_eq_div_mul, Nat.pow_succ,
      Nat.mul_comm (256 ^ low)]
    rfl

theorem numberBytes_word (x : BitVec 64) (y width : Nat) :
    numberBytes (x.toNat + 2 ^ 64 * y) (8 + width) = numberBytes x.toNat 8 ++ numberBytes y width := by
  have bound := x.isLt
  rw [numberBytes_add, ← numberBytes_mod (x.toNat + 2 ^ 64 * y) 8]
  congr 2 <;> simp only [show (256 : Nat) ^ 8 = 2 ^ 64 by rfl] <;> omega

/-- The 32 little-endian bytes of four words are the words' bytes in order. -/
theorem numberBytes_words (w0 w1 w2 w3 : BitVec 64) :
    numberBytes (words w0 w1 w2 w3).toNat 32 =
      numberBytes w0.toNat 8 ++ numberBytes w1.toNat 8 ++ numberBytes w2.toNat 8 ++ numberBytes w3.toNat 8 := by
  have value : (words w0 w1 w2 w3).toNat = w0.toNat + 2 ^ 64 * (w1.toNat + 2 ^ 64 * (w2.toNat + 2 ^ 64 * w3.toNat)) := by
    simp only [words, append_toNat]; omega
  rw [value, show 32 = 8 + (8 + (8 + 8)) by rfl, numberBytes_word, numberBytes_word, numberBytes_word]
  simp [List.append_assoc, Nat.mod_eq_of_lt w3.isLt, ← numberBytes_mod w3.toNat 8]

theorem byteNumber_split (bytes : List (BitVec 8)) (width : Nat) (length : bytes.length = 8 + width) :
    CIL.Safety.byteNumber bytes = CIL.Safety.byteNumber ((bytes.drop 0).take 8) + 2 ^ 64 * CIL.Safety.byteNumber (bytes.drop 8) := by
  conv => lhs; rw [← List.take_append_drop 8 bytes]
  rw [byteNumber_append, List.length_take, length, List.drop_zero]
  simp

/-- A readable 32-byte view denotes the four words its `ldfld` loads read. -/
theorem inputValue_words (memory : Memory) (reference : Reference) :
    inputValue memory reference = words ((⟨reference, 32⟩ : ArgumentView).word memory 0)
      ((⟨reference, 32⟩ : ArgumentView).word memory 8) ((⟨reference, 32⟩ : ArgumentView).word memory 16)
      ((⟨reference, 32⟩ : ArgumentView).word memory 24) := by
  have whole : inputValue memory reference = BitVec.ofNat 256 (CIL.Safety.byteNumber ((⟨reference, 32⟩ : ArgumentView).bytes memory)) := by
    simp only [inputValue, UInt256Model.byteValue, ArgumentView.bytes]
    rw [byteNumber_snapshot (fun offset => (memory.cells reference.allocation offset).bits) reference.offset 32]
  generalize bytes : (⟨reference, 32⟩ : ArgumentView).bytes memory = B at whole
  have length : B.length = 32 := by rw [← bytes]; simp [ArgumentView.bytes]
  simp only [ArgumentView.word, bytes, whole]
  apply BitVec.eq_of_toNat_eq
  have small : ∀ k, k + 8 ≤ 32 → CIL.Safety.byteNumber ((B.drop k).take 8) < 2 ^ 64 := fun k inside => by
    have := byteNumber_lt ((B.drop k).take 8)
    simp only [List.length_take, List.length_drop, length] at this
    rwa [show min 8 (32 - k) = 8 by omega] at this
  have s0 := byteNumber_split B 24 (by omega)
  have s1 := byteNumber_split (B.drop 8) 16 (by simp [length])
  have s2 := byteNumber_split (B.drop 16) 8 (by simp [length])
  have s3 : (B.drop 24).take 8 = B.drop 24 := List.take_of_length_le (by simp [length])
  simp only [List.drop_drop, List.drop_zero] at s0 s1 s2
  have b0 := small 0 (by omega); have b1 := small 8 (by omega); have b2 := small 16 (by omega); have b3 := small 24 (by omega)
  simp only [List.drop_zero, s3] at b0 b1 b2 b3 s0 s1 s2 ⊢
  simp only [words, append_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt b0,
    Nat.mod_eq_of_lt b1, Nat.mod_eq_of_lt b2, Nat.mod_eq_of_lt b3, s0, s1, s2]
  simp only [Nat.add_zero, show (16 : Nat) + 8 = 24 from rfl]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- The operand and output references of a binary UInt256 method. -/
structure BinaryInput where
  left : Reference
  right : Reference
  output : Reference

/-- The wrapping binary contract: from `CallingConditions` (overlap allowed) the
    method returns, writes only the output, which reads back `operation` of the initial operands. -/
def wrappingBinary (operation : BitVec 256 → BitVec 256 → BitVec 256) (program : CIL.Program) :
    MethodContract BinaryInput Unit where
  args input := binaryArguments input.left input.right input.output
  results _ := []
  pre input memory := CallingConditions program memory [input.left, input.right] [input.output]
  footprint input := [(input.output, 32)]
  post input initial final _ := read final input.output 32 1 =
    .ok (numberBytes (operation (inputValue initial input.left) (inputValue initial input.right)).toNat 32)

/-- A run whose output denotes another value refutes the contract. -/
theorem wrappingBinary_refuted {operation : BitVec 256 → BitVec 256 → BitVec 256} {program : CIL.Program}
    {method : Nat} (fuel : Nat) (memory : Memory) (left right output : Reference) (actual : BitVec 256)
    (call : CallingConditions program memory [left, right] [output])
    (observed : (invoke program fuel method (binaryArguments left right output) memory).map
      (fun outcome => inputValue outcome.1 output) = .ok actual)
    (different : actual ≠ operation (inputValue memory left) (inputValue memory right)) :
    (wrappingBinary operation program).Refuted program method := by
  cases ran : invoke program fuel method (binaryArguments left right output) memory with
  | error _ => simp [ran, Except.map] at observed
  | ok outcome =>
    simp only [ran, Except.map, Except.ok.injEq] at observed
    exact .of_return (input := ⟨left, right, output⟩) call ran
      fun ⟨_, _, _, post⟩ => different (observed ▸ inputValue_of_encoded_read post)

/-- The contract reads the program only through its static descriptors, so it follows the
    program to any profile that agrees on the flags the program reads. -/
theorem wrappingBinary_reprofile {operation : BitVec 256 → BitVec 256 → BitVec 256} {program : CIL.Program}
    {method : Nat} {q : CIL.FeatureProfile} (p : CIL.FeatureProfile) (uniform : ∀ body ∈ program, body.profile = p)
    (agreement : program.ProfileAgreement p q) (holds : (wrappingBinary operation program).Holds program method) :
    (wrappingBinary operation (CIL.reprofile program q)).Holds (CIL.reprofile program q) method := by
  have same : wrappingBinary operation (CIL.reprofile program q) = wrappingBinary operation program := by
    simp only [wrappingBinary, CallingConditions, programStaticDescriptors_reprofile]
  rw [same]
  exact holds.reprofile p uniform agreement

/-- The 32 bytes `UInt256(u0, u1, u2, u3)` stores; a definition, so stepping does not expand it. -/
def limbBytes (u0 u1 u2 u3 : BitVec 64) : List (BitVec 8) := numberBytes (words u0 u1 u2 u3).toNat 32

theorem limbBytes_length (u0 u1 u2 u3 : BitVec 64) : (limbBytes u0 u1 u2 u3).length = 32 :=
  numberBytes_length _ _

/-- Constructor arguments of a four-limb struct at `this`. -/
structure WordInput where
  this : Reference
  u0 : BitVec 64
  u1 : BitVec 64
  u2 : BitVec 64
  u3 : BitVec 64

/-- `UInt256(u0, u1, u2, u3)` fills its 32 bytes with the limbs, lowest first. -/
def wordContract : MethodContract WordInput Unit where
  args input := [.reference (.address input.this), .scalar (.i64 input.u0), .scalar (.i64 input.u1),
    .scalar (.i64 input.u2), .scalar (.i64 input.u3)]
  results _ := []
  pre input m := m.WellFormed ∧ access m input.this 32 1 true = .ok ()
  footprint input := [(input.this, 32)]
  post input _ final _ := read final input.this 32 1 = .ok (limbBytes input.u0 input.u1 input.u2 input.u3)

theorem word_constructs : wordContract.Constructs 32 WordInput.this
    fun input _ => limbBytes input.u0 input.u1 input.u2 input.u3 :=
  ⟨fun _ => rfl, fun _ _ _ _ readback => readback⟩

/-- Four limb writes in order fill the 32 bytes at `this` and change nothing else. -/
theorem four_limb_writes {m m1 m2 m3 m4 : Memory} {this : Reference} {u0 u1 u2 u3 : BitVec 64}
    (w0 : write m { this with offset := this.offset + 0 } (numberBytes u0.toNat 8) 1 = .ok m1)
    (w1 : write m1 { this with offset := this.offset + 8 } (numberBytes u1.toNat 8) 1 = .ok m2)
    (w2 : write m2 { this with offset := this.offset + 16 } (numberBytes u2.toNat 8) 1 = .ok m3)
    (w3 : write m3 { this with offset := this.offset + 24 } (numberBytes u3.toNat 8) 1 = .ok m4)
    (formed : m4.WellFormed) (writable : access m4 this 32 1 true = .ok ()) :
    Confined [(this, 32)] m m4 ∧ read m4 this 32 1 = .ok (limbBytes u0 u1 u2 u3) := by
  have length : ∀ v : BitVec 64, (numberBytes v.toNat 8).length = 8 := fun _ => numberBytes_length _ _
  obtain ⟨allocation, ready⟩ := access_requirements writable
  have later : ∀ {a b : Memory} {r : Reference} {bytes old : List (BitVec 8)} {start : Nat},
      write a { this with offset := this.offset + start } bytes 1 = .ok b →
      read a r 8 1 = .ok old → r.offset + 8 ≤ this.offset + start → read b r 8 1 = .ok old :=
    fun written readable before => write_preserves_disjoint_read written readable (Or.inr (Or.inl before))
  have r0 := write_readback _ _ _ _ _ w0
  have r1 := write_readback _ _ _ _ _ w1
  have r2 := write_readback _ _ _ _ _ w2
  have r3 := write_readback _ _ _ _ _ w3
  rw [length] at r0 r1 r2 r3
  have two := read_append (left := 8) (right := 8) (ready.slice formed 0 16 (by decide) (by decide)).access
    (later w3 (later w2 (later w1 r0 (by simp)) (by simp)) (by simp))
    (by simpa using later w3 (later w2 r1 (by simp)) (by simp))
  have three := read_append (left := 16) (right := 8) (ready.slice formed 0 24 (by decide) (by decide)).access
    two (by simpa using later w3 r2 (by simp))
  have four := read_append (left := 24) (right := 8) (ready.slice formed 0 32 (by decide) (by decide)).access
    three (by simpa using r3)
  have covered : ∀ {a b : Memory} {start : Nat} {bytes : List (BitVec 8)},
      write a { this with offset := this.offset + start } bytes 1 = .ok b → start + bytes.length ≤ 32 →
      Confined [(this, 32)] a b :=
    fun written inside => Confined.write_within written ⟨_, List.mem_singleton_self _, rfl, by simp, by simp; omega⟩
  refine ⟨(covered w0 (by simp [length])).trans ((covered w1 (by simp [length])).trans
    ((covered w2 (by simp [length])).trans (covered w3 (by simp [length])))), ?_⟩
  simpa [limbBytes, numberBytes_words, List.append_assoc] using four

theorem words_and (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) :
    words a0 a1 a2 a3 &&& words b0 b1 b2 b3 = words (a0 &&& b0) (a1 &&& b1) (a2 &&& b2) (a3 &&& b3) := by
  simp only [words]; rw [BitVec.and_append, BitVec.and_append, BitVec.and_append]

theorem words_or (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) :
    words a0 a1 a2 a3 ||| words b0 b1 b2 b3 = words (a0 ||| b0) (a1 ||| b1) (a2 ||| b2) (a3 ||| b3) := by
  simp only [words]; rw [BitVec.or_append, BitVec.or_append, BitVec.or_append]

theorem words_xor (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) :
    words a0 a1 a2 a3 ^^^ words b0 b1 b2 b3 = words (a0 ^^^ b0) (a1 ^^^ b1) (a2 ^^^ b2) (a3 ^^^ b3) := by
  simp only [words]; rw [BitVec.xor_append, BitVec.xor_append, BitVec.xor_append]

/-- Storing a constructed temporary into a caller output: once the frame owning the temporary
    returns, only the output has changed and it reads back the stored bytes. -/
theorem store_constructed {memory updated final : Memory} {temporary output : Reference}
    {bytes : List (BitVec 8)} (formed : memory.WellFormed) (writable : access memory output 32 1 true = .ok ())
    (storage : ConstructStorage memory updated temporary 32) (framed : Confined [(temporary, 32)] updated final)
    (length : bytes.length = 32) :
    ∃ stored, write final output bytes 1 = .ok stored ∧ form final output = .ok output ∧
      ∀ frame : Frame, (∀ id ∈ frame.owned, memory.nextIdentity ≤ id) →
        Confined [(output, 32)] memory (leaveFrame frame stored) ∧
        read (leaveFrame frame stored) output 32 1 = .ok bytes := by
  have kept := storage.confined framed
  have old := formed.access_bound writable
  have ready : access final output 32 1 true = .ok () := (kept.access_write _ old 32 1).trans writable
  obtain ⟨stored, written⟩ := write_succeeds (bytes := bytes) (by rwa [length])
  refine ⟨stored, written, access_reference_valid _ _ _ _ _ ready, fun frame owned => ⟨?_, ?_⟩⟩
  · have dropped : Confined [] memory final := kept.forget_fresh (fresh := [(temporary, 32)]) (by simp [storage.fresh])
    exact ((dropped.widen (by simp)).trans (Confined.write_within written
      ⟨(output, 32), List.mem_singleton_self _, rfl, by simp, by simp [length]⟩)).after_leaveFrame owned
  · rw [(leaveFrame_preserves_memory_below frame stored _ owned).read output old]
    simpa [length] using write_readback _ _ _ _ _ written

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

end UInt256Model.Safety

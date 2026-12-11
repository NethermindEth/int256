import UInt256.Methods.Shift.ExtractLemmas
import UInt256.Methods.Shift.Limbs

namespace UInt256Proof.Shift

attribute [local simp] pack_extract_zero pack_extract_one pack_extract_two pack_extract_three

theorem left_words_zero (a0 a1 a2 a3 : BitVec 64) (count : Nat) (bound : count < 64) :
    pack a0 a1 a2 a3 <<< count =
      pack (a0 <<< count) ((a1 <<< count) ||| (a0 >>> (64 - count)))
        ((a2 <<< count) ||| (a1 >>> (64 - count)))
        ((a3 <<< count) ||| (a2 >>> (64 - count))) := by
  apply eq_of_words <;> simp [left_extract_low, left_extract_word, bound]

theorem right_words_zero (a0 a1 a2 a3 : BitVec 64) (count : Nat) (bound : count < 64) :
    pack a0 a1 a2 a3 >>> count =
      pack ((a0 >>> count) ||| (a1 <<< (64 - count)))
        ((a1 >>> count) ||| (a2 <<< (64 - count)))
        ((a2 >>> count) ||| (a3 <<< (64 - count))) (a3 >>> count) := by
  apply eq_of_words <;> simp [right_extract_word, extract_beyond, bound]

theorem left_move_one (a0 a1 a2 a3 : BitVec 64) :
    pack a0 a1 a2 a3 <<< 64 = pack 0 a0 a1 a2 := by
  apply eq_of_words <;> simp [left_extract_zero, left_extract_move]

theorem left_move_two (a0 a1 a2 a3 : BitVec 64) :
    pack a0 a1 a2 a3 <<< 128 = pack 0 0 a0 a1 := by
  apply eq_of_words <;> simp [left_extract_zero, left_extract_move]

theorem left_move_three (a0 a1 a2 a3 : BitVec 64) :
    pack a0 a1 a2 a3 <<< 192 = pack 0 0 0 a0 := by
  apply eq_of_words <;> simp [left_extract_zero, left_extract_move]

theorem right_move_one (a0 a1 a2 a3 : BitVec 64) :
    pack a0 a1 a2 a3 >>> 64 = pack a1 a2 a3 0 := by
  apply eq_of_words <;> simp [right_extract_move, extract_beyond]

theorem right_move_two (a0 a1 a2 a3 : BitVec 64) :
    pack a0 a1 a2 a3 >>> 128 = pack a2 a3 0 0 := by
  apply eq_of_words <;> simp [right_extract_move, extract_beyond]

theorem right_move_three (a0 a1 a2 a3 : BitVec 64) :
    pack a0 a1 a2 a3 >>> 192 = pack a3 0 0 0 := by
  apply eq_of_words <;> simp [right_extract_move, extract_beyond]

theorem left_words_one (a0 a1 a2 a3 : BitVec 64) (count : Nat)
    (bound : count < 64) :
    pack a0 a1 a2 a3 <<< (64 + count) =
      pack 0 (a0 <<< count) ((a1 <<< count) ||| (a0 >>> (64 - count))) ((a2 <<< count) ||| (a1 >>> (64 - count))) := by
  simp [BitVec.shiftLeft_add, left_move_one, left_words_zero _ _ _ _ count bound]

theorem left_words_two (a0 a1 a2 a3 : BitVec 64) (count : Nat)
    (bound : count < 64) :
    pack a0 a1 a2 a3 <<< (128 + count) =
      pack 0 0 (a0 <<< count) ((a1 <<< count) ||| (a0 >>> (64 - count))) := by
  simp [BitVec.shiftLeft_add, left_move_two, left_words_zero _ _ _ _ count bound]

theorem left_words_three (a0 a1 a2 a3 : BitVec 64) (count : Nat)
    (bound : count < 64) :
    pack a0 a1 a2 a3 <<< (192 + count) =
      pack 0 0 0 (a0 <<< count) := by
  simp [BitVec.shiftLeft_add, left_move_three, left_words_zero _ _ _ _ count bound]

theorem right_words_one (a0 a1 a2 a3 : BitVec 64) (count : Nat)
    (bound : count < 64) :
    pack a0 a1 a2 a3 >>> (64 + count) =
      pack ((a1 >>> count) ||| (a2 <<< (64 - count))) ((a2 >>> count) ||| (a3 <<< (64 - count))) (a3 >>> count) 0 := by
  simp [BitVec.shiftRight_add, right_move_one, right_words_zero _ _ _ _ count bound]

theorem right_words_two (a0 a1 a2 a3 : BitVec 64) (count : Nat)
    (bound : count < 64) :
    pack a0 a1 a2 a3 >>> (128 + count) =
      pack ((a2 >>> count) ||| (a3 <<< (64 - count))) (a3 >>> count) 0 0 := by
  simp [BitVec.shiftRight_add, right_move_two, right_words_zero _ _ _ _ count bound]

theorem right_words_three (a0 a1 a2 a3 : BitVec 64) (count : Nat)
    (bound : count < 64) :
    pack a0 a1 a2 a3 >>> (192 + count) =
      pack (a3 >>> count) 0 0 0 := by
  simp [BitVec.shiftRight_add, right_move_three, right_words_zero _ _ _ _ count bound]

end UInt256Proof.Shift

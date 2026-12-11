import Std

namespace UInt256Proof.Shift

theorem extract_beyond (value : BitVec width) (start : Nat) (bound : width ≤ start) :
    value.extractLsb' start length = 0 := by
  ext i hi; simp [BitVec.getLsbD_of_ge value (start + i) (by omega)]

theorem left_extract_move (value : BitVec width) (start count : Nat)
    (startBound : count ≤ start) (endBound : start + 64 ≤ width) :
    (value <<< count).extractLsb' start 64 = value.extractLsb' (start - count) 64 := by
  ext i hi; simp [show start + i < width by omega, show ¬start + i < count by omega]; congr 1; omega

theorem left_extract_zero (value : BitVec width) (start count : Nat)
    (countBound : start + 64 ≤ count) :
    (value <<< count).extractLsb' start 64 = 0 := by
  ext i hi; simp; omega

theorem right_extract_move (value : BitVec width) (start count : Nat) :
    (value >>> count).extractLsb' start 64 = value.extractLsb' (start + count) 64 := by
  ext i hi; simp; congr 1; omega

theorem left_extract_low (value : BitVec width) (count : Nat) (widthBound : 64 ≤ width) :
    (value <<< count).extractLsb' 0 64 = value.extractLsb' 0 64 <<< count := by
  ext i hi; by_cases h : i < count <;> simp [h, show i < width by omega, show i - count < width by omega]

theorem left_extract_word (value : BitVec width) (start count : Nat)
    (startBound : 64 ≤ start) (endBound : start + 64 ≤ width) (countBound : count < 64) :
    (value <<< count).extractLsb' start 64 =
      (value.extractLsb' start 64 <<< count) |||
        (value.extractLsb' (start - 64) 64 >>> (64 - count)) := by
  ext i hi
  by_cases h : i < count <;> simp [h, show start + i < width by omega, show ¬start + i < count by omega,
    show 64 - count + i < 64 ↔ i < count by omega] <;> congr 1 <;> omega

theorem right_extract_word (value : BitVec width) (start count : Nat)
    (countBound : count < 64) :
    (value >>> count).extractLsb' start 64 =
      (value.extractLsb' start 64 >>> count) |||
        (value.extractLsb' (start + 64) 64 <<< (64 - count)) := by
  ext i hi
  by_cases h : i < 64 - count <;> simp [h, show count + i < 64 ↔ i < 64 - count by omega] <;> (try congr 1) <;> omega

end UInt256Proof.Shift

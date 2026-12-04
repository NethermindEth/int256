import CIL.Types

open CIL
namespace UInt256Model.Compare

/-- Exact values supplied by the current three-way comparison API. -/
def compareWord (left right : Nat) : W32 :=
  if left < right then BitVec.ofInt 32 (-1) else if left = right then 0 else 1

end UInt256Model.Compare

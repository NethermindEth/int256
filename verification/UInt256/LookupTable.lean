import CIL.VectorMemory
import CIL.SIMD.Vector
import UInt256.Arithmetic.Cascade

open CIL CIL.Vector

namespace UInt256Proof.SIMD

def cascadeVector (index : W32) : V256 :=
  pack256 (if index.getLsbD 0 then 1 else 0)
    (if index.getLsbD 1 then 1 else 0)
    (if index.getLsbD 2 then 1 else 0)
    (if index.getLsbD 3 then 1 else 0)

end UInt256Proof.SIMD

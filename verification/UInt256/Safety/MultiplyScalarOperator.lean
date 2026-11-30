import UInt256.Safety.MultiplyMethodContract
import UInt256.Safety.ScalarResultContract

namespace UInt256Proof.Multiply
open CIL.Safety UInt256Model.Safety

/-- A widening conversion returns the UInt256 holding the zero-extended primitive and changes no caller memory. -/
def widening {α : Type} (encode : α → CIL.Value) (value : α → BitVec 256) : MethodContract α CIL.Value where
  args w := [.scalar (encode w)]
  results v := [.scalar v]
  pre _ memory := memory.WellFormed
  footprint _ := []
  post w _ _ v := v = .aggregate (numberBytes (value w).toNat 32)

end UInt256Proof.Multiply

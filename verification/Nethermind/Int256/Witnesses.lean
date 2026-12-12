import Nethermind.Int256.Contracts
import CIL.Safety.FixtureMemory

/-!
# Witnesses for the published preconditions

Concrete memories that meet `Calling`, so no published contract holds vacuously: three separate
32-byte buffers, and one buffer passed as every operand and the output (the overlap the contracts
allow).
-/

namespace Nethermind.Int256.Witnesses

open CIL.Safety Nethermind.Int256.Contracts

/-- Two initialized operands and an output, each its own 32-byte buffer. -/
def separate : Memory := fixtureMemory 32 [[5], [7], []]

example : Calling separate [fixtureRef 0, fixtureRef 1] [fixtureRef 2] :=
  ⟨fixtureMemory_validCall 32 _ _ _, staticWorld_of_empty _ _⟩

/-- `Add(in x, in x, out x)` on one buffer. -/
example : Calling separate [fixtureRef 0, fixtureRef 0] [fixtureRef 0] :=
  ⟨fixtureMemory_validCall 32 _ _ _, staticWorld_of_empty _ _⟩

-- The words the contracts read are the little-endian buffer contents.
#guard word separate (fixtureRef 0) = 5
#guard word separate (fixtureRef 1) = 7
#guard word (fixtureMemory 32 [List.replicate 32 0xff]) (fixtureRef 0) = BitVec.allOnes 256
#guard wordBytes 0x0102 = [2, 1] ++ List.replicate 30 0

end Nethermind.Int256.Witnesses

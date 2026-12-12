import Nethermind.Int256.Reciprocal
import Nethermind.Int256.DivideBy64

/-!
# Vectors for the division kernels' models

Edge vectors for the reciprocal and the two-by-one step the kernel contracts are stated with, checked
against `Nat` division. Changing any expected value fails the build. The last guard is a negative
control: with a reciprocal other than `reciprocal d`, the step returns a wrong quotient, so the
contract's reciprocal precondition is not vacuous.
-/

namespace Nethermind.Int256.Division

/-- `uh·2^64 + ul` divided by `d`, in naturals. -/
def natDivRem (uh ul d : Nat) : Nat × Nat := ((uh * 2 ^ 64 + ul) / d, (uh * 2 ^ 64 + ul) % d)

#guard (reciprocal 0x8000000000000000#64).toNat == 2 ^ 64 - 1
#guard (reciprocal 0xFFFFFFFFFFFFFFFF#64).toNat == 1
#guard (reciprocal 0xC000000000000000#64).toNat == (2 ^ 128 - 1) / (3 * 2 ^ 62) - 2 ^ 64

-- The table seed and three refinements reach the exact reciprocal at the ends of the range and inside it.
#guard [0x8000000000000000#64, 0x8000000000000001#64, 0x80FFFFFFFFFFFFFF#64, 0x9E3779B97F4A7C15#64,
    0xC000000000000000#64, 0xFF00000000000000#64, 0xFFFFFFFFFFFFFFFF#64].all fun d =>
  reciprocalSteps d (BitVec.ofNat 64 (seed (seedIndex d.toNat))) == reciprocal d

-- The two-by-one step is `Nat` division for normalised divisors above the high word.
#guard [(0, 0, 2 ^ 63), (5, 7, 2 ^ 63 + 1), (2 ^ 63, 2 ^ 64 - 1, 2 ^ 64 - 1), (2 ^ 64 - 2, 2 ^ 64 - 1, 2 ^ 64 - 1),
    (0x9E3779B97F4A7C14, 0x0123456789ABCDEF, 0x9E3779B97F4A7C15), (2 ^ 63 - 1, 0, 2 ^ 63)].all fun (uh, ul, d) =>
  let r := divRem2By1 (BitVec.ofNat 64 uh) (reciprocal (BitVec.ofNat 64 d)) (BitVec.ofNat 64 d) (BitVec.ofNat 64 ul)
  (r.1.toNat, r.2.toNat) == natDivRem uh ul d

-- Negative control: a zero reciprocal for `d = 2^63` gives a wrong quotient.
#guard (divRem2By1 (BitVec.ofNat 64 (2 ^ 62)) 0 (BitVec.ofNat 64 (2 ^ 63)) 0).1.toNat != (natDivRem (2 ^ 62) 0 (2 ^ 63)).1

end Nethermind.Int256.Division

import EthLib.Base.U256
import EthLib.Execution.Evm.Instructions.Arithmetic
import EthLib.Execution.Evm.Instructions.Bitwise
import EthLib.Execution.Evm.Instructions.Comparison

/-!
# Checks of the vendored EthLib word semantics

The vendored spec runs on edge vectors before anything is proved against it: the shift table of
[EIP-145](https://eips.ethereum.org/EIPS/eip-145#test-cases), and the division-by-zero, overflow
and sign cases of Appendix H of the Yellow Paper that ethereum/tests `VMTests` exercise. Each
`#guard` is evaluated when this module builds.
-/

namespace Nethermind.Int256.SpecVectors

open EthLib.Base EthLib.Execution.Evm

/-- 2^256 - 1. -/
def max : U256 := BitVec.allOnes 256

/-- -2^255 in two's complement. -/
def minSigned : U256 := 1 <<< 255

-- Wrap-around.
#guard add max 1 = 0
#guard sub 0 1 = max
#guard mul max max = 1
#guard mul (1 <<< 128) (1 <<< 128) = 0

-- Division and remainder by 0 give 0.
#guard div 7 0 = 0
#guard EthLib.Execution.Evm.mod 7 0 = 0
#guard sdiv 7 0 = 0
#guard smod 7 0 = 0
#guard div 7 2 = 3
#guard EthLib.Execution.Evm.mod 7 2 = 1

-- SDIV rounds toward zero, overflows on -2^255 / -1, and SMOD takes the dividend's sign.
#guard sdiv (0 - 7) 2 = 0 - 3
#guard sdiv minSigned max = minSigned
#guard smod (0 - 7) 2 = 0 - 1
#guard smod 7 (0 - 2) = 1

-- ADDMOD and MULMOD reduce the exact sum and product, not the wrapped one.
#guard addmod max max 7 = BitVec.ofNat 256 ((2 * (2 ^ 256 - 1)) % 7)
#guard addmod max 1 max = 1
#guard mulmod max max 12 = BitVec.ofNat 256 (((2 ^ 256 - 1) * (2 ^ 256 - 1)) % 12)
#guard addmod 1 2 0 = 0
#guard mulmod 3 4 0 = 0

-- EXP wraps, and 0^0 is 1.
#guard exp 0 0 = 1
#guard exp 2 255 = minSigned
#guard exp 2 256 = 0
#guard exp 3 (BitVec.ofNat 256 (2 ^ 64)) = BitVec.ofNat 256 (Nat.powMod 3 (2 ^ 64) (2 ^ 256))

-- SIGNEXTEND.
#guard signextend 0 0xff = max
#guard signextend 0 0x7f = 0x7f
#guard signextend 31 0xff = 0xff
#guard signextend 32 0xff = 0xff

-- The EIP-145 test cases.
#guard bitwiseShl 0x00 1 = 1
#guard bitwiseShl 0x01 1 = 2
#guard bitwiseShl 0xff 1 = minSigned
#guard bitwiseShl 0x0100 1 = 0
#guard bitwiseShl 0x0101 1 = 0
#guard bitwiseShl 0x00 max = max
#guard bitwiseShl 0x01 max = max - 1
#guard bitwiseShl 0xff max = minSigned
#guard bitwiseShl 0x0100 max = 0
#guard bitwiseShl 0x01 0 = 0
#guard bitwiseShl 0x01 (max >>> 1) = max - 1
#guard bitwiseShr 0x00 1 = 1
#guard bitwiseShr 0x01 1 = 0
#guard bitwiseShr 0x01 minSigned = 1 <<< 254
#guard bitwiseShr 0xff minSigned = 1
#guard bitwiseShr 0x0100 minSigned = 0
#guard bitwiseShr 0x0101 minSigned = 0
#guard bitwiseShr 0x00 max = max
#guard bitwiseShr 0x01 max = max >>> 1
#guard bitwiseShr 0xff max = 1
#guard bitwiseShr 0x0100 max = 0
#guard bitwiseShr 0x01 0 = 0
#guard bitwiseSar 0x00 1 = 1
#guard bitwiseSar 0x01 1 = 0
#guard bitwiseSar 0x01 minSigned = (3 : U256) <<< 254
#guard bitwiseSar 0xff minSigned = max
#guard bitwiseSar 0x0100 minSigned = max
#guard bitwiseSar 0x0101 minSigned = max
#guard bitwiseSar 0x00 max = max
#guard bitwiseSar 0x01 max = max
#guard bitwiseSar 0xff max = max
#guard bitwiseSar 0x0100 max = max
#guard bitwiseSar 0x01 0 = 0
#guard bitwiseSar 0xfe (1 <<< 254) = 1
#guard bitwiseSar 0xf8 (max >>> 1) = 0x7f
#guard bitwiseSar 0xfe (max >>> 1) = 1
#guard bitwiseSar 0xff (max >>> 1) = 0
#guard bitwiseSar 0x0100 (max >>> 1) = 0

-- BYTE, from the most significant end.
#guard getByte 0 minSigned = 0x80
#guard getByte 31 0xff = 0xff
#guard getByte 32 max = 0

-- Comparisons, unsigned and signed.
#guard lessThan 1 max = 1
#guard signedLessThan max 1 = 1
#guard greaterThan max 1 = 1
#guard signedGreaterThan max 1 = 0
#guard equal max max = 1
#guard isZero 0 = 1

-- Big-endian bytes.
#guard (U256.toBeBytes 0x0102).toList = List.replicate 30 0 ++ [1, 2]
#guard U256.fromBeBytes (Vector.ofFn fun i => if i.val = 31 then 5 else 0) = 5

end Nethermind.Int256.SpecVectors

# Multiplication verification fixtures

These preserve the original multiplication regression cases from
`verification/uint256-memory-safety`: one of the two positive variants and the five mutations.
Each negative proves that the compiled method cannot satisfy the complete
checked wrapping multiplication contract, and the unmodified production proof
must be rejected without leaving a certificate.

The fixture-only software Multiply64 fallback now uses Math.BigMul, matching
the current production implementation. The previous fallback was checked
against the replacement and BigInteger for 10,081 edge/random products with
hardware intrinsics both enabled and disabled. Hardware branches and every
original mutation, initial-memory witness, and expected byte remain unchanged.

AlternativeOrder swaps two carry-counted additions. Its proof reuses the
production walk (`multiply_proofs`) and closes the 4x4 kernel with its
columns summed in the swapped order (`product4x4_swap`). It is the one positive refactor fixture kept for this family;
the original ExtractedHelper positive was dropped.

The cases are variants of the scalar `Multiply` gate (`WrongBmiHigh` on `x64-v3`) in
`verification/gates.json`. Run them from `verification/`:

    dotnet .lake/packages/leancil/Extractor/bin/Nethermind.LeanCIL.dll gates gates.json --only Multiply

# UInt256 verification with LeanCIL

This directory consumes LeanCIL through the [pinned Lake dependency](lakefile.toml).
CIL semantics, extraction, and verification infrastructure belong to LeanCIL;
this directory contains only UInt256 specifications, proofs, regression fixtures and the
manifests that LeanCIL's `gates` and `bindings` commands read.

Proofs establish arithmetic results, finite return, permitted overlap and preservation of
caller memory. Frame setup supplies typed storage evidence for numeric locals; initialized
values and later writes require their own checked facts. Profile-parametric comparison proofs
use `ProfileAgreement.of_flags` and a kernel-checked empty feature-read list for scalar programs.
See LeanCIL's [proof guide](https://github.com/NethermindEth/LeanCIL/blob/d6e47339ccd4195a15922f7c65d5db99a4b5702d/docs/PROOFS.md)
for the checked execution and contract APIs, and its
[consumer guide](https://github.com/NethermindEth/LeanCIL/blob/d6e47339ccd4195a15922f7c65d5db99a4b5702d/docs/CONSUMERS.md)
for the commands and manifest formats used here.

Whole-path ARM addition and multiplication proofs compose checked execution through `WP`.
Local snapshots supply initialized loads and carry updated values across actual stores;
writable unknown homes do not authorize reads. Add/Subtract repair proofs share frame initialization and the checked
storage-call/flag-return suffix. Mixed-vector multiplication uses the same snapshot rules for
word and vector homes, retaining the helper's exact write footprint and caller-memory obligations.

## Verification scope

The 153 method/profile gates (509 variant profiles) in `gates.json` include all
87 scalar targets: addition/subtraction and their reporting variants,
multiplication, bitwise operations, shifts, equality, and ordering. Accelerated
gates currently cover vector bitwise operations and shifts, vector/SSE equality,
AVX2/AVX512 ordering, all seven multiplication entries on `arm64-advsimd`, `x64-v3`,
`x64-v4`, `x64-v3-v128` and `x64-v4-v128`, and `Add`/`AddOverflow`/`Subtract`/`SubtractUnderflow`
on `arm64-advsimd`, `x64-sse42`, `x64-v3` and `x64-v4`.
Profiles follow the .NET 11 CoreCLR runtime groups (LeanCIL `docs/RUNTIME-PROFILES.md`); each method is gated
on one profile per distinct reachable body. The ordering operators' Vector256-only path needs Vector256
acceleration without AVX2, which no .NET 11 runtime reports, so it has no gate.
The Vector128 `Add`, `AddOverflow`, `Subtract` and `SubtractUnderflow` gates
(`templates/{AddVector128Arm,AddVector128Sse,SubtractVector128}.lean.in`) prove each reachable helper
against its own `MethodContract` with the tactics in `UInt256/Methods/{Add,Subtract}/Vector128Steps.lean`
and `UInt256/Methods/AddSubtract/ScalarSteps.lean`, which the scalar gates share. `Add` and `Subtract` prove
`wrappingBinary`; `AddOverflow` and `SubtractUnderflow` prove `reportingBinary` with the exact unsigned flag.
The AVX2/AVX512 contracts (`UInt256/Methods/{Add,Subtract}/Vector256*.lean`) bind every reachable body by `rfl`.
Gates bind each reachable body from `Extracted` with `bind_method`. The multiplication gates
(`multiply_proofs` in `UInt256/Safety/MultiplyMethodContract.lean`) bind `Multiply` and each helper in
the profile's own extraction and prove each against its contract.
The `Add` gate includes its four reachable helpers. `templates/AddScalar.lean.in` proves the allocation-aware
`wrappingBinary` contract: finite checked execution, addition modulo 2^256 of
the initial operands, writable output, and preservation of caller bytes outside
the output. Valid overlap between inputs and output is allowed.
`AddOverflow` additionally proves the exact unsigned carry flag. Subtraction
preserves the same wrapping, overlap and caller-memory contracts;
`SubtractUnderflow` proves the exact unsigned borrow flag. The comparison
gates prove results from the initial operands, finite checked return, and
preservation of caller memory.

Each gate applies to its LeanCIL feature profile and a successfully
initialized `Nethermind.Int256.UInt256` type (the manifest's `initializedTypes`); it does not
prove the static constructor. Every scalar target has a scalar gate,
but some accelerated profile and regression-fixture cases still require
proofs. Supporting arithmetic and profile-transport lemmas do not
replace a certificate for the extracted compiled implementation. Changes to
shared proofs require recertification against the final source snapshot.

## Published contracts and the EthLib specification

`Nethermind/Int256/` states the gated static `UInt256` and `Int256` methods against the EVM word semantics of
[ethereum/EthLib](https://github.com/ethereum/EthLib), in a form LeanCIL's `export-contracts` can
publish, so a caller proof such as the Nethermind EVM can import them instead of extracting
`Nethermind.Int256`.

| Module | Content |
| --- | --- |
| `Contracts.lean` | The published interface: one `MethodContract` per exported method. It imports only the LeanCIL framework. |
| `Refinement.lean` | Each gate contract implies its published one, for a program with no static fields. |
| `EthLib.lean` | Each published operation is the EthLib instruction: ADD, SUB, MUL, AND, OR, XOR, NOT, LT, GT, SLT, SGT, EQ (and their negations), SHL, SHR and SAR. |
| `Steps.lean`, `Signed.lean`, `Sar.lean` | Lemmas the `Int256` gates share: a field address at offset 0, two's-complement order decided by a signed top limb, and the arithmetic shift as the stored limbs. |
| `Division.lean`, `DivideByPowerOfTwo.lean`, `DivRem2By1.lean`, `Reciprocal*.lean`, `KnuthStep.lean`, `LongDivision.lean`, `DivideBy64.lean`, `ZeroCounts.lean` | Lemmas the division gates share: the power-of-two shifts, Möller–Granlund 2-by-1 division with a reciprocal, the table-and-Newton reciprocal, Knuth's digit step, and normalising a dividend by its divisor's leading zeros. |
| `DivisionVectors.lean` | `#guard` checks of the reciprocal and the 2-by-1 step against `Nat` division, with a negative control. |
| `SpecVectors.lean` | `#guard` checks of the vendored spec on edge vectors. |
| `Witnesses.lean` | Concrete memories that meet every published precondition. |

`Specs/EthLib/` vendors these EthLib modules verbatim from
[`c30c67f`](https://github.com/ethereum/EthLib/tree/c30c67f837a0c6f3d042b68d432ff3afec8b9efd)
(CC0; the licence is next to them): `Base/U256`, its byte-order dependencies, and
`Execution/Evm/Instructions/{Arithmetic,Bitwise,Comparison}`. They build unchanged on Lean 4.35.0.
The published contracts are stated on `BitVec 256`, which is EthLib's `U256`, and do not import EthLib.
A consumer with its own EthLib copy can import them without module collisions.

`SpecVectors.lean` runs the spec on the [EIP-145](https://eips.ethereum.org/EIPS/eip-145#test-cases)
shift table and on the Yellow Paper edge cases:

- wrap-around;
- division and remainder by zero;
- the SDIV overflow of -2^255 / -1;
- the sign of SMOD;
- ADDMOD and MULMOD over the exact sum and product;
- 0^0, SIGNEXTEND and BYTE.

Changing one expected value, such as `div 7 0 = 7`, fails the build.

Every published contract takes readable inputs and a writable output of 32 bytes each, which
may overlap, plus a valid static registry (`Calling`). It states that:

- the method returns normally;
- it writes only the output;
- the output, or the returned `bool`, is the operation applied to the operands' initial values.

A word is read from its 32 bytes least significant first, which is the layout of `UInt256`'s four limbs.

| Contract | Method | EthLib |
| --- | --- | --- |
| `add`, `subtract`, `multiply` | `UInt256.Add`, `Subtract`, `Multiply` | `add`, `sub`, `mul` |
| `addOverflow`, `subtractUnderflow` | `UInt256.AddOverflow`, `SubtractUnderflow` | `add` and whether it wrapped; `sub` and `lessThan` |
| `and`, `or`, `xor`, `not` | `UInt256.And`, `Or`, `Xor`, `Not` | `bitwiseAnd`, `bitwiseOr`, `bitwiseXor`, `bitwiseNot` |
| `lsh`, `rsh` | `UInt256.Lsh`, `Rsh` | `bitwiseShl`, `bitwiseShr` for a count in `[0, 2^31)` |
| `lessThan`, `lessThanOrEqual`, `greaterThan`, `greaterThanOrEqual` | the `in UInt256` ordering operators | `lessThan`, `greaterThan` |
| `equal`, `notEqual` | `op_Equality`, `op_Inequality` | `equal` |
| `signedLessThan`, `signedGreaterThan` | the `in Int256` operators `<` and `>` | `signedLessThan`, `signedGreaterThan` |
| `sar` | `Int256.RightShift(in Int256, int, out Int256)` | `bitwiseSar` for a count in `[0, 2^31)` |

`lsh`, `rsh` and `sar` also state the result for a negative count, which is a shift by the count modulo 64.
The EVM never passes a negative count.

Each exported gate also proves `export_correctness`: the published contract follows from the
gate's own theorem through `Refinement`, and the gate checks the program's static list is empty.
`export-contracts` checks each export again with fresh verification and writes the sidecar.
`manifests/exports.json` lists the exports, and `export.ps1` certifies their gates and writes
`artifacts/Nethermind.Int256.leancil.contracts`.

Exporting needs LeanCIL's projection of struct layouts that implement interfaces
([LeanCIL#801](https://github.com/NethermindEth/LeanCIL/pull/801)). `lakefile.toml` pins that PR's
commit until it merges; repin to LeanCIL `main` then.

Not yet exported:

| Operation | Reason |
| --- | --- |
| `Divide`, `Mod`, `AddMod`, `MultiplyMod`, `Int256.Divide`, `Int256.Mod` | They throw `DivideByZeroException` on a zero divisor or modulus, where the EVM gives 0, so the contract needs a nonzero precondition or a raise outcome. Their bodies are Knuth division over a reciprocal table (Möller–Granlund), not yet proved. |
| `Exp` | Reads the static `UInt256.One`, so its extraction carries a static-value assumption, which `export-contracts` refuses. |
| SIGNEXTEND | The library has no such method. |
| `ToBigEndian`, `ToLittleEndian` | Instance methods writing a `Span<byte>`; `export-contracts` takes static methods. |

## Run

Install .NET SDK 11.0.101 exactly (`global.json` pins it with `rollForward: disable`, and CI checks
`dotnet --version` against `VERIFICATION_DOTNET_SDK`, because the published implementation hash depends on the
compiler), PowerShell 7, Git, and elan.
Lake selects Lean 4.35.0 using `lean-toolchain`.

```powershell
# Resolve the LeanCIL pin, build its tool and the Release production assembly, and write the
# catalogued binding sources. -Check compares them instead of writing.
./verification/prepare.ps1

# From verification/: build and audit the extraction-independent supporting library.
lake build
dotnet .lake/packages/leancil/Extractor/bin/Nethermind.LeanCIL.dll audit-library --project . `
  --module UInt256 --prefix UInt256Model --prefix UInt256Proof --axioms propext,Quot.sound,Classical.choice
dotnet .lake/packages/leancil/Extractor/bin/Nethermind.LeanCIL.dll audit-library --project . `
  --module Nethermind.Int256.EthLib --module Nethermind.Int256.Refinement `
  --module Nethermind.Int256.SpecVectors --module Nethermind.Int256.Witnesses `
  --module Nethermind.Int256.Steps --module Nethermind.Int256.Signed --module Nethermind.Int256.Sar `
  --module Nethermind.Int256.Division --module Nethermind.Int256.DivideByPowerOfTwo --module Nethermind.Int256.DivisionVectors --module Nethermind.Int256.DivRem2By1 --module Nethermind.Int256.Reciprocal --module Nethermind.Int256.ZeroCounts --module Nethermind.Int256.DivideBy64 --module Nethermind.Int256.KnuthStep `
  --prefix Nethermind.Int256 --axioms propext,Quot.sound,Classical.choice

# Certify scalar Add and run its regression variants.
dotnet .lake/packages/leancil/Extractor/bin/Nethermind.LeanCIL.dll gates gates.json --only Add-scalar
```

`lake build` streams the library build, so `sorry` warnings are visible; `audit-library` then
kernel-replays every module of the `UInt256` closure outside the certified LeanCIL library and
audits, from those replayed oleans, every theorem in the `UInt256Model` and `UInt256Proof`
namespaces (private theorems included), allowing only `propext`, `Classical.choice`, and
`Quot.sound`. No UInt256 code runs during replay or audit, and either namespace matching no
theorem fails. Import new extraction-independent modules from `UInt256.lean` so the audit covers
them. The audit produces no assembly certificate.

`leancil gates` extracts each selected method from the production assembly, checks its proof and
imports in a clean package, reuses source-bound certified artifacts where available,
kernel-checks new consumer modules, audits axioms, and records the assembly, extraction and proof
identities under `artifacts/gates/`. `--only` takes a gate name, a `gate/profile` or a full row
id `gate/profile/variant` (`production` is the gate's own row); `--method` and `--profile` select
by those fields. Every row still receives its own certificate or rejection. Lean defaults to two
worker threads to bound parallel kernel-replay memory; set `LEAN_NUM_THREADS` to override this.
Keep the environment stable within a run: LeanCIL binds it into cache identities.

## Manifests and generated sources

`gates.json` is the gate manifest. Each gate names a method selector, its profiles, its proof
file and the theorem that states the full contract; review each new gate for that. Its regression
cases are the gate's `variants`. The `x64-v3-v128` and `x64-v4-v128` profiles are defined in
`manifests/profiles/`. `manifests/costs.json` holds measured serial seconds per gate and profile,
which `--plan` uses to balance jobs; a gate without a measurement costs its method's median.

`bindings.json` is the binding catalog. `leancil bindings bindings.json` expands its families
from `templates/*.lean.in` into the 150 generated gate proofs under `proofs/Bindings/`; the other 3 gate
proofs (`proofs/*.lean`) are handwritten. Edit the catalog or a template
rather than a generated file. The catalog covers primitive operators, comparisons, bitwise
operations, shifts, accelerated Add/Subtract and Multiply wrappers. The contracts, checked
method-body equalities and profile theorems are part of the generated source that the verifier
hashes and checks. `--check` fails if a generated file differs from its template.

Generated sources are ignored by git, materialized before planning, verification and the library audit,
and remain part of the audited source closure.

## Continuous integration

`.github/workflows/verification.yml` runs every gate and variant on main and on manual dispatch.
On PRs, `leancil gates --plan 8 --changed <path>...` selects the rows whose extraction, proof
imports, fixture project or template depend on a changed file. A change under `selection.all`
in `gates.json` (build configuration, the LeanCIL pin, the catalog, its templates, `prepare.ps1`,
`native-witness.ps1`, the workflow) selects every row, and test-only or benchmark-only changes
select none. The contract audit runs when a PR changes production code, build inputs, this
workflow or any verification source other than documentation. The stable `Verify UInt256` check
always runs and requires every selected check to pass.

A manual dispatch can name gates in its `only` input (ids or id prefixes, space-separated); it
then verifies just those rows and skips the contract export and audit.

The `lean-build` job runs on every run and builds every library module with `lake build`, where a
`sorry` only warns. Beside it, the `lean-wip` job runs `wip.ps1` against the run's certified
library: each proof in `manifests/wip.json`, which has no gate yet, is extracted and checked with
`leancil verify --goals`. Open goals are listed and pass; a Lean error fails. A proof moves from
`manifests/wip.json` to `gates.json` once it closes.

CI builds and kernel-checks the shared LeanCIL library once per run; certificate jobs validate the
producer's manifest digest before reusing it. The plan divides the selected rows into at most
eight groups, four running concurrently. A regression variant stays in the group of its gate and
profile, since it reuses the production extraction and statement. Each group job runs
`--plan-group` with two workspaces, uploads its results, and the final job runs
`--require-results`, which fails unless every planned row has exactly one passing result. Each
group publishes stage timings and command transcripts.

Successful main-branch runs also export portable support: each group writes one manifest of the
extraction-independent support it certified, with the compiled artifacts beside it. On later
runs the select job looks up the latest successful push to this repository's `main` branch and
takes each manifest's digest from its artifact name in GitHub's metadata. PR artifacts cannot
provide that trust anchor. Group jobs download the manifests and give the digests separately to
LeanCIL with `LEANCIL_RESTORE_CONSUMER_SUPPORT=true`, so Lake reuses the producer's compiled
support when the sources, toolchain, tools and bound environment match; every restored file is
checked against its manifest hash. Kernel replay is reused only for modules whose complete
compiled import closure, source snapshot, verifier, toolchain and pinned dependencies match.
Missing or expired artifacts fall back to normal verification; a downloaded manifest with an
incorrect digest fails verification. No machine-local signing secret is exported.

## Upstream status and remaining work

The pinned extractor handles initialization assumptions, consumer proof packages and
`Unsafe.SkipInit<T>`. Scalar Add extracts its actual `StoreLimbs` helper.
SkipInit preserves memory; the proof establishes initialization through subsequent writes.
Extraction output is ignored. Each gate checks its expected UInt256 helper bodies against
that output, including byte-offset fields, parameter homes and Boolean return normalization.
The extractor and CIL semantics remain upstream. Extraction admission is separate from
certification: a certificate requires a successful proof of the selected contract for the
extracted method.

## Regression fixtures

Each variant in `gates.json` builds a fixture project under `Tests/Fixtures/<group>/` with its
`FixtureCase`, extracts the gate's method from it, and states what must hold:

- `program` compares the extracted program with the production one or with another variant's
  (`programOf`): `same` for controls that must not change the extraction, `different` for
  mutations and refactors that must.
- `expect: certifies` proves the production contract for the changed body, with the production
  proof or a fixture proof.
- `expect: rejected` requires the production proof to fail without leaving a certificate, and
  its `refutation` certifies a checked contract refutation from a fixture template filled with
  the case's witness values.
- `expect: unchanged` checks only the program relation, for a mutation that no gated
  extraction of that profile reaches.

Fixture builds enforce code style and documentation comments, so an unused directive fails them.
Besides its Baseline (and, where present, Renamed) control, each kernel family keeps one positive
refactor fixture, a changed method body proved against the production contract: Add and Subtract
`ExtractedHelper`, Multiply `AlternativeOrder`, Bitwise `BitwiseHelper`, Shift `LshHelper`, SIMD
and Reporting `EquivalentMask`, Equality `EquivalentReduction` and Compare `ComparisonAlternative`.
Extractor rejection fixtures (unsupported instructions, static initializers, metadata mutations)
are covered by LeanCIL's own tests. Each group's `Tests/Fixtures/<group>/README.md` maps its cases.

`LshHelper` (count computed by a compiled helper) is certified for `Lsh`, `LeftShift` and `op<<`
on scalar and `x64-v3` by the templates `Tests/Fixtures/Shift/LshHelper/<Method>.lean.in`, which
prove the helper's `count >> 6` contract and step the production route through that call
(`shift_out_steps` with the helper's contract). `LshEarlyStore` (output limb zeroed before the input is read) is an
aliasing negative.

The rejected Bitwise mutations `BitwiseWrongOperator` and `BitwiseEarlyStore` also run natively:
after each group, `native-witness.ps1` checks that every such row in its results was rejected,
confirms the fixture assembly still matches its extraction, and runs
`Tests/Fixtures/Bitwise/NativeWitness` against it with `DOTNET_EnableHWIntrinsic` set to 1 and
to 0, so each refutation witness matches what .NET computes.

The Safety variants of scalar Add are the compiled memory-safety probes: each negative certifies
a checked refutation of the public Add contract from a fault pinned to its method, instruction,
rule, reference and width, and each positive certifies a valid call and the probe's own value.
The Profiles group is extractor infrastructure only.

Equality variants cover representative implementations and targeted wrapper faults, and every
production equality gate keeps its certificate. Baseline is checked against the production proof.
Renamed and EquivalentReduction (xor-to-zero vector leaf, scalar-direct vector primitive,
high-half-first SSE reduction; vector profiles only) are checked by fixture proofs instantiated from
`Tests/Fixtures/Equality/PrimitiveFixtureTemplate.lean.in` and `WideFixtureTemplate.lean.in`; each
states the production contract verbatim, and its `gates.json` template entry names the methods. WrongLane, WrongReduction, WrongReceiver, WrongSnapshot,
WrongSignedEmbedding and WrongPolarity each get a checked refutation and rejection of the
production proof. Helper mutations run at direct `Equals` entries; wrapper-local polarity and
snapshot mutations attach to their own wrappers. Polarity counterexamples compose a checked
child observation through the exact extracted wrapper instead of unfolding its execution again.
The [coverage map](Tests/Fixtures/Equality/README.md) explains the representatives and limits.

Compare variants cover `op<` on scalar, x64-v3 and x64-v4, and `CompareTo(in UInt256)` on scalar.
ComparisonAlternative is proved per profile under `Tests/Fixtures/Compare/ComparisonAlternative/`;
ComparisonLowFirst, ComparisonSigned and ThreeWayAlternative are refuted. The alternative proofs
reuse checked stepping with the complementary order facts required by the compiled branches, at
the default proof limit. ComparisonWrongLane mutates the Vector256-only path, which no .NET 11
profile reaches, so its variants expect an unchanged extraction. ThreeWayAlternative (returns
-7/9) is a refutation because the CompareTo contract is the exact -1/0/1 result; the vector
mutations use `Vector256.LessThan` on sign-flipped lanes and `GetElement` because the extractor
rejects `Vector256.LessThan<long>` and `Vector256.GreaterThan`. Mutations that do not touch the
native x64-v4 `op<` path expect an unchanged extraction there.

Each public gate must retain independent arithmetic and safety contracts,
including initial operands under valid overlap, normal finite return,
caller-byte preservation, and its claimed feature coverage. Re-run the original
mutation/refutation cases before claiming equivalent verification scope.
Further extraction or proof-composition gaps should be reproduced upstream
rather than hidden behind consumer copies of CIL infrastructure.

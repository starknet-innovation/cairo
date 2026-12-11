# Cheaper direct verification in Cairo

The research tracks two acceptance targets.

1. Run the same FIPS 205 SLH-DSA-SHAKE-128s keys and signatures through the
   ordinary account validator for at most one tenth of the measured baseline on
   the fixed signed fixtures. Independently fit the target runtime's validation
   budget for the highest permitted work.
2. Reduce direct Stwo verification of the same frozen proof and public statement.
   Initially compare verifier execution at the same proof parameters and
   serialization. Report full invocation gas and proof transport separately.

## FIPS 205 SHAKE-128s

The archived verifier already builds fixed Keccak lane arrays and uses bounded
integer arithmetic. The three archived signatures consumed 2,099–2,219
Keccak-f[1600] permutations, of which 1,815–1,935 were WOTS+ chain steps.
The pinned Foundry runner measured a marginal 171,707 gas per permutation.
That accounts for roughly 92% of 392.2M–414.5M archived validation gas.
These measurements are for the archived v0.14.2 profile. The reference and
calibration results are in the [signature benchmark follow-up](/tmp/jezero-hash-study.8YIupu/review.md).

[ShakeWork.lean](ShakeWork.lean) checks the WOTS+ bound of 45–510 hashes per
layer and the empty-context, 32-byte-message total bound of 599–3,854
permutations. Under the distinct v0.14.4 Blockifier schedule, the lower bound
gives 104,607,063 gas for 599 permutations and 569 invocations of the Keccak
syscall, before verifier-side work. The model uses 165,137 per permutation and
10,000 per syscall. This is a bound derived from the FIPS workload and the
versioned schedule. Simultaneous attainability across all seven layers
remains open. [FIPS 205](https://csrc.nist.gov/pubs/fips/205/final) ·
[v0.14.4 resources](https://github.com/starkware-libs/sequencer/blob/main/crates/blockifier/resources/blockifier_versioned_constants_0_14_4.json).

**Compile fixed-shape hashing to a checked primitive.** Start with the WOTS+
64-byte input (16-byte public seed, 32-byte address, 16-byte node). Preserve
SHAKE's suffix, padding, byte order, all 24 Keccak-f rounds and the output
truncation. Compare a single permutation operation to a bounded chain operation
that keeps the seed and fixed address words in their checked word layout.
A chain operation still executes and checks every required permutation and
address counter. Keep a portable Cairo implementation and compare both
lowerings with a byte-oriented verifier. Next cover the distinct 80-byte H
input and the multi-block endpoint hashes.

The [existing experimental Keccak AIR](/Users/theodorepender/Coding/cairo-vm-ocaml/bench/pq_single_invoke/README.md:49)
already proved two complete SHAKE-128s signature verifications in a standalone
leaf. Packing its private input saved 159,036 Cairo steps in each matched pair.
The 2,084-permutation sample took 12.7 seconds with byte witnesses and 13.2
seconds with packed witnesses. The round table doubled around the 2,048
boundary. Count AIR trace cells, padding and memory lookup work as well as CPU
steps. Patch the verified operation and meter into Cairo/Sierra, the VM, Stwo,
and Starknet OS/Blockifier before claiming an account-validation gas saving.

At the 10× target, the archived non-permutation costs of about 32–33.5M would
leave just 3,531–3,592 gas per permutation if held fixed. A direct operation
must also reduce dispatch and data movement to make that target less restrictive.
One joint design budget is 13k per checked permutation, including dispatch,
plus 10M outside hashing. That allows about 37.3–38.8M on the archived work
counts and about 60.1M at the modeled maximum. These are engineering budgets
to validate on the target runtime.

Use SHAKE-128s as the first full benchmark. Keep FIPS 205 SHA2-128s as a separate
track with its exact compressed addresses, preseeded state, padding and outputs.
The pinned SHA-256 block charge of 839,995 gas makes checked compression the
corresponding bottleneck for that profile.
[Prior SHA2 and SHAKE workload analysis](/Users/theodorepender/Coding/cairo-vm-ocaml/docs/proposals/starknet-pq-signature-cost.md:47).

## Direct Stwo verification

A retained profile of an atomic fold-3 circuit verifier attributed 764.2M gas
to the execution profile. Temporary stores accounted for 260.8M flat, while
query rows, opening FRI layers, and array serialization accounted for 161.6M,
116.8M and 69.3M cumulative. The cumulative scopes overlap. Making temporary
stores free on that profile alone would yield only 1.52×. The previous atomic
decoder, handoff and fixed-width leaf experiments show why the compiler needs
to target representation across the entire verifier pipeline.
[Profile and measurements](/Users/theodorepender/Coding/cairo-vm-ocaml/docs/proposals/starknet-pq-1000x.md:134).

I ran the vendored Stwo core from [contract commit `e7da47c`](https://github.com/starknet-innovation/stwo-verifier-contract/tree/e7da47cecf34df7916987b57572b29c330c48c72/vendor/stwo-cairo), based on
`starkware-libs/stwo-cairo@2b1fb4ded5496fb2db4e8261cd5ee5ef6b710839`, with and
without its existing `qm31_opcode` feature. Portable, opcode, opcode, portable
runs used Scarb/Cairo 2.22.0 and one Rayon thread on an Apple M4 Max.
The 72 tests passed each time and repeated counters agreed.

| Identical fixture | Portable steps | QM31 opcode steps | Step reduction |
| --- | ---: | ---: | ---: |
| Accumulate row quotients | 4,271 | 941 | 77.97% |
| FRI proof, fold step 3 | 42,998 | 20,742 | 51.76% |
| FRI answers with 1,000 columns | 1,526,880 | 1,220,709 | 20.05% |

The package disables gas metering. The measurements report scoped VM steps
including test setup. Target-runtime gas remains to be measured. The 1,000-column fixture's memory
holes fell from 238,418 to 15,469. The smaller step reduction there is a reason
to measure the whole query pipeline alongside individual algebra operations.
[Paired counters](stwo-receipt.json). Native QM31 is usable in the local prover
path. The Cairo 2.22 audited Starknet list includes Blake and omits QM31, so
deploying the opcode requires the target VM, verifier/prover and admission policy
to support it. [Opcode corelib](https://github.com/starkware-libs/cairo/blob/v2.22.0/corelib/src/qm31.cairo) ·
[Audited libfunc list](https://github.com/starkware-libs/cairo/blob/v2.22.0/crates/cairo-lang-starknet-classes/src/allowed_libfuncs_lists/audited.json).

**Prioritize fixed-width views and bounded field values.** Make it
cheap to validate a packed proof word once, keep canonical M31/QM31
representations across calls and loops, and project fixed-width windows of
immutable proof memory without rebuilding arrays. Specialize the PCS row
evaluator and FRI fold to the pinned AIR layout and fold step, hoist layer
invariants, and measure elimination of intermediate arrays and stores. Keep
the code-size cap and the hash input encoding visible in every comparison.
Add a real native multiply-add only if there is measurable headroom after
using packed values and the current opcode. The existing opcode-mode
`fused_mul_add` helper still expresses a multiply and an add.
[PCS verifier](https://github.com/starkware-libs/proving/blob/main/stwo_cairo_verifier/crates/verifier_core/src/pcs/verifier.cairo) ·
[FRI verifier](https://github.com/starkware-libs/proving/blob/main/stwo_cairo_verifier/crates/verifier_core/src/fri.cairo) ·
[QM31 lowering in the verifier](https://github.com/starkware-libs/proving/blob/main/stwo_cairo_verifier/crates/verifier_core/src/fields/qm31/opcode.cairo).

**Transport has its own floor.** The published same-proof atomic receipt is
715,116,927 L2 gas on local Sierra-metered v0.14.4. Its 7,947 calldata and
signature felts account for 40,688,640 L2 gas at the archived 5,120 gas/felt.
At fixed transport, a 10× total-gas goal leaves just 30.82M for everything
else. That would require about 21.9× on the non-transport portion.
A target below the transport floor requires a different encoding, a smaller
proof, or different transport accounting. Changes to the channel, FRI or
proof shape require their own soundness and prover benchmarks.
[Atomic same-proof receipt](https://github.com/starknet-innovation/stwo-verifier-contract/blob/perf/atomic-stwo-settlement/docs/ATOMIC.md#replay).

## First compiler experiments

| Experiment | Ownership | Acceptance evidence |
| --- | --- | --- |
| Canonical bounded field and word views across loops | Corelib, lowering and Sierra-to-CASM in `starkware-libs/cairo` | Identical outputs and rejection behavior, fewer checked casts, copies and CASM steps on a WOTS chain and a PCS query row |
| Checked fixed-shape SHAKE | Cairo/corelib and Sierra, VM, Stwo AIR, Starknet OS/Blockifier | Scalar-equivalent outputs, rejection of bad permutation and chain witnesses, end-to-end signature validity, highest-work validation budget and real incremental proving cost |
| Fixed-layout PCS/FRI and native field lowering | Cairo compiler and `starkware-libs/proving` verifier core; target-runtime integration for QM31 | Same proof, FRI challenges, query order, roots and fact digest. Independently reject noncanonical field words, changed Merkle/FRI openings and truncations. Measure steps, field/hash ops, trace cells, gas, class size and proof transport at each boundary |

Recheck the arithmetic bound with `lean research/direct-verification/ShakeWork.lean`.
Reproduce the paired run with `python3 -B research/direct-verification/measure-stwo.py
/path/to/stwo-verifier-contract/vendor/stwo-cairo`, using the vendored workspace
and Scarb 2.22.0. The receipt records a digest of the exact source workspace.

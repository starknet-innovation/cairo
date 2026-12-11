# Cairo crypto arithmetic experiment

The compiler candidate is `80fb71bc1eea51bac9332d23b4740b8ba6389fa9`, built from
upstream `5972a12ede7ef3e197da187f10c5ff20ca47278b`. The measurements used
`cairo-test 2.22.0`, one Rayon thread, and an Apple M4 Max on arm64 macOS 15.3.1.

## Changes and assurance

- `core::num::traits::Join` packs two equal-width unsigned words with bounded
  multiplication and addition and a lossless upcast. Its result width is checked
  by Sierra specialization. It needs no new Sierra operation.
- The compiler specializes `bounded_int_div_rem` when the divisor type has
  exactly one positive value and the existing small-divisor algorithm applies.
  The new CASM uses an immediate divisor and the range checks
  `r < 2^128`, `r + (2^128 - d) < 2^128`, and `q < 2^128`.
  It still checks `a = q * d + r` in the field. The libfunc's CASM uses
  six steps and three range checks.
- [Arithmetic.lean](Arithmetic.lean) proves soundness and completeness for
  those division constraints over the Cairo prime, with unconstrained hint
  outputs. It also proves that word packing fits the destination and splitting
  recovers both inputs. The proof models the arithmetic. The emitted CASM is
  checked separately by the compiler snapshot, corelib differential tests, and
  the benchmark workloads.

## Results

### SHRINCS Golf BLAKE2s account validation

Jezero `43eb5c4cdb424fe5ca18fadb52bfabe0d2b13aeb`. Both runners used the same
corelib. The baseline verifier kept its original source implementation. The
typed verifier used `Join` and bounded results for constant division on a
temporary copy of the contract. All 20 tests ran in every configuration,
including the reference Invoke, alternate signed messages, and rejection of
changed signatures, keys, messages, and a signature from the other oracle.

| Compiler and source | Cairo test gas | Steps | Range checks | Memory holes |
|---|---:|---:|---:|---:|
| Upstream, original source | 61,744,950 | 462,057 | 82,814 | 16,443 |
| Upstream, typed source | 56,345,410 | 422,445 | 68,390 | 12,561 |
| Candidate, typed source | 54,784,430 | 406,891 | 68,390 | 12,003 |
| Candidate, original source | 61,744,950 | 462,057 | 82,814 | 16,443 |

Total reduction was 11.27% test gas and 11.94% steps. Holding the typed source
fixed, the compiler change saved 2.77% test gas and 3.68% steps.
[Full receipt](shrincs-m4-max.json).

### Falcon-512 transform stage

One 256-butterfly stage with the same root order as Jezero and deterministic
synthetic input coefficients. Every output is checked against independently
computed integer modular arithmetic. The counters include the test inputs,
loop, and output assertions.

| Compiler and modulo operation | Cairo test gas | Steps | Range checks |
|---|---:|---:|---:|
| Upstream, generic `% 12289` | 2,224,380 | 20,228 | 2,804 |
| Upstream, typed divisor | 2,129,660 | 19,460 | 2,548 |
| Candidate, typed divisor | 2,078,460 | 18,948 | 2,548 |
| Candidate, generic `% 12289` | 2,224,380 | 20,228 | 2,804 |

Total reduction was 6.56% test gas and 6.33% steps. Holding the typed source
fixed, the compiler change saved exactly two steps and 200 test gas per
butterfly. [Full receipt](falcon-stage-m4-max.json).

The measurements cover the standalone Cairo runner. Admission, validation
gas, and Stwo proving cost on the target network are separate measurements.
This experiment leaves whole-loop range inference as future compiler work.

## Reproduction

Build and save the baseline binary before applying the candidate commit.
Copy it next to the candidate binary so both pick up the same corelib source.

```sh
cargo build --locked -p cairo-test
cp target/debug/cairo-test target/debug/cairo-test-before
# Apply the candidate commit and rebuild in the same checkout.
cargo build --locked -p cairo-test

lean research/cairo-crypto-costs/Arithmetic.lean
cargo test --locked -p cairo-lang-sierra -p cairo-lang-sierra-ap-change \
  -p cairo-lang-sierra-gas -p cairo-lang-sierra-to-casm --lib
cargo test --locked -p tests --test e2e_test
target/debug/cairo-test corelib

python3 -B research/cairo-crypto-costs/measure.py ../starknet-zig \
  target/debug/cairo-test-before target/debug/cairo-test
python3 -B research/cairo-crypto-costs/falcon_stage.py \
  target/debug/cairo-test-before target/debug/cairo-test
```

Both benchmarks repeat their configurations in reverse order and require the
resource counts to agree across runs.

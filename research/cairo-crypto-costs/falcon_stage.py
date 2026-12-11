#!/usr/bin/env python3
"""Measure the 256 butterflies of one Falcon-512 NTT stage in isolation."""

import argparse
import json
import os
from pathlib import Path
import random
import subprocess
import tempfile
from measure import TEST

Q = 12289

CAIRO = """
use core::num::traits::WideMul;
#[feature("bounded-int-utils")]
use core::internal::bounded_int::{BoundedInt, DivRemHelper, UnitInt, div_rem, upcast};

trait Reduction {
    fn mul_mod(left: u16, right: u16) -> u16;
}

impl Generic of Reduction {
    #[inline(always)]
    fn mul_mod(left: u16, right: u16) -> u16 {
        let product: u32 = left.wide_mul(right);
        (product % 12289).try_into().unwrap()
    }
}

impl DivRemByQ of DivRemHelper<u32, UnitInt<12289>> {
    type DivT = BoundedInt<0, QUOTIENT_MAX>;
    type RemT = BoundedInt<0, 12288>;
}

impl Typed of Reduction {
    #[inline(always)]
    fn mul_mod(left: u16, right: u16) -> u16 {
        let product: u32 = left.wide_mul(right);
        let (_, reduced) = div_rem::<u32, UnitInt<12289>>(product, 12289);
        upcast(reduced)
    }
}

fn stage<impl R: Reduction>() {
    let inputs: Array<(u16, u16, u16, u16, u16)> = array![INPUTS];
    for (even, odd, twiddle, plus, minus) in inputs {
        let product = R::mul_mod(odd, twiddle);
        let sum = even + product;
        let difference = even + 12289 - product;
        assert_eq!(if sum >= 12289 { sum - 12289 } else { sum }, plus);
        assert_eq!(if difference >= 12289 { difference - 12289 } else { difference }, minus);
    };
}

#[test]
fn generic_modulus_stage() {
    stage::<Generic>();
}

#[test]
fn singleton_modulus_stage() {
    stage::<Typed>();
}
"""


def data():
    # Reconstruct the final stage's twiddles from Jezero's evaluateAtRoots ordering.
    smaller_square_root = {value * value % Q: value for value in range(1, Q // 2 + 1)}
    roots = [1479, Q - 1479]
    while len(roots) < 256:
        roots = [child for root in roots for child in (
            smaller_square_root[root], Q - smaller_square_root[root],
        )]
    rng = random.Random(0)
    cases = []
    for index, root in enumerate(roots):
        even, odd = [(0, 0), (0, Q - 1), (Q - 1, 0), (Q - 1, Q - 1)][index] if index < 4 else (
            rng.randrange(Q), rng.randrange(Q),
        )
        twiddle = smaller_square_root[root]
        cases.append((even, odd, twiddle, (even + odd * twiddle) % Q, (even - odd * twiddle) % Q))
    return cases


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    cases = data()
    source = CAIRO.replace("QUOTIENT_MAX", str((2**32 - 1) // Q))
    source = source.replace("INPUTS", "\n" + ",\n".join(f"        {case}" for case in cases))
    samples = []
    with tempfile.TemporaryDirectory(prefix="cairo-falcon-stage-") as scratch:
        path = Path(scratch) / "falcon_stage.cairo"
        path.write_text(source)
        pair = [("upstream", args.baseline.resolve()), ("candidate", args.candidate.resolve())]
        for name, binary in [*pair, *reversed(pair)]:
            output = subprocess.check_output(
                [binary, "--single-file", path, "--print-resource-usage"],
                env={**os.environ, "RAYON_NUM_THREADS": "1"}, text=True, timeout=120,
            )
            counters = TEST.findall(output)
            if "2 passed; 0 failed" not in output or len(counters) != 2:
                raise ValueError(output)
            tests = {
                test: {
                    "test_gas": int(gas), "steps": int(steps), "memory_holes": int(holes),
                    "builtins": json.loads("{" + (builtins or "") + "}"),
                }
                for test, gas, steps, holes, builtins, _ in counters
            }
            samples.append({"compiler": name, "tests": tests})
    if samples[:2] != list(reversed(samples[2:])):
        raise ValueError("resource counts changed between repeated runs")
    result = json.dumps({"butterflies": len(cases), "modulus": Q, "samples": samples}, indent=2) + "\n"
    if args.output:
        args.output.write_text(result)
    else:
        print(result)


if __name__ == "__main__":
    main()

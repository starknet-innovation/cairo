#!/usr/bin/env python3
"""Run the same Jezero SHRINCS vectors on two builds of cairo-test."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import tempfile


FEATURES = {"blake2s", "reference_vectors"}
FEATURE = re.compile(r'^\s*#\[cfg\((?:(not)\()?feature: "([^"]+)"\)?\)\]\s*$')
SMOKE = "validate_blake2s_invoke_with_the_reference_signature"
TEST = re.compile(
    r"^test [^\n]*::(\w+) \.\.\. ok \(gas usage est\.: (\d+)\)\n"
    r"    steps: (\d+)\n    memory holes: (\d+)"
    r"(?:\n    builtins: \((.*)\))?(?:\n    syscalls: \((.*)\))?$",
    re.MULTILINE,
)


def enable_features(cairo_source):
    """Select Scarb's feature-gated declarations for the standalone runner."""
    include = True
    declarations = []
    for line in cairo_source.splitlines(keepends=True):
        feature = FEATURE.fullmatch(line)
        if feature:
            negated, name = feature.groups()
            include &= (name in FEATURES) != bool(negated)
        elif line.lstrip().startswith("#[") or not line.strip():
            if include:
                declarations.append(line)
        elif include:
            declarations.append(line)
        else:
            # Jezero gates single-line declarations. Fail closed if that changes.
            if not line.rstrip().endswith(";"):
                raise ValueError(f"unexpected feature-gated declaration: {line!r}")
            while declarations and declarations[-1].lstrip().startswith("#[cfg(test)]"):
                declarations.pop()
            include = True
    return "".join(declarations)


def replace_once(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f"expected one instance of {old!r}")
    return source.replace(old, new)


def specialize_blake(source):
    source = replace_once(
        source, "use core::num::traits::DivRem;",
        """use core::num::traits::Join;
#[feature("bounded-int-utils")]
use core::internal::bounded_int::{BoundedInt, DivRemHelper, UnitInt, div_rem, upcast};""",
    )
    lines = []
    for name, bits, divisor in [
        ("Split64", 64, 2**32),
        ("Remainder135", 64, 135),
        ("Remainder143", 64, 143),
        ("Split8", 8, 128),
        ("Split32", 32, 2**25),
    ]:
        lines.extend([
            f"impl {name} of DivRemHelper<u{bits}, UnitInt<{divisor}>> {{",
            f"    type DivT = BoundedInt<0, {(2**bits - 1) // divisor}>;",
            f"    type RemT = BoundedInt<0, {divisor - 1}>;",
            "}",
        ])
    source = source.replace("fn to_blake_words", "\n".join(lines) + "\n\nfn to_blake_words", 1)
    source = replace_once(
        source,
        "let (high, low) = DivRem::div_rem(word, 0x100000000);\n"
        "    (low.try_into().unwrap(), high.try_into().unwrap())",
        "let (high, low) = div_rem::<u64, UnitInt<0x100000000>>(word, 0x100000000);\n"
        "    (upcast(low), upcast(high))",
    )
    source = replace_once(
        source,
        """    let b: u128 = b.into();
    let c: u128 = c.into();
    let d: u128 = d.into();
    a.into() + b * 0x100000000 + c * WORD_BASE + d * 0x1000000000000000000000000""",
        "    Join::join(Join::join(d, c), Join::join(b, a))",
    )
    source = replace_once(source, "use super::{WORD_BASE, words};", "use super::words;")
    return replace_once(
        source,
        """    let w2: u64 = (Into::<u32, felt252>::into(e) + Into::<u32, felt252>::into(f) * 0x100000000)
        .try_into()
        .unwrap();
    let residue: u64 = if special {
        w2 % 143
    } else {
        w2 % 135
    };
    let (high, coefficient) = DivRem::div_rem(residue, 128);
    let d: felt252 = (d % 0x2000000).into();
    let d: u32 = (d + Into::<u64, felt252>::into(coefficient) * 0x2000000).try_into().unwrap();
    ChainState { a, b, c, d, high: high.try_into().unwrap() }""",
        """    let w2: u64 = Join::join(f, e);
    let residue: u8 = if special {
        upcast(div_rem::<u64, UnitInt<143>>(w2, 143).1)
    } else {
        upcast(div_rem::<u64, UnitInt<135>>(w2, 135).1)
    };
    let (high, coefficient) = div_rem::<u8, UnitInt<128>>(residue, 128);
    let (_, low_d) = div_rem::<u32, UnitInt<0x2000000>>(d, 0x2000000);
    let d: felt252 = upcast(low_d);
    let coefficient: felt252 = upcast(coefficient);
    let d: u32 = (d + coefficient * 0x2000000).try_into().unwrap();
    ChainState { a, b, c, d, high: upcast(high) }""",
    )


def materialize(repo, path, specialized):
    shutil.copytree(repo / "contracts/shrincs_golf/src", path / "src")
    for module in (path / "src").rglob("*.cairo"):
        original = module.read_text()
        selected = enable_features(original)
        if specialized and module.relative_to(path).as_posix() == "src/hash/blake2s.cairo":
            selected = specialize_blake(selected)
        module.write_text(selected)
    (path / "cairo_project.toml").write_text(
        '[crate_roots]\nsdk_shrincs_golf = "src"\n[config.global]\nedition = "2024_07"\n'
    )


def run(binary, project, smoke_only):
    command = [str(binary), str(project), "--starknet", "--print-resource-usage"]
    if smoke_only:
        command += ["--filter", SMOKE]
    result = subprocess.run(
        command, env={**os.environ, "RAYON_NUM_THREADS": "1"}, text=True, timeout=180,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    output = result.stdout
    if result.returncode:
        raise RuntimeError(output)
    rows = [
        {
            "test": name, "test_gas": int(gas), "steps": int(steps),
            "memory_holes": int(holes), "builtins": json.loads("{" + (builtins or "") + "}"),
            "syscalls": json.loads("{" + (syscalls or "") + "}"),
        }
        for name, gas, steps, holes, builtins, syscalls in TEST.findall(output)
    ]
    summary = re.search(r"^test result: ok\. (\d+) passed; 0 failed;", output, re.MULTILINE)
    if (
        summary is None or len(rows) != int(summary[1]) or (smoke_only and len(rows) != 1)
        or not any(row["test"] == SMOKE for row in rows)
    ):
        raise ValueError(output)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("jezero", type=Path)
    parser.add_argument("baseline", type=Path, help="cairo-test built before modifying the compiler")
    parser.add_argument("candidate", type=Path, help="cairo-test built after modifying the compiler")
    parser.add_argument("--smoke", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    jezero = args.jezero.resolve()
    commit = subprocess.check_output(["git", "-C", jezero, "rev-parse", "HEAD"], text=True).strip()
    status = subprocess.check_output(
        ["git", "-C", jezero, "status", "--porcelain", "--", "contracts/shrincs_golf", "vectors/shrincs-golf"],
        text=True,
    )
    if status:
        parser.error("benchmark inputs must be clean")
    samples = []
    with tempfile.TemporaryDirectory(prefix="cairo-crypto-costs-") as tmp:
        original, specialized = Path(tmp) / "original", Path(tmp) / "specialized"
        materialize(jezero, original, False)
        materialize(jezero, specialized, True)
        before, after = args.baseline.resolve(), args.candidate.resolve()
        pair = [
            ("upstream_original", before, original),
            ("upstream_typed", before, specialized),
            ("candidate_typed", after, specialized),
            ("candidate_original", after, original),
        ]
        for configuration, binary, project in [*pair, *reversed(pair)]:
            print(f"Measuring {configuration}", flush=True)
            rows = run(binary, project, args.smoke)
            samples.append({"configuration": configuration, "tests": rows})
        if samples[:4] != list(reversed(samples[4:])):
            raise SystemExit("resource counts changed between repeated runs")
    cpu = (
        subprocess.check_output(["sysctl", "-n", "machdep.cpu.brand_string"], text=True).strip()
        if platform.system() == "Darwin" else platform.processor()
    )
    result = {
        "jezero_commit": commit,
        "reference_fixtures": {
            path.name: hashlib.sha256(path.read_bytes()).hexdigest()
            for path in sorted((jezero / "vectors/shrincs-golf").glob("*.json"))
        },
        "host": {"cpu": cpu, "os": platform.platform(), "arch": platform.machine()},
        "cairo_test": subprocess.check_output([args.candidate.resolve(), "--version"], text=True).strip(),
        "samples": samples,
    }
    receipt = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(receipt)
    else:
        print(receipt)


if __name__ == "__main__":
    main()

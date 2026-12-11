#!/usr/bin/env python3
"""Compare Stwo's portable and native QM31 paths on identical fixtures."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import tempfile


TEST = re.compile(
    r"^test ([^\s]+) \.\.\. ok[^\n]*\n\s+steps: (\d+)"
    r"\n\s+memory holes: (\d+)(?:\n\s+builtins: \(([^\n]*)\))?",
    re.MULTILINE,
)
SUMMARY = re.compile(r"test result: ok\. (\d+) passed; 0 failed; 0 ignored; 0 filtered out;")
SELECTED = (
    "valid_proof_passes_verification",
    "valid_proof_with_fold_step_2_passes_verification",
    "valid_proof_with_fold_step_3_passes_verification",
    "test_accumulate_row_quotients",
    "test_fri_answers_with_1000_columns",
)


def parse(output):
    summary = SUMMARY.search(output)
    counters = {
        name: {
            "steps": int(steps), "memory_holes": int(holes),
            "builtins": json.loads("{" + builtins + "}") if builtins else {},
        }
        for name, steps, holes, builtins in TEST.findall(output)
    }
    if not summary or len(counters) != int(summary[1]):
        raise ValueError("Expected resource counters for every passing test")
    return counters


def source_digest(root):
    digest = hashlib.sha256()
    sources = (
        path for path in (root / "crates").rglob("*")
        if path.is_file() and path.suffix in (".cairo", ".toml")
    )
    for path in sorted([*sources, root / "Scarb.toml", root / "Scarb.lock"]):
        digest.update(path.relative_to(root).as_posix().encode() + b"\0")
        digest.update(hashlib.sha256(path.read_bytes()).digest())
    return digest.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="vendored stwo-cairo Cairo workspace")
    parser.add_argument("--logs", type=Path, help="read an existing four-run receipt")
    args = parser.parse_args()
    root = args.source.resolve()
    results = []
    with tempfile.TemporaryDirectory(prefix="stwo-field-pair-") as directory:
        for mode, round in (("portable", 1), ("qm31", 1), ("qm31", 2), ("portable", 2)):
            if args.logs:
                output = (args.logs / f"stwo-{mode}-{round}.log").read_text()
            else:
                command = [
                    "scarb", "--offline", "--target-dir", str(Path(directory) / mode),
                    "test", "-p", "stwo_verifier_core",
                ]
                if mode == "qm31":
                    command += ["--features", "qm31_opcode"]
                command.append("--print-resource-usage")
                result = subprocess.run(
                    command, cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                    text=True, env={**os.environ, "RAYON_NUM_THREADS": "1"}, timeout=180,
                )
                if result.returncode:
                    raise RuntimeError(result.stdout)
                output = result.stdout
            results.append(parse(output))
    portable, native = results[:2]
    if results != [portable, native, native, portable] or portable.keys() != native.keys():
        raise ValueError("The repeats or test sets did not match")
    machine = (
        subprocess.check_output(["sysctl", "-n", "machdep.cpu.brand_string"], text=True).strip()
        if platform.system() == "Darwin" else platform.processor()
    )
    rows = [
        {"test": name, "portable": portable[name], "qm31_opcode": native[name]}
        for name in sorted(portable)
        if name.rsplit("::", 1)[-1] in SELECTED
    ]
    if len(rows) != len(SELECTED):
        raise ValueError("Missing selected fixtures")
    print(json.dumps({
        "machine": machine, "os": platform.platform(),
        "toolchain": subprocess.check_output(["scarb", "--version"], text=True).splitlines(),
        "gas_metering": "disabled",
        "source_sha256": source_digest(root),
        "order": ["portable", "qm31_opcode", "qm31_opcode", "portable"],
        "tests_passed_per_run": len(portable),
        "selected_results": rows,
    }, indent=2))


if __name__ == "__main__":
    main()

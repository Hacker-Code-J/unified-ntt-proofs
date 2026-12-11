#!/usr/bin/env python3
"""Check a published EasyCrypt proof closure using its original local theories."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PROOFS = ROOT / "proofs"
ROOTS = {
    "haetae": ("HAETAEProduct",),
    "mlkem": ("MLKEMProduct",),
    "ntru768": ("NTRUProduct",),
    "ntru864": ("H2UTotal",),
    "ntru1152": ("H3UTotal",),
    "mldsa": ("MLDSAInversePolynomialCorrectness", "SourceRefinement_MLDSA"),
}
# These inherited support theories retain the original default prover portfolio.
PORTFOLIO = {
    "haetae": {"Montgomery", "Fq", "HAETAEPolynomialCorrectness"},
    "mlkem": {"Montgomery", "MLKEMLayer", "MLKEMQuadraticCorrectness"},
    "ntru768": {"Montgomery"},
    "ntru864": {"Montgomery"},
    "ntru1152": {"Montgomery"},
    "mldsa": {
        "BArray1024",
        "MLDSARefTarget",
        "Montgomery",
        "MLDSAArithmetic",
        "PolynomialBlock",
        "Radix2BufferContract",
        "MLDSALayerView",
        "MLDSALayerSource",
        "MLDSALayer",
        "MLDSAFullSource",
        "MLDSAFullView",
        "MLDSAEvaluationPoints",
        *(f"MLDSAFullInstances{i}" for i in range(8)),
        *(f"MLDSARootWindows{i}" for i in range(8)),
    },
}
EOF_LEMMA = "\nlemma public_replay_eof : true.\nproof. by trivial. qed.\n"


def load_closure(target):
    manifest = PROOFS / target / "closure.sha256"
    files = {}
    for line in manifest.read_text().splitlines():
        expected, relative = line.split("  ", 1)
        path = ROOT / relative
        if not path.is_file():
            raise ValueError(
                f"missing {relative} (see the preparation instructions for {target})"
            )
        if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
            raise ValueError(f"SHA-256 mismatch for {relative}")
        key = path.stem.lower()
        if key in files:
            raise ValueError(f"duplicate theory {path.name} in {manifest.name}")
        files[key] = path
    for root in ROOTS[target]:
        if root.lower() not in files:
            raise ValueError(f"missing root {root} in {manifest.name}")
    return files


def compile_main(source, ctx, ec, target):
    main_dir = ctx.parent / "mains" / source.stem
    main_dir.mkdir(parents=True)
    main = main_dir / source.name
    main.write_bytes(source.read_bytes() + EOF_LEMMA.encode())
    portfolio = source.stem in PORTFOLIO.get(target, ())
    provers = ["-timeout", "10"] if portfolio else ["-p", "Z3", "-timeout", "5"]
    includes = ["-I", str(ctx)]
    if target.startswith("ntru"):
        includes += ["-I", f"Jasmin:{PROOFS / 'common' / 'compat'}"]
    cmd = [
        ec,
        "compile",
        "-no-eco",
        "-script",
        "-pragmas",
        "Proofs:check",
        "-max-provers",
        "1",
        *provers,
        *includes,
        str(main),
    ]
    result = subprocess.run(
        cmd, cwd=main_dir, stdout=subprocess.PIPE, stderr=subprocess.STDOUT
    )
    if result.returncode:
        diagnostic = result.stdout.decode(errors="replace").splitlines()
        diagnostic = [line for line in diagnostic if not re.match(r"^P \d+ ", line)]
        raise ValueError(
            f"{source.name} failed (exit {result.returncode})\n"
            + "\n".join(diagnostic[-20:])
        )
    print(f"PASS {source.name}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=ROOTS)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--check-inputs", action="store_true", help="verify the closure hashes only"
    )
    mode.add_argument(
        "--endpoint-only",
        action="store_true",
        help="check only the named endpoint(s) as mains",
    )
    parser.add_argument(
        "-j",
        "--jobs",
        type=int,
        default=1,
        help="number of concurrent EasyCrypt processes",
    )
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    files = load_closure(args.target)
    print(f"Verified {len(files)} input hashes for {args.target}.", flush=True)
    if args.check_inputs:
        return
    ec = shutil.which("easycrypt")
    if ec is None:
        raise ValueError("easycrypt is missing from PATH")
    with tempfile.TemporaryDirectory(prefix="ntt-replay-") as tmp:
        ctx = Path(tmp) / "context"
        ctx.mkdir()
        for path in files.values():
            shutil.copyfile(path, ctx / path.name)
        sources = files.values()
        if args.endpoint_only:
            sources = [files[name.lower()] for name in ROOTS[args.target]]
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            jobs = [
                pool.submit(compile_main, path, ctx, ec, args.target)
                for path in sources
            ]
            for job in jobs:
                job.result()
    print(f"Checked {len(jobs)} EasyCrypt main(s) for {args.target}.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as error:
        sys.exit(str(error))

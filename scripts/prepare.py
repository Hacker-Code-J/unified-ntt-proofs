#!/usr/bin/env python3
"""Prepare pinned external EasyCrypt dependencies for the selected proof targets."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parents[1]
PROOFS = ROOT / "proofs"
CACHE = ROOT / ".cache/upstream"
UPSTREAM = json.loads(Path(__file__).with_name("upstream.json").read_text())
TARGETS = (
    "mldsa",
    "haetae",
    "mlkem",
    "ntru768",
    "ntru864",
    "ntru1152",
)
MODELS = {
    "MLKEMRefTarget": (
        "90efeebf7b04431f5784b7723c1ee1fb1a04e795f02b1788c57be373c9f00e85",
        "mlkem_ref_ntt.jazz",
        [
            "mlkem_ref_ntt",
            "mlkem_ref_fqmul",
            "mlkem_ref_barrett",
            "mlkem_ref_poly_reduce",
        ],
    ),
    "R2Target": (
        "d2fa0e698b0a2f1d84739d0e90b01957765056c2bf2a1617a8739a34d723d1d3",
        "r2_mlkem.jazz",
        ["r2_ntt", "r2_invntt", "r2_basemul"],
    ),
}


def require_digest(data, expected, name):
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError(f"SHA-256 mismatch for {name}")
    return data


def store_bytes(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as out:
        try:
            out.write(data)
            out.close()
            os.replace(out.name, path)
        finally:
            Path(out.name).unlink(missing_ok=True)


def upstream_bytes(source, relative):
    pin = UPSTREAM[source]
    digest = pin["files"][relative]
    cached = CACHE / digest
    if cached.exists():
        data = cached.read_bytes()
        if hashlib.sha256(data).hexdigest() == digest:
            return data
    base = f"https://raw.githubusercontent.com/{pin['repository']}/{pin['commit']}"
    url = f"{base}/{relative}"
    print(f"Downloading {source}/{relative}", flush=True)
    with urlopen(url, timeout=60) as response:
        data = require_digest(response.read(), digest, relative)
    store_bytes(cached, data)
    return data


def prepare_mlkem(work):
    mlkem = PROOFS / "mlkem"
    for relative in UPSTREAM["formosa"]["files"]:
        if relative.startswith("code/"):
            path = work / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(upstream_bytes("formosa", relative))

    prepared = {}
    for name, (digest, wrapper, exports) in MODELS.items():
        model = work / f"{name}.ec"
        command = [
            "jasmin2ec",
            "--array-model=barray",
            "--arch=x86-64",
            "--cc=linux",
            f"--output-array={work}",
            "-o",
            str(model),
            "-I",
            f"MLKEM={work}",
            "-I",
            f"Keccak={mlkem / 'third_party/formosa-keccak/src/amd64'}",
        ]
        for export in exports:
            command.extend(("-f", export))
        subprocess.run([*command, str(mlkem / "wrappers" / wrapper)], check=True)
        prepared[mlkem / "models" / model.name] = require_digest(
            model.read_bytes(), digest, name
        )
    return prepared


def prepare(args):
    targets = set(TARGETS if "all" in args.targets else args.targets)
    prepared = {}
    if targets.intersection({"haetae", "mldsa", "mlkem"}):
        relative = "haetae-easycrypt/theories/ntt/Montgomery.ec"
        prepared[PROOFS / "haetae/models/Montgomery.ec"] = upstream_bytes(
            "haetae", relative
        )
    if targets.intersection({"ntru768", "ntru864", "ntru1152"}):
        for relative in UPSTREAM["formosa"]["files"]:
            if relative.startswith("proof/eclib/"):
                path = PROOFS / "ntru768/m11/support" / Path(relative).name
                prepared[path] = upstream_bytes("formosa", relative)
    if "mlkem" in targets:
        with tempfile.TemporaryDirectory(prefix="mlkem-extraction-") as work:
            prepared.update(prepare_mlkem(Path(work)))

    for path, data in prepared.items():
        if not path.exists() or path.read_bytes() != data:
            store_bytes(path, data)
        print(f"Verified {path.relative_to(ROOT)}")
    if not prepared:
        print("The selected targets have all required inputs in the repository.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("targets", nargs="+", choices=(*TARGETS, "all"))
    args = parser.parse_args()
    try:
        prepare(args)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"Preparation failed: {error}")


if __name__ == "__main__":
    main()

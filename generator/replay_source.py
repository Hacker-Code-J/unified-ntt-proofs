#!/usr/bin/env python3
"""Check freshly generated forward source certificates for one scalar profile."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "scripts"))
from replay import compile_main, load_closure  # noqa: E402

TARGETS = {"HAETAE": "haetae", "MLDSA": "mldsa", "MLKEM": "mlkem", "NTRU768": "ntru768"}


def check_source(profile):
    target = TARGETS[profile]
    checker = shutil.which("easycrypt")
    if checker is None:
        raise ValueError("easycrypt is missing from PATH")

    files = {path.name: path for path in load_closure(target).values()}
    support = HERE / "manifests/forward-support.sha256"
    for line in support.read_text().splitlines():
        digest, name = line.split("  ", 1)
        path = HERE / "theories" / name
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"SHA-256 mismatch for {name}")
        files[name] = path

    mains = []
    phases = {"split-tree": "SplitTree", "source-composition": "SourceComposition",
              "source-refinement": "SourceRefinement"}
    for phase, prefix in phases.items():
        manifest = json.loads((HERE / "manifests" / (phase + ".json")).read_text())
        for name in manifest["main_inventory"]:
            if not name.startswith(prefix + "_" + profile):
                continue
            path = HERE / "generated" / phase / name
            if not path.is_file():
                raise ValueError(f"missing {path.name}; run the three generators first")
            digest = hashlib.sha256(path.read_bytes()).hexdigest()
            if digest != manifest["generated_sha256"][name]:
                raise ValueError(f"generated SHA-256 mismatch for {name}")
            files[name] = path
            if phase != "split-tree":
                mains.append(path)

    with tempfile.TemporaryDirectory(prefix="ntt-forward-") as work:
        context = Path(work) / "context"
        context.mkdir()
        for name, path in files.items():
            shutil.copyfile(path, context / name)
        for main in mains:
            compile_main(main, context, checker, target)
    print(f"Checked {len(mains)} source proof files for {profile}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profile", choices=TARGETS)
    args = parser.parse_args()
    try:
        check_source(args.profile)
    except (OSError, ValueError) as exc:
        sys.exit(str(exc))

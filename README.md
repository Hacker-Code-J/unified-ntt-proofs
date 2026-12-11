# Unified NTT proofs

This repository contains the scalar reference-implementation experiments from `ntt-proof-lab` and their standalone replay tools. The study asks which polynomial specifications and proofs can be reused across NTT variants when the ring, radix schedule or leaf degree changes. A split-tree profile drives the certificate generator. Each implementation proof connects those certificates to a specific procedure in an extracted Jasmin model.

The forward generator comes from the lab's split-tree, source-composition and source-refinement experiments (M12–M14). M19 supplies the ML-DSA inverse result. M20 applies a frozen common core to HAETAE, ML-KEM-768 and NTRU+768 products. M21 and M22 test reuse on NTRU+864 and NTRU+1152. The lab records the new algebra, generated proof files and handwritten adapters needed for each product. [Generator](generator/README.md) · [Study results](results/README.md)

## Generate and test the certificates

From the repository root, run the following with Python 3.10 or later. The generator uses the Python standard library.

```sh
python3 -m unittest discover -s generator
(cd generator && python3 generate_split_tree.py)
```

The second command writes 64 EasyCrypt files for HAETAE, ML-DSA, ML-KEM and NTRU+768 under `generator/generated/split-tree/`. The generator guide also covers the source-composition and refinement proofs, output manifests and a degree-54 example with cubic leaves. [Generator guide](generator/README.md)

## Proof targets

| Target | Implementation and theorem | Proof files and inputs |
| --- | --- | --- |
| HAETAE | Negacyclic product modulo 64513 with one operand already in the NTT domain, as in the HAETAE caller. | [HAETAE](proofs/haetae/README.md) |
| ML-KEM-768 | Two scalar forward transforms, quadratic base multiplication and inverse transform recover the negacyclic product modulo 3329. | [ML-KEM scalar](proofs/mlkem/README.md) |
| ML-DSA | Scalar forward transform and Montgomery-scaled inverse over 256 coefficients modulo 8380417. | [ML-DSA](proofs/mldsa/README.md) |
| NTRU+768 | Product over the scalar Jasmin exports modulo 3457 and `X^768 − X^384 + 1`, with quartic leaves. | [NTRU+768](proofs/ntru768/README.md) |
| NTRU+864 | Product of the scalar Jasmin research translation of the reference C code, with cubic leaves. | [NTRU+864](proofs/ntru864/README.md) |
| NTRU+1152 | Product of the scalar Jasmin research translation of the reference C code, with quartic leaves. | [NTRU+1152](proofs/ntru1152/README.md) |

The target guides give the exact input bounds, exported procedures and theorem names. For NTRU+864 and NTRU+1152 the formal statements apply to the translated procedures. The study compared the scalar kernels with pinned C implementations. For ML-KEM-768, every tested result agreed modulo 3329 even when the signed words differed. [C sources and recorded comparisons](results/README.md#reference-c-comparisons)

## Replay a proof

The study used EasyCrypt 2026.10, Jasmin 2026.09.0, Why3 1.8.2 and Z3 4.12.6 registered with Why3. Install the Jasmin EasyCrypt library and configure Why3 for EasyCrypt. `easycrypt config` should show the `Jasmin` load path and the Z3 prover. Some inherited arithmetic proofs use the configured prover portfolio, which included Alt-Ergo 2.6.0, CVC4 1.8 and CVC5 1.2.1.

```sh
python3 scripts/prepare.py ntru864
python3 scripts/replay.py ntru864 --check-inputs
python3 scripts/replay.py ntru864
```

Preparation verifies each external input against its pinned SHA-256 and caches it under `.cache/upstream/`. A fresh checkout needs internet access on first preparation. To prepare all six targets for later offline runs, use `python3 scripts/prepare.py all` with `jasmin2ec` on the command path. [Input manifest](scripts/upstream.json)

The replay checks each file in the target's `closure.sha256` as a main theory, using an isolated temporary directory and `Proofs:check` with caching disabled. Use `--endpoint-only` for a shorter check of the final theorem files, or `-j 2` to check two main theories concurrently. Target names are listed by `python3 scripts/replay.py --help`. The proof-size dataset records which parts of each scalar product proof were shared, handwritten or generated. [Study results](results/README.md)

## Run the full release check

From the root of a Git checkout or unpacked source archive on x86-64 Linux, run the following command with Bash, the proof toolchain above and a C compiler with UBSan support.

```sh
./scripts/check-all.sh
```

The driver prepares the pinned inputs, copies the sources into a temporary directory, runs the generator tests and compares the regenerated certificates with their manifests. It checks the algebra, generated source proofs and all six target proof closures. HAETAE and NTRU+768 use the included extracted models. For ML-DSA, ML-KEM, NTRU+864 and NTRU+1152 the driver also runs Jasmin extraction. The two larger NTRU+ cases compare their translations with C in optimized and UBSan builds.

The terminal prints the log directory on startup and a separate log for each stage. A failed stage stops the run with a nonzero exit code. Success ends with `Full release check passed.` The six target replays use two EasyCrypt processes per target by default. Set `JOBS=1` for sequential checking.

## Source and license

The project's proofs and generators use the repository's MIT license. The target guides identify the source revisions for extracted models, upstream code and imported proofs. Their accompanying notices give the applicable third-party terms. [Project license](LICENSE)

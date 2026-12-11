# Generate the forward NTT certificates

A profile specifies the modulus, degree, root generator and order, sequence of binary or ternary splits, and terminal degree. The Python generator checks the order of the generator and the local factor identities. It emits the ordered split tree in JSON and EasyCrypt lemmas for the factorization and the coefficient residues at each leaf.

| Profile | Modulus | Input degree | Leaf degree | Leaves |
| --- | ---: | ---: | ---: | ---: |
| HAETAE | 64513 | 256 | 1 | 256 |
| ML-DSA | 8380417 | 256 | 1 | 256 |
| ML-KEM | 3329 | 256 | 2 | 128 |
| NTRU+768 | 3457 | 768 | 4 | 192 |

## Reproduce the generated files

Run from this directory with Python 3.10 or later and a Git checkout that preserves symbolic links. The links under `generated/` and `theories/` point to the proof files used by the corresponding targets. All three generators use the standard library.

```sh
python3 generate_split_tree.py
python3 generate_source_composition.py
python3 generate_source_refinement.py
python3 -m unittest discover
```

The first command emits 64 EasyCrypt files. The source-composition generator emits four proofs of stage composition using the stage bounds and call sequences in `generated/*.ec`. The refinement generator reads the split-tree output and emits 34 EasyCrypt files connecting those stage contracts to coefficient residues. Replaying these two sets of source proofs also requires the exact source models and implementation lemmas imported by each target.

Each command writes its own subdirectory under `generated/`. The four JSON files in `manifests/` record the expected artifact inventories and SHA-256 digests. Unit tests compare the three default inventories to those records and check the Python reference computation against polynomial long division. To compare a regenerated directory with the current generator output, add `--check` to the corresponding generation command.

## Replay the algebraic certificates

EasyCrypt with Why3 and the Z3 prover can check the five shared mathematical theories and each generated certificate as a main file. The additional degree-54 profile exercises the radix sequence 3, 3, 2 and produces 18 cubic leaves modulo 109.

```sh
python3 generate_split_tree.py
python3 generate_split_tree.py --profiles split_tree_transfer_profiles.json \
    --output-dir generated/split-tree-transfer
cmp manifests/split-tree-transfer.json generated/split-tree-transfer/manifest.json

(
    set -e
    for main in theories/PolynomialBlock.ec theories/QuadraticRemainder.ec \
        theories/StridedRemainder.ec theories/SplitTreeSemantics.ec \
        theories/SplitTreeFactors.ec generated/split-tree/*.ec \
        generated/split-tree-transfer/*.ec
    do
        easycrypt compile -no-eco -pragmas Proofs:check -p Z3 -timeout 5 \
            -max-provers 1 -I theories -I generated/split-tree \
            -I generated/split-tree-transfer "$main"
    done
)
```

The `Product.ec` files in these generated directories prove factorization of the defining polynomial. The implementation-level multiplication theorems and their input conditions are documented with the [proof targets](../README.md).

## Replay the generated source proofs

From the repository root, prepare the required extraction models and arithmetic libraries using `python3 scripts/prepare.py haetae mldsa mlkem ntru768`. Run the three generation commands above. From this directory, select a profile to check the composition, intermediate leaf proofs and final source refinement against those inputs.

```sh
python3 replay_source.py MLDSA
```

The accepted profiles are `HAETAE`, `MLDSA`, `MLKEM` and `NTRU768`. The runner verifies the published hashes of the proof closure and the regenerated certificates before checking each source certificate as an EasyCrypt main.

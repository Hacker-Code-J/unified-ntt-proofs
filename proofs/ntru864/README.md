# NTRU+864 polynomial multiplication

[H2UTotal.product_total_u](proofs/u/H2UTotal.ec) proves total correctness of polynomial multiplication on the unrolled Jasmin research translation. For two inputs with coefficients in `[-3457, 3457)`, forward NTT, cubic base multiplication, and inverse NTT return coefficients in that interval congruent to the product modulo `(3457, X^864 − X^432 + 1)`. An asymmetric split, two radix-3 layers, and four radix-2 layers produce 288 cubic leaves.

`context/` contains the extracted Jasmin model and byte-array types. `algebra/TrinomialResidue3.ec` specializes the residue product to cubic leaves. `proofs/u/` connects unrolled block calls to the layer proofs. The EasyCrypt theorem applies to the translation. The differential driver separately compares its machine words with the C implementation.

## Replay

From the repository root, run the dependency preparation described in the [main README](../../README.md), then check the 80 local theories in the manifest.

```sh
python3 scripts/replay.py ntru864
```

From this directory, Python 3 regenerates the unrolled Jasmin source, layer instances, leaf certificates, table bridges, and unrolled block proofs. Jasmin 2026.09.0 can then reproduce all three extracted files.

```sh
python3 gen_unrolled.py
python3 generate.py
python3 generate_leaves.py
python3 gen_uproofs.py
build=$(mktemp -d)
jasmin2ec --array-model=barray -o "$build/H2Target.ec" native/h2_ntru864_u.jazz
diff -r context "$build"
```

On x86-64 Linux, the following commands run the 60-vector differential test. The driver also compares each product coefficient against direct polynomial multiplication.

```sh
build=$(mktemp -d)
jasminc -o "$build/ntt.s" native/h2_ntru864_u.jazz
cc -O2 -I reference native/diff_driver.c reference/poly.c "$build/ntt.s" -o "$build/compare"
"$build/compare"
```

## Source

`reference/` contains `poly.c` and its four local headers, from `Reference_Implementation/NTRU+864` at revision `0c648674f33c962bd067db0715cf2111f37916ea`. The NTRU+ team’s MIT notice covers the reference code and is included with the translation. [Upstream source](https://github.com/ntruplus/ntruplus/tree/0c648674f33c962bd067db0715cf2111f37916ea/Reference_Implementation/NTRU%2B864) · [License](reference/LICENSE)

# NTRU+1152 polynomial multiplication

[H3UTotal.product_total_u](proofs/u/H3UTotal.ec) proves total correctness of polynomial multiplication on the unrolled Jasmin research translation. For two inputs with coefficients in `[-3457, 3457)`, forward NTT, quartic base multiplication, and inverse NTT return coefficients in that interval congruent to the product modulo `(3457, X^1152 − X^576 + 1)`.

Setting `Y = X^4` gives the same split polynomial `Y^288 − Y^144 + 1` as NTRU+864 with `Y = X^3`. The two proofs share the integer leaf-point and leaf-path theories. The 1152 translation uses stride four, and `algebra/TrinomialResidue1152.ec` connects its 288 quartic leaves to the product. The EasyCrypt theorem applies to the translation. The differential driver separately compares its machine words with the C implementation.

## Replay

From the repository root, run the dependency preparation described in the [main README](../../README.md), then check the 68 local theories in the manifest.

```sh
python3 scripts/replay.py ntru1152
```

From this directory, Python 3 regenerates the unrolled Jasmin source, the proof views, and the mechanical ports from the [864 proof](../ntru864/). Jasmin 2026.09.0 can reproduce all three extracted files.

```sh
python3 gen_h3_jazz.py
build=$(mktemp -d)
jasmin2ec --array-model=barray -o "$build/H3Target.ec" native/h3_ntru1152_u.jazz
diff -r context "$build"
python3 gen_h3_views.py
python3 port_h3.py
python3 stride_h3.py
python3 gen_h3_uproofs.py
```

On x86-64 Linux, the following commands compare the translation and the C reference on 60 input pairs, and check every output coefficient against direct polynomial multiplication.

```sh
build=$(mktemp -d)
jasminc -o "$build/ntt.s" native/h3_ntru1152_u.jazz
cc -O2 -I reference native/diff_driver.c reference/poly.c "$build/ntt.s" -o "$build/compare"
"$build/compare"
```

## Source

`reference/` contains `poly.c` and its four local headers, from `Reference_Implementation/NTRU+1152` at revision `0c648674f33c962bd067db0715cf2111f37916ea`. The NTRU+ team’s MIT notice covers the reference code and is included with the translation. [Upstream source](https://github.com/ntruplus/ntruplus/tree/0c648674f33c962bd067db0715cf2111f37916ea/Reference_Implementation/NTRU%2B1152) · [License](reference/LICENSE)

# HAETAE scalar NTT product

`HAETAEProduct.product_total` covers the matrix-vector caller shape. The first operand is already in the NTT domain, bounded in `[-64513, 64513)`, and represents the evaluations of a coefficient vector. The second operand starts in the coefficient domain in `[-32768, 32768)`. The forward transform, pointwise multiplication and inverse transform produce the negacyclic convolution modulo 64513 with probability one. The result lies in `[-64513, 64513)`. [Product theorem](theories/HAETAEProduct.ec)

Run these commands from the repository root.

```sh
python3 scripts/prepare.py haetae
python3 proofs/haetae/generate.py --check
python3 scripts/replay.py haetae
```

The three `Hpoly*` models correspond to the Jasmin exports and predecessor models used in the forward proof. The product model comes from `haetae-jasmin/jasmin/hpoly.jazz` at revision `c5313fac7f2d21a3e1f0e8bc2db4b78ec4d094b7`. The lab used this implementation as input. The published product theorem imports the forward proof and the pinned Montgomery arithmetic theory. Preparation obtains that theory automatically. [Source tree](https://github.com/Hacker-Code-J/kpqc-sig-haetae-jasmin-easycrypt/tree/c5313fac7f2d21a3e1f0e8bc2db4b78ec4d094b7) · [Jasmin source notice](licenses/HAETAE-Jasmin.txt) · [EasyCrypt source notice](licenses/HAETAE-EasyCrypt.txt)

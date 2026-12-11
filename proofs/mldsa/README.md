# ML-DSA scalar forward and inverse NTT

The forward and inverse theorems concern the x86-64 scalar Jasmin implementation with 256 coefficients and modulus `q = 8380417`.

| EasyCrypt theorem | Result |
| --- | --- |
| `SourceRefinement_MLDSA.actual_source_reference_total` and `actual_source_remainder_total` | The forward transform terminates with probability one for signed inputs in `[-8388608,8388608)`. Each output lies in `[-75431944,75431944)` and satisfies the split-tree reference and its linear polynomial remainder relation. |
| `MLDSAInversePolynomialCorrectness.actual_inverse_polynomial_total` | Given signed inputs in `[-q,q)` representing evaluations of a polynomial with coefficients `a[i]` at `1753^(2*reverse8(i)+1) mod q` for the 256 indices `i`, the inverse terminates with probability one. Each output lies in `[-q,q)` and is congruent to `2^32 * a[i]` modulo `q`. |

The forward and inverse proofs share the Montgomery arithmetic theory. The inverse endpoint covers the scaled inverse transform. Pointwise multiplication and an end-to-end ML-DSA product fall outside its statement.

## Replay

Run these commands from the repository root in the configured proof environment. Preparation supplies the pinned Montgomery support theory. The second command checks each local theory in the combined forward and inverse closure as a proof main.

```sh
python3 scripts/prepare.py mldsa
python3 scripts/replay.py mldsa
```

To reproduce the two extracted models from the supplied export wrappers, run the following with Jasmin 2026.09.0. The script compares the model and byte-array declarations for each wrapper against the files used by EasyCrypt.

```sh
sh proofs/mldsa/check-models.sh
```

## Source

`jasmin/common/` contains the unmodified constants and scalar arithmetic files from the recorded Formosa ML-DSA snapshot. The two local wrappers call its forward and inverse functions. Their include paths are relative to this directory. `MLDSARefTarget.ec` and `MLDSAInverseTarget.ec` are Jasmin extractions of those wrappers and upstream functions. The upstream files and extracted implementations carry the original Apache-2.0 terms. [Pinned upstream revision](https://github.com/formosa-crypto/formosa-mldsa/tree/9f658bd495867d24224742a3935a02a4896cac92/x86-64/ref/common) · [Upstream license](jasmin/LICENSE-Apache-2.0)

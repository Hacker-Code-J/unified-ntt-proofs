# Reference C comparisons and proof sizes

## Published artifacts

| Experiment | Artifacts in this repository |
| --- | --- |
| Forward split trees, composition and source refinement | [Profile generator and certificates](../generator/README.md) |
| ML-DSA scaled inverse | [Inverse theorem](../proofs/mldsa/theories/MLDSAInversePolynomialCorrectness.ec) |
| Scalar product theorems | [HAETAE](../proofs/haetae/theories/HAETAEProduct.ec) · [ML-KEM-768](../proofs/mlkem/theories/MLKEMProduct.ec) · [NTRU+768](../proofs/ntru768/theories/NTRUProduct.ec) |
| NTRU+864 and NTRU+1152 products | [Cubic leaves](../proofs/ntru864/proofs/u/H2UTotal.ec) · [Quartic leaves](../proofs/ntru1152/proofs/u/H3UTotal.ec) |

## Reference C comparisons

The original study compared the scalar Jasmin forward NTT with the corresponding C kernel in an optimized build and a build with undefined-behavior sanitization. The counts below are per build.

| Target | Input vectors | Observed result | Reference C kernel |
| --- | ---: | --- | --- |
| HAETAE | 4,620 | Exact signed words and residues | [HAETAE 1.2.0](https://github.com/Hacker-Code-J/kpqc-sig-haetae-jasmin-easycrypt/blob/da590901efadc2d507533d3347312873b190e38f/HAETAE/reference_implementation/src/ntt.c) |
| ML-DSA | 5,134 | Exact signed words and residues | [Dilithium reference NTT](https://github.com/pq-crystals/dilithium/blob/d35ba3fe5449bee3e6d43e1f296c3ca818bd36be/ref/ntt.c) |
| ML-KEM-768 | 5,134 | All residues matched modulo 3329. Raw words differed on 5,127 vectors. | [Kyber reference poly_ntt](https://github.com/pq-crystals/kyber/blob/3edd5af5991927164edd4aacebfcbee00b8064e7/ref/poly.c) |
| NTRU+768 | 5,644 | Exact signed words and residues, including in-place calls | [NTRU+768 reference NTT](https://github.com/Hacker-Code-J/kpqc-kem-ntruplus-jasmin-easycrypt/blob/5f766c72ba7f86bcd22ab9e42efc46cc2fc78fca/NTRU%2B/NTRU%2B768/ntt.c) |

The NTRU+864 and NTRU+1152 experiments each used 60 vectors per build to compare the translated kernels with C and the product with direct polynomial multiplication. Both experiments recorded zero mismatches. The target directories include the C inputs and drivers. [NTRU+864](../proofs/ntru864/README.md) · [NTRU+1152](../proofs/ntru1152/README.md)

## Proof sizes

The study counted the EasyCrypt files reachable from five scalar product theorems. Each row below counts one theorem and its dependencies. Shared files count once in each theorem that imports them. The per-file data give the module name, its category and the number of nonblank lines after removing EasyCrypt comments. [Per-file data](proof-files.csv) · [Totals and lemma usage](proof-size.json)

| Target | Local files | Common core | Extension | Reused library | Target, handwritten | Target, generated |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| HAETAE | 62 | 1,013 | 0 | 819 | 2,353 | 14,421 |
| ML-KEM-768 | 59 | 1,157 | 198 | 391 | 2,695 | 8,139 |
| NTRU+768 | 90 | 1,317 | 291 | 1,569 | 10,605 | 20,381 |
| NTRU+864 | 80 | 1,007 | 161 | 4,487 | 3,192 | 5,179 |
| NTRU+1152 | 68 | 1,007 | 160 | 4,487 | 2,730 | 4,335 |

“Local files” includes the extracted procedure and array models. The five line-count columns omit those models. “Common core” follows the core version frozen before each experiment. “Extension” counts theory files added to support that case. “Reused library” covers prior arithmetic and support proofs. “Generated” follows the generation markers in the source. The lemma-usage fields count textual occurrences of core lemma names outside the core. These measures describe proof size. They do not measure proof-development time.

The lab's M20 comparison measured separately developed proof suites as external baselines. In the comparison data, `ours` identifies the `ntt-proof-lab` theorem and its imports. `baseline` identifies the separately measured theorem set. The two KPQC projects supplied the HAETAE and NTRU+768 baselines. The ML-KEM baseline came from Formosa. The HAETAE baseline includes a vector product. The ML-KEM baseline includes other polynomial operations, with an NTT-only slice reported separately. The NTRU+768 baseline and this repository share forward proofs. The data preserve the roots, size counts and scope notes for each side. The baseline figures come from source inspection. [Baseline comparison](baseline-comparison.json)

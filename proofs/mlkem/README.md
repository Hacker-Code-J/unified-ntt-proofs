# ML-KEM-768 scalar NTT product

`MLKEMProduct.product_total` starts with two coefficient vectors in `[-4096, 4096)`. It applies both forward transforms, multiplies their quadratic residues and applies the inverse transform. Each output coefficient lies in `[-3329, 3329)` and equals the corresponding coefficient of the negacyclic product modulo 3329 with probability one. [Product theorem](theories/MLKEMProduct.ec)

Run these commands from the repository root. The preparation step requires `jasmin2ec`.

```sh
python3 scripts/prepare.py mlkem
python3 proofs/mlkem/generate.py --check
python3 scripts/replay.py mlkem
```

Preparation downloads the pinned Jasmin inputs, extracts both EasyCrypt models from the wrappers, and checks each result against its recorded SHA-256. The same step supplies the shared Montgomery theory. Later runs use the cached inputs. The input file paths, upstream revisions and SHA-256 values are in the source manifest. [Pinned input manifest](../../scripts/upstream.json) · [Formosa scalar source](https://github.com/formosa-crypto/formosa-libjade/tree/475b87434506280fdfa1a1ba5da0af3787e00579/code/jasmin)

The Jasmin parser requires seven Formosa Keccak include files. The selected NTT procedures call none of the Keccak functions. The included files come from the laboratory's byte-pinned parser snapshot, recorded against Formosa Keccak revision `2db21a051a0caa750d52ab9552a5825c015cfc3d` under the upstream CC0-1.0 or Apache-2.0 notice. [Keccak source](https://github.com/formosa-crypto/formosa-keccak/tree/2db21a051a0caa750d52ab9552a5825c015cfc3d) · [Original notice](third_party/formosa-keccak/LICENSE)

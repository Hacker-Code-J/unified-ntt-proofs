# NTRU+768 scalar NTT product

`NTRUProduct.product_total` applies the two forward transforms, quartic base multiplication and inverse transform of the scalar Jasmin implementation. For coefficient inputs in `[-3457, 3457)`, it returns the coefficients of the product modulo `X^768 - X^384 + 1` and 3457 with probability one, in the same signed range. [Product theorem](theories/NTRUProduct.ec)

Run these commands from the repository root.

```sh
python3 scripts/prepare.py ntru768
python3 proofs/ntru768/generate.py --check
python3 scripts/replay.py ntru768
```

The two additional generators, `generate_bridge.py` and `generate_zetas.py`, regenerate the 186 forward/inverse radix-2 root certificates and 192 quartic base-multiplication root certificates in `generated/`.

The included `R3Target.ec` is the model extracted from the scalar forward, inverse and base-multiplication exports at revision `359b9279b7718912951a2ce9141d4014f92bbddf`. [Product model](models/R3Target.ec) · [Jasmin implementation](https://github.com/Hacker-Code-J/kpqc-kem-ntruplus-jasmin-easycrypt/tree/359b9279b7718912951a2ce9141d4014f92bbddf/ntruplus/jasmin/768/ref)

The earlier NTRU+768 models and stage proofs used in this experiment are included under `m11/`. A representation lemma connects these stage proofs to the extracted product model. The theorem `NTRUProduct.product_total` composes its forward transform, base multiplication and inverse transform. [Earlier source revision](https://github.com/Hacker-Code-J/kpqc-kem-ntruplus-jasmin-easycrypt/tree/6a012ada73cffd407866fed802be755ba4cf23e6) · [Project notice](licenses/NTRUplus-Jasmin-EasyCrypt.txt) · [NTRU+ notice](licenses/NTRUplus.txt)

The preparation step obtains the original Formosa `Montgomery.ec`, `W16extra.ec` and `barrett_mlkem_general.ec`. Each is checked against its pinned SHA-256. The fourth helper, `JWord_extra.ec`, comes from the separately licensed crypto-specs revision `fb050598ed356c5c6604d92a1e198b2dd4543777`. [Formosa proof helpers](https://github.com/formosa-crypto/formosa-libjade/tree/475b87434506280fdfa1a1ba5da0af3787e00579/proof/eclib) · [crypto-specs recovery record](https://github.com/Hacker-Code-J/kpqc-kem-ntruplus-jasmin-easycrypt/blob/5f766c72ba7f86bcd22ab9e42efc46cc2fc78fca/dependencies/README.md) · [crypto-specs CC0 notice](licenses/crypto-specs-CC0-1.0.txt)

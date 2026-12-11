#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT

extract() {
    source=$1
    model=$2
    export_name=$3
    mkdir "$out/$model"
    jasmin2ec --array-model=barray --arch=x86-64 --cc=linux \
        --output-array="$out/$model" -o "$out/$model/$model.ec" \
        -f "$export_name" -f mldsa_ref_montgomery_reduce "$here/jasmin/$source.jazz"
    for file in "$model" BArray1024; do
        cmp "$out/$model/$file.ec" "$here/theories/$file.ec"
    done
    echo "Matched $model and its byte-array declaration."
}

extract mldsa_ref_ntt MLDSARefTarget mldsa_ref_ntt
extract mldsa_inverse MLDSAInverseTarget mldsa_ref_invntt

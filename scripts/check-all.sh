#!/usr/bin/env bash
# Full release check for an x86-64 Linux source tree.
set -euo pipefail

usage() {
    echo "Usage: $0"
    echo "JOBS sets concurrent EasyCrypt mains per target (default 2)."
}
if [[ ${1:-} == --help && $# == 1 ]]; then usage; exit 0; fi
if (( $# != 0 )); then usage >&2; exit 2; fi
jobs=${JOBS:-2}
[[ $jobs =~ ^[1-9][0-9]*$ ]] || { echo "JOBS must be a positive integer" >&2; exit 2; }
root=$(cd -- "$(dirname -- "$0")/.." && pwd -P)
logs=$(mktemp -d "${TMPDIR:-/tmp}/ntt-release-logs.XXXXXXXX")
work=$(mktemp -d "${TMPDIR:-/tmp}/ntt-release-work.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
echo "Logs: $logs"

run() {
    local stage=$1
    shift
    echo "Running $stage ($logs/$stage.log)"
    "$@" 2>&1 | tee "$logs/$stage.log"
}

# Populate the local cache once. Only generated proof inputs are needed in the
# disposable working copy. A source archive and a Git checkout use the same path.
cd "$root"
export PYTHONDONTWRITEBYTECODE=1
run prepare python3 scripts/prepare.py all
tar --exclude='__pycache__' --exclude='*.eco' \
    --exclude='generator/generated/split-tree' --exclude='generator/generated/split-tree-transfer' \
    --exclude='generator/generated/source-composition' --exclude='generator/generated/source-refinement' \
    -cf - generator proofs scripts | tar -C "$work" -xf -
cd "$work"

generate_certificates() (
    cd generator
    python3 generate_split_tree.py
    python3 generate_split_tree.py --profiles split_tree_transfer_profiles.json \
        --output-dir generated/split-tree-transfer
    python3 generate_source_composition.py
    python3 generate_source_refinement.py
    for group in split-tree split-tree-transfer source-composition source-refinement; do
        cmp "manifests/$group.json" "generated/$group/manifest.json"
    done
)

regenerate_targets() {
    cp -a proofs "$work/shipped-proofs"
    for target in haetae mlkem ntru768; do
        python3 "proofs/$target/generate.py" --check
    done
    for script in generate_bridge generate_zetas; do
        python3 "proofs/ntru768/$script.py"
    done
    for script in gen_unrolled generate generate_leaves gen_uproofs; do
        python3 "proofs/ntru864/$script.py"
    done
    for script in gen_h3_jazz gen_h3_views port_h3 stride_h3 gen_h3_uproofs; do
        python3 "proofs/ntru1152/$script.py"
    done
    diff -qr "$work/shipped-proofs" proofs
}

check_translation() (
    local size=$1 prefix=$2
    cd "proofs/ntru$size"
    local build="$work/build-$size" model="${prefix^^}Target"
    local source="native/${prefix}_ntru${size}_u.jazz"
    mkdir -p "$build/model"
    jasmin2ec --array-model=barray --output-array="$build/model" \
        -o "$build/model/$model.ec" "$source"
    diff -qr context "$build/model"
    jasminc -o "$build/ntt.s" "$source"
    local inputs=( -I reference native/diff_driver.c reference/poly.c "$build/ntt.s" )
    cc -O2 "${inputs[@]}" -o "$build/compare"
    "$build/compare"
    cc -O1 -fsanitize=undefined -fno-sanitize-recover=undefined "${inputs[@]}" -o "$build/compare-ubsan"
    "$build/compare-ubsan"
)

check_algebra() (
    cd generator
    local main
    local ntru=../proofs/ntru768
    local includes=(-I theories -I Jasmin:theories/compat -I generated/split-tree -I generated/split-tree-transfer)
    for dir in models generated theories m11/models m11/stages m11/support; do
        includes+=(-I "$ntru/$dir")
    done
    for main in theories/{PolynomialBlock,QuadraticRemainder,StridedRemainder,SplitTreeSemantics,SplitTreeFactors,SourceTreeNTRU}.ec \
            theories/compat/JModel.ec generated/split-tree/*.ec generated/split-tree-transfer/*.ec; do
        echo "Checking $main"
        easycrypt compile -no-eco -pragmas Proofs:check -p Z3 -timeout 5 -max-provers 1 \
            "${includes[@]}" "$main"
    done
)

run generator-tests python3 -m unittest discover -s generator
run generate-certificates generate_certificates
run regenerate-targets regenerate_targets
run extract-mldsa sh proofs/mldsa/check-models.sh
run ntru864-reference check_translation 864 h2
run ntru1152-reference check_translation 1152 h3
run algebra check_algebra
for profile in HAETAE MLDSA MLKEM NTRU768; do
    run "source-$profile" python3 generator/replay_source.py "$profile"
done
for target in haetae mldsa mlkem ntru768 ntru864 ntru1152; do
    run "replay-$target" python3 scripts/replay.py "$target" --jobs "$jobs"
done
printf 'Full release check passed. Logs: %s\n' "$logs"

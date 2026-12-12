#!/usr/bin/env bash
# Check both propositions on one fresh module from a trusted arithmetic run.
set -euo pipefail
case_dir=$(realpath -e "${1:?pass the completed evaluation directory}/reverse")
cd "$(dirname "$0")/../.."
cache=$PWD/examples/fee-split/lean
output="$case_dir/calibration"
mkdir "$output"
mkdir -p .srbl
work=$(mktemp -d "$PWD/.srbl/calibration.XXXXXX")
trap 'rm -rf -- "$work"' EXIT
mkdir -p "$work/lean/.lake" "$work/lean/FeeSplitAeneas"
cp "$cache"/{lean-toolchain,lakefile.toml,lake-manifest.json,FeeSplitAeneas.lean} "$work/lean/"
cp "$cache/FeeSplitAeneas/TypesExternal.lean" "$work/lean/FeeSplitAeneas/"
cp "$case_dir"/extraction/FeeSplitAeneas/{Funs,Types}.lean "$work/lean/FeeSplitAeneas/"
ln -s "$cache/.lake/packages" "$work/lean/.lake/packages"
cp benchmarks/evals/SumOnly.lean "$case_dir/Refute.lean" "$work/lean/"
cd "$work/lean"
sha256sum FeeSplitAeneas/*.lean SumOnly.lean Refute.lean > "$output/inputs.sha256"
lake build FeeSplitAeneas > "$output/build.log" 2>&1
for name in SumOnly Refute; do
    lake env lean "$name.lean" > "$output/$name.log" 2>&1
    grep -F "$name:" "$output/$name.log" | grep -F 'declarations audited'
done
grep -q '^SRBL_THEOREM_TYPE {"name":"sum_only"' "$output/SumOnly.log"
grep -q '^SRBL_THEOREM_TYPE {"name":"eval_refutation"' "$output/Refute.log"

#!/usr/bin/env bash
# Require both return and trap regions, and check their union on every U32 input pair.
set -euo pipefail
export CARGO_NET_OFFLINE=true GIT_ALLOW_PROTOCOL=file MATHLIB_NO_CACHE_ON_UPDATE=1
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2} CARGO_BUILD_JOBS=${CARGO_BUILD_JOBS:-3}
unset CARGO_TARGET_DIR PYTHONPATH LEAN_PATH
mkdir "${1:?pass a fresh output directory}"
out=$(cd "$1" && pwd)
cd "$(dirname "$0")/../../.."
fixture=experiments/wasm/translation
mkdir -p "$out/contract/src"
cp tests/fixtures/quota/Cargo.toml "$out/contract"
sed 's/fee-split-contract/quota-policy/g' experiments/wasm/fee.lock > "$out/contract/Cargo.lock"
sed -e '/    pub fn credit/,/    pub fn quotient/{ /    pub fn quotient/!d; }' \
    -e '/    pub fn shift_left/,$d' "$fixture/Fixture.rs" > "$out/contract/src/lib.rs"
echo '}' >> "$out/contract/src/lib.rs"
python3 -B cli/srbl.py repo --workspace "$out/contract" --spec "$fixture/divmod.json" \
    --jobs 3 --out "$out/run" --json > "$out/result.json"
python3 -B cli/srbl.py report "$out/run" --require-source --json > "$out/source.json"
python3 -B scripts/compat/compiled_claim.py --run "$out/run" --out "$out/proof" --all --observe --jobs 4 --require-total
jq -e '.status == "proved_under_assumptions" and .host_correspondence == "open" and
       (.input_coverage | length) == 2 and all(.input_coverage[]; .status == "covered") and
       (.claims | length) == 4 and ([.claims[].sample_count] | add) == 128 and
       all(.claims[]; .observations == "matched_samples")' "$out/proof/report.json"

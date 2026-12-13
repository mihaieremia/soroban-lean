#!/usr/bin/env bash
# Full offline replay of guarded overflow requirements against one scanned artifact.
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
# Keep the five checked exports, in the same order as Fixture.rs.
sed -e '/    pub fn quotient/,/    pub fn shift_left/{ /    pub fn shift_left/!d; }' \
    -e '/    pub fn larger/,$d' "$fixture/Fixture.rs" > "$out/contract/src/lib.rs"
echo '}' >> "$out/contract/src/lib.rs"
python3 -B cli/srbl.py repo --workspace "$out/contract" --spec "$fixture/overflow.json" \
    --jobs 3 --out "$out/run" --json > "$out/result.json"
python3 -B cli/srbl.py report "$out/run" --require-source --json > "$out/source.json"
python3 -B scripts/compat/compiled_claim.py --run "$out/run" --out "$out/proof" --all --observe --jobs 3
jq -e '.status == "proved_under_assumptions" and .host_correspondence == "open" and
       (.endpoints_with_all_compiled_claims | length) == 5 and
       (.claims | length) == 5 and
       all(.claims[]; .observations == "matched_samples" and .sample_count > 0)' "$out/proof/report.json"

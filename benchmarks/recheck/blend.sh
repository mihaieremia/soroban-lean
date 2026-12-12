#!/usr/bin/env bash
# Run only against the trusted fork with primed dependencies.
set -euo pipefail
home=$(cd "$(dirname "$0")/../.." && pwd)
repo=${1:?pass local Blend v2 repository}
out=$(realpath -m "${2:?pass a fresh output directory}")
rev=620c5c3024937e79131684685953cfb29ceaa657
base=0bf9b74d22affa230554c0422d29936011c61e75
export SRBL_BIN=${SRBL_BIN:?pass the installed executable as SRBL_BIN}
export CARGO_NET_OFFLINE=true GIT_ALLOW_PROTOCOL=file MATHLIB_NO_CACHE_ON_UPDATE=1
mkdir "$out"
git clone --quiet --no-checkout --no-hardlinks --local "$repo" "$out/blend"
ln -s "$home" "$out/soroban-lean"
cd "$out/blend"
git checkout -q --detach "$rev"
echo ".lake/" >> .git/info/exclude
git diff --exit-code "$base" HEAD -- pool/src backstop/src pool-factory/src
"$SRBL_BIN" --version
sha256sum Cargo.lock srbl.{amount,shares,backstop-draw-suite}.json verification/srbl/{amount,shares,backstop-draw}/theorems.lock.json > "$out/inputs"
for area in amount shares backstop-draw; do
    mkdir -p "verification/srbl/$area/lean/.lake"
    ln -s "$home/examples/fee-split/lean/.lake/packages" "verification/srbl/$area/lean/.lake/packages"
done
for area in amount shares; do
    m=srbl.$area.json
    module=$(jq -er .module "$m")
    "$SRBL_BIN" extract --manifest "$m" --out "$out/$area" --json > "$out/$area.json"
    for file in Funs.lean Types.lean; do
        cmp "verification/srbl/$area/lean/$module/$file" "$out/$area/$module/$file"
    done
    "$SRBL_BIN" statements --manifest "$m" --out "$out/$area-types" --json > "$out/$area-types.json"
    cmp "verification/srbl/$area/theorems.lock.json" "$out/$area-types/theorems.lock.json"
done
export RUSTUP_TOOLCHAIN=1.81.0
make build > "$out/build.log" 2>&1
cargo test --locked -p test-suites --test test_srbl_amount_guard > "$out/amount-test.log" 2>&1
"$SRBL_BIN" suite --manifest srbl.backstop-draw-suite.json --workspace . --out "$out/draw" --json > "$out/draw.json"
sha256sum -c "$out/inputs"

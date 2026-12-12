#!/usr/bin/env bash
# Run only on a trusted local revision with the pinned tools and primed caches.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=${1:?pass the local Comet v1 repository}
out=$(realpath -m "${2:?pass a fresh output directory}")
bin=${SRBL_BIN:?pass the absolute path to the installed srbl console}
lock="$here/subject.json"
export CARGO_NET_OFFLINE=true GIT_ALLOW_PROTOCOL=file MATHLIB_NO_CACHE_ON_UPDATE=1
export CARGO_BUILD_JOBS=4 CARGO_PROFILE_TEST_DEBUG=0 GIT_CEILING_DIRECTORIES="$out"
unset PYTHONPATH CARGO_TARGET_DIR RUSTFLAGS CARGO_ENCODED_RUSTFLAGS LEAN_PATH
mkdir "$out"
git -C "$repo" archive "$(jq -er .revision "$lock")" > "$out/source.tar"
cd "$out"
echo "$(jq -er .archive_sha256 "$lock")  source.tar" | sha256sum -c -
mkdir source
tar -xf source.tar -C source
test "$("$bin" --version)" = "$(jq -er .tools.srbl "$lock")"
test "$(rustc +1.81.0 --version)" = "$(jq -er .tools.release_rust "$lock")"
(cd "$here" && "$bin" doctor --json) > doctor.json
jq -e --slurpfile pins "$lock" '
  all(to_entries[]; .value.ok and (.value.version | split("\n")[0]) == $pins[0].tools[.key])' doctor.json

cd source
cargo vendor --offline --locked --versioned-dirs "$out/vendor" >../vendor.toml 2>../vendor.log
cargo +1.81.0 --config ../vendor.toml build --offline --locked --target wasm32-unknown-unknown \
  --release --workspace >../release.log 2>&1
target=target/wasm32-unknown-unknown
mkdir -p "$target/optimized"
for pair in contracts:comet factory:comet_factory; do
  file="${pair#*:}.wasm"
  stellar contract optimize --wasm "$target/release/${pair%:*}.wasm" \
    --wasm-out "$target/optimized/$file" >>../optimize.log 2>&1
  echo "$(jq -er --arg file "$file" '.artifact_sha256[$file]' "$lock")  $target/optimized/$file" | sha256sum -c -
done
cargo +1.81.0 --config ../vendor.toml test --offline --locked -p factory --lib \
  test::test_factory -- --exact --nocapture >../test.log 2>&1
grep -Fx 'test test::test_factory ... ok' ../test.log
cd ..
"$(dirname "$bin")/python" "$here/check.py" "$out" "$bin"

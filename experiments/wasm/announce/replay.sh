#!/usr/bin/env bash
# Requires the pinned tools, wasm32v1-none and a primed Cargo cache.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
out=$(realpath -m "${1:?pass a fresh output directory}")
mkdir "$out"
export CARGO_NET_OFFLINE=true CARGO_PROFILE_TEST_DEBUG=0 GIT_ALLOW_PROTOCOL=file
export GIT_CEILING_DIRECTORIES="$out"
unset CARGO_TARGET_DIR RUSTFLAGS CARGO_ENCODED_RUSTFLAGS
cd "$out"
cp -R "$root/examples/storage-contract/contract/"{Cargo.toml,src,tests} .
# Both fixtures depend on exactly the same SDK and transitive crate set.
sed 's/^name = "fee-split-contract"$/name = "storage-contract"/' "$here/../fee.lock" > Cargo.lock
stellar contract build --locked >build.log 2>&1
cp target/wasm32v1-none/release/storage_contract.wasm announce.wasm
python3 "$here/recheck.py" announce.wasm --out certificate
cargo test --locked --offline --features wasm-regression --test wasm_endpoint \
  wasm_announcement_requires_auth_and_emits_the_value -- --exact >sample.log 2>&1
grep -Fx 'test wasm_announcement_requires_auth_and_emits_the_value ... ok' sample.log
cmp announce.wasm target/wasm32v1-none/release/storage_contract.wasm
cd "$root"
SRBL_ANNOUNCE_WASM="$out/announce.wasm" python3 -m unittest -v experiments.wasm.announce.test_recheck

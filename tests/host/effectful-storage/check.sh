#!/usr/bin/env bash
# Execute the synthetic SDK 30 fixture using a cached native testutils inventory lock.
set -euo pipefail
unset CARGO_TARGET_DIR
src=$(cd "$(dirname "$0")" && pwd)
lock=${1:?pass the native SDK 30 inventory Cargo.lock with testutils}
guest_lock=${2:?pass the default Wasm SDK 30 inventory Cargo.lock}
out=${3:?pass a fresh output directory}
mkdir "$out"
"$src/guest.sh" "$guest_lock" "$out/guest"
cp "$out/guest/target/wasm32v1-none/release/inventory.wasm" "$out/fixture.wasm"
mkdir "$out/src"
cp "$src/lib.rs" "$out/src/lib.rs"
cp "$lock" "$out/Cargo.lock"
cat > "$out/Cargo.toml" <<'TOML'
[package]
name = "inventory"
version = "0.0.0"
edition = "2021"
[dependencies]
soroban-sdk = { version = "=30.0.0", features = ["testutils"] }
[workspace]
TOML
cd "$out"
export CARGO_PROFILE_TEST_DEBUG=0 CARGO_BUILD_JOBS=${CARGO_BUILD_JOBS:-3}
cargo test --locked --offline --lib

#!/usr/bin/env bash
# Build the exact synthetic fixture as a guest. This does not execute the Wasm.
set -euo pipefail
unset CARGO_TARGET_DIR
src=$(cd "$(dirname "$0")" && pwd)
lock=${1:?pass the default Wasm SDK 30 inventory Cargo.lock}
out=${2:?pass a fresh output directory}
mkdir "$out"
mkdir "$out/src"
cp "$src/lib.rs" "$out/src/lib.rs"
cp "$lock" "$out/Cargo.lock"
cat > "$out/Cargo.toml" <<'TOML'
[package]
name = "inventory"
version = "0.0.0"
edition = "2021"
[lib]
crate-type = ["cdylib"]
[dependencies]
soroban-sdk = "=30.0.0"
[profile.release]
overflow-checks = true
panic = "abort"
opt-level = "z"
lto = true
codegen-units = 1
[workspace]
TOML
cd "$out"
export CARGO_BUILD_JOBS=${CARGO_BUILD_JOBS:-3}
STELLAR_CLI_VERSION=$(stellar --version | awk 'NR == 1 {print $2}')
export STELLAR_CLI_VERSION
cargo build --release --locked --offline --target wasm32v1-none

#!/usr/bin/env bash
# Requires the library oleans from lake build and the host30 Cargo cache.
set -euo pipefail
cd "$(dirname "$0")/../.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export CARGO_NET_OFFLINE=true MATHLIB_NO_CACHE_ON_UPDATE=1
cp experiments/wasm/host30/Cargo.toml "$work/"
cp experiments/wasm/host30/host.lock "$work/Cargo.lock"
cp tests/host/pairing.rs "$work/main.rs"
mkdir -p "$work/tests/host"
lake env lean -o "$work/tests/host/CurveGroup.olean" tests/host/CurveGroup.lean
LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}" lake env lean --run tests/host/Pairing.lean "$work/cases.bin"
cargo run --frozen --quiet --manifest-path "$work/Cargo.toml" < "$work/cases.bin"

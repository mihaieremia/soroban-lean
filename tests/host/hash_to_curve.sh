#!/usr/bin/env bash
# Differential cases against the same pinned host used by the fee artifact check.
set -euo pipefail
cd "$(dirname "$0")/../.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export CARGO_NET_OFFLINE=true GIT_ALLOW_PROTOCOL=file MATHLIB_NO_CACHE_ON_UPDATE=1
cp experiments/wasm/host30/Cargo.toml "$work/"
cp experiments/wasm/host30/host.lock "$work/Cargo.lock"
cp tests/host/hash_to_curve.rs "$work/main.rs"
cargo run --frozen --quiet --manifest-path "$work/Cargo.toml" > "$work/points.bin"
lake build SorobanLean.Host.PointAbi
lake env lean --run tests/host/HashToCurve.lean "$work/points.bin"
lake env lean --run tests/host/PointAbi.lean "$work/points.bin"

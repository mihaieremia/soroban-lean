#!/usr/bin/env bash
# After lake build SorobanLean.Host.Prng, compare values and word positions.
set -euo pipefail
cd "$(dirname "$0")/../.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export CARGO_NET_OFFLINE=true MATHLIB_NO_CACHE_ON_UPDATE=1
cp tests/host/prng/{Cargo.toml,main.rs} "$work/"
cp tests/host/prng/oracle.lock "$work/Cargo.lock"
cargo run --frozen --quiet --manifest-path "$work/Cargo.toml" > "$work/rust"
lake env lean --run tests/host/Prng.lean > "$work/lean" || { cat "$work/lean"; exit 1; }
sed '/^tests\.host\.Prng: [0-9][0-9]* declarations audited;/d' "$work/lean" > "$work/trace"
diff -u "$work/rust" "$work/trace"
echo 'PRNG traces matched for 8 seeds (24 observations each)'

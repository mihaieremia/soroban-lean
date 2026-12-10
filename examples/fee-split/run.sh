#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"
: "${AENEAS_HOME:?Set AENEAS_HOME to the matching Aeneas release directory}"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

cargo test --manifest-path "$ROOT/contract/Cargo.toml" --lib
stellar contract build --manifest-path "$ROOT/contract/Cargo.toml" --optimize=false
cargo test --manifest-path "$ROOT/contract/Cargo.toml" \
  --features wasm-regression --test wasm_endpoint
cargo check --manifest-path "$ROOT/aeneas/Cargo.toml"

(
  cd "$ROOT/aeneas"
  "$AENEAS_HOME/charon" cargo --preset=aeneas \
    --dest-file "$TMP/fee_split_aeneas.llbc"
  "$AENEAS_HOME/aeneas" -backend lean -dest "$TMP" \
    -subdir FeeSplitAeneas -split-files "$TMP/fee_split_aeneas.llbc"
)

diff -u "$ROOT/lean/FeeSplitAeneas/Types.lean" "$TMP/FeeSplitAeneas/Types.lean"
diff -u "$ROOT/lean/FeeSplitAeneas/Funs.lean" "$TMP/FeeSplitAeneas/Funs.lean"

(
  cd "$ROOT/lean"
  lake build FeeSplitAeneas
  lake env lean FeeSplitProof.lean
)

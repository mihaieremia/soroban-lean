#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"
: "${AENEAS_HOME:?Set AENEAS_HOME to the matching Aeneas release directory}"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

cargo test --manifest-path "$ROOT/contract/Cargo.toml" --lib
cargo test --manifest-path "$ROOT/contract/Cargo.toml" --all-features --lib
stellar contract build --manifest-path "$ROOT/contract/Cargo.toml" --optimize=false
cargo test --manifest-path "$ROOT/contract/Cargo.toml" \
  --features wasm-regression --test wasm_endpoint
cargo check --manifest-path "$ROOT/aeneas/Cargo.toml"

(
  cd "$ROOT/aeneas"
  "$AENEAS_HOME/charon" cargo --preset=aeneas \
    --dest-file "$TMP/storage_contract_aeneas.llbc"
  "$AENEAS_HOME/aeneas" -backend lean -use-lean-modules false \
    -dest "$TMP" -subdir StorageContractAeneas -split-files \
    "$TMP/storage_contract_aeneas.llbc"
)

diff -u "$ROOT/lean/StorageContractAeneas/Funs.lean" \
  "$TMP/StorageContractAeneas/Funs.lean"
diff -u \
  <(sed -E 's@Source: .*/aeneas-bridge/rust/soroban-sdk-aeneas-shim/src/lib.rs@Source: <shim>/src/lib.rs@' \
      "$ROOT/lean/StorageContractAeneas/Types.lean") \
  <(sed -E 's@Source: .*/aeneas-bridge/rust/soroban-sdk-aeneas-shim/src/lib.rs@Source: <shim>/src/lib.rs@' \
      "$TMP/StorageContractAeneas/Types.lean")

(
  cd "$ROOT/lean"
  lake build StorageContractAeneas
  lake env lean StorageContractProof.lean
)

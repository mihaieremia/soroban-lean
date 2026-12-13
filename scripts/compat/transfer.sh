#!/usr/bin/env bash
# Build the transfer contract and its hook with locked SDK dependencies, then run both Wasm modules.
set -euo pipefail
cd "$(dirname "$0")/../.."
export CARGO_NET_OFFLINE=true GIT_ALLOW_PROTOCOL=file
out=${1:?pass a fresh output directory}
mkdir "$out"
out=$(cd "$out" && pwd)
export CARGO_TARGET_DIR="$out/transfer-contract/target"
for name in transfer-contract transfer-hook; do
    src=tests/transfer
    if [[ $name == transfer-hook ]]; then src=$src/hook; fi
    mkdir "$out/$name"
    cp -R "$src/src" "$src/Cargo.toml" "$out/$name/"
    sed "s/^name = \"fee-split-contract\"$/name = \"$name\"/" examples/fee-split/contract/Cargo.lock \
      > "$out/$name/Cargo.lock"
    stellar contract build --locked --optimize=false --manifest-path "$out/$name/Cargo.toml"
done
cp -R tests/transfer/tests "$out/transfer-contract/"
export TRANSFER_WASM_DIR="$CARGO_TARGET_DIR/wasm32v1-none/release"
cargo test --locked --offline --manifest-path "$out/transfer-contract/Cargo.toml" --test transfer
(cd "$TRANSFER_WASM_DIR" && sha256sum transfer_contract.wasm transfer_hook.wasm) > "$out/wasm.sha256"
unset CARGO_TARGET_DIR
lake build SorobanLean.Host.TransferFrame
lake env lean tests/host/TransferFrame.lean
cli=(python3 cli/srbl.py)
if [[ -n ${SRBL_BIN:-} ]]; then cli=("$SRBL_BIN"); fi
"${cli[@]}" transfer --library "$PWD" --workspace "$out/transfer-contract" \
    --out "$out/proof" --json > "$out/transfer-result.json"
jq -e '.status == "checked_under_model" and .correspondence == "open" and .replay == "passed" and
    (.theorem_types | has("SorobanLean.Host.Transfer.Interpretation.history_total") and
     has("SorobanLean.Host.Transfer.Interpretation.history_frame"))' \
    "$out/transfer-result.json"
cmp "$out/proof/scan/transfer-contract/transfer_contract.wasm" "$TRANSFER_WASM_DIR/transfer_contract.wasm"
(cd "$TRANSFER_WASM_DIR" && sha256sum --check "$out/wasm.sha256")
# Verify both archived proof and frame modules against the receipt.
sha256sum tests/transfer/HostBridge.lean SorobanLean/Host/Transfer{,Frame}.lean > "$out/bridge.sha256"
for pass in proof replay; do
    project="$out/proof/binding/$pass"
    checked=$(jq -er '.proof_sha256' "$out/transfer-result.json")
    echo "$checked  $project/TransferProof.lean" | sha256sum --check
    frame=$(jq -er '.host_frame.bridge_sha256' "$out/transfer-result.json")
    echo "$frame  $project/HostBridge.lean" | sha256sum --check
    cmp tests/transfer/HostBridge.lean "$project/HostBridge.lean"
    grep '^SRBL_THEOREM_TYPE ' "$project/bridge.log" > "$project/statements.txt"
    test "$(wc -l < "$project/statements.txt")" -eq 2
done
cmp "$out/proof/binding/proof/statements.txt" "$out/proof/binding/replay/statements.txt"
sha256sum --check "$out/bridge.sha256"

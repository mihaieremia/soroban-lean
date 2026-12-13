#!/usr/bin/env bash
# Check the synthetic accounting model and sample the exact built guest.
set -euo pipefail
cd "$(dirname "$0")/../.."
export SRBL_HOME="$PWD" CARGO_NET_OFFLINE=true GIT_ALLOW_PROTOCOL=file
unset CARGO_TARGET_DIR PYTHONPATH
out=${1:?pass a fresh output directory}
mkdir "$out"
out=$(cd "$out" && pwd)
contract="$out/contract"
mkdir -p "$contract/src" "$contract/tests"
for file in Cargo.toml Cargo.lock; do
    sed 's/^name = "fee-split-contract"$/name = "share-accounting"/' "examples/fee-split/contract/$file" > "$contract/$file"
done
cp tests/workflow/accounting.rs "$contract/src/lib.rs"
cp tests/workflow/accounting_wasm.rs "$contract/tests/"
"${SRBL_BIN:-srbl}" storage-invariant --workspace "$contract" --spec tests/storage-invariants/shares.json \
  --out "$out/check" --json > "$out/result.json"
jq -e '.status == "checked_under_model" and .correspondence == "open" and
       .replay == "passed" and (.bindings|length) == 4 and
       (.theorem_types|has("StorageModel.all_reachable") and has("StorageModel.transfer_sdk") and has("StorageModel.post_transfer"))' "$out/result.json"
cmp "$out/check/scan/share-accounting/share_accounting.wasm" \
    "$contract/target/wasm32v1-none/release/share_accounting.wasm"
cargo test --manifest-path "$contract/Cargo.toml" --locked --offline --test accounting_wasm

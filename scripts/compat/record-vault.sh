#!/usr/bin/env bash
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
    sed 's/^name = "fee-split-contract"$/name = "record-vault"/' "examples/fee-split/contract/$file" > "$contract/$file"
done
cp tests/workflow/record_vault.rs "$contract/src/lib.rs"
cp tests/workflow/record_vault_wasm.rs "$contract/tests/"
stellar contract build --locked --optimize=false --manifest-path "$contract/Cargo.toml"
cargo test --manifest-path "$contract/Cargo.toml" --locked --offline --test record_vault_wasm
lake build SorobanLean.SDK.RecordAccounting
lake env lean tests/host/RecordAccounting.lean
cli=(python3 cli/srbl.py)
if [[ -n ${SRBL_BIN:-} ]]; then cli=("$SRBL_BIN"); fi
rc=0
"${cli[@]}" repo --workspace "$contract" --out "$out/repo" --jobs 3 --json >"$out/result.json" || rc=$?
test "$rc" = 3
jq -e '.accounting.status=="incomplete" and .accounting.counts.open > 0 and
    (.repository.storage_inference["record-vault::set_limit"].helper_calls | length) == 2 and
    (.repository.storage_inference["record-vault::deposit"].helper_effects | length) >= 2' "$out/result.json"
cmp "$out/repo/scan/record-vault/record_vault.wasm" "$contract/target/wasm32v1-none/release/record_vault.wasm"
rc=0
"${cli[@]}" report "$out/repo" --require-accounting --json >"$out/gate.json" || rc=$?
test "$rc" = 3
jq -e '.accounting.status=="incomplete"' "$out/gate.json"
rc=0
"${cli[@]}" replay --offline --evidence "$out/repo" --jobs 3 --out "$out/replay" --json >"$out/replay.json" || rc=$?
test "$rc" = 3
jq -e '.status=="matched" and .provider=="offline" and .verdict=="incomplete"' "$out/replay.json"

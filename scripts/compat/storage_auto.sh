#!/usr/bin/env bash
# Check the synthetic storage example twice, then challenge the generated equations.
set -euo pipefail
home=$(cd "$(dirname "$0")/../.." && pwd)
mkdir "${1:?pass a fresh output directory}"
out=$(realpath "$1")
project="$home/examples/storage-contract"
export CARGO_NET_OFFLINE=true GIT_ALLOW_PROTOCOL=file MATHLIB_NO_CACHE_ON_UPDATE=1
invoke_srbl() {
  if [[ -n ${SRBL_BIN:-} ]]; then "$SRBL_BIN" "$@"; else python3 "$home/cli/srbl.py" "$@"; fi
}
echo '{"format":"srbl-storage-auto-v1"}' > "$out/bridge.json"
jq -n --arg manifest "$project/srbl.json" '{
  format:"srbl-pipeline-v1", packages:{"storage-contract":{ $manifest, bridge:"bridge.json" }}
}' > "$out/plan.json"
invoke_srbl pipeline --workspace "$project/contract" --plan "$out/plan.json" \
    --out "$out/run" --json > "$out/result.json"
jq -e '.packages["storage-contract"].stateful |
  length == 2 and (.[0].sha256 == .[1].sha256) and
  all(.[]; .status == "checked" and .correspondence == "open" and
    .automatic.bindings.symbol == "LIMIT" and (.automatic.theorem_types | length == 14) and
    ([.drafts[].obligations[]] | length == 11))' "$out/result.json"
folder="$out/run/stateful/storage-contract/first"
cd "$project/lean"
# A different expected storage key and a broken wrapper equation must both fail.
sed 's/encodeKey := fun _ => .symbol "LIMIT"/encodeKey := fun _ => .symbol "OTHER"/' \
    "$folder/StorageAuto.lean" > "$out/WrongKey.lean"
sed 's/let _ ← storage_contract_aeneas.set_limit_core s v; ok ()/let _ ← storage_contract_aeneas.set_limit_core s v; fail .panic/' \
    "$folder/StorageAuto.lean" > "$out/WrongStatus.lean"
for control in WrongKey WrongStatus; do
  if LEAN_PATH="$folder" lake env lean --root "$out" "$out/$control.lean" > "$out/$control.log" 2>&1; then
    echo "$control unexpectedly accepted" >&2
    exit 1
  fi
  grep -m1 "Tactic .*rfl.*failed" "$out/$control.log"
done

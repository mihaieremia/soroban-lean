#!/usr/bin/env bash
# Exercise a new consumer outside the checkout with a primed dependency cache.
set -euo pipefail
home=$(cd "$(dirname "$0")/../.." && pwd)
wheel=$(realpath -e "${1:?pass the installed srbl wheel}")
mkdir "${2:?pass a fresh consumer directory}"
cd "$2"
cp -R "$home/tests/fixtures/quota/." .
sed s/fee-split-contract/quota-policy/g "$home/experiments/wasm/fee.lock" > Cargo.lock
export CARGO_NET_OFFLINE=true PIP_NO_INDEX=1 GIT_ALLOW_PROTOCOL=file MATHLIB_NO_CACHE_ON_UPDATE=1
cli=${SRBL_BIN:?pass the installed srbl path}
"$cli" init --soroban-lean "$home" --json
"$cli" extract --out extracted --json
status=0
"$cli" scalar --inventory extracted/rust-inventory.json --operation min --endpoint allowed \
  --source policy.md --out rule --json || status=$?
test "$status" -eq 3
cp -R extracted/ContractAeneas lean/
cp rule/TypesExternal.lean lean/ContractAeneas/
cp rule/candidate.json quota.json

# Reuse only the pinned Lean dependencies. The local package is built afresh.
mkdir -p lean/.lake
ln -s "$home/examples/fee-split/lean/.lake/packages" lean/.lake/packages
python3 - "$home/examples/fee-split/lean/lake-manifest.json" <<'PY'
import json, os, sys
from pathlib import Path
src = Path(sys.argv[1])
lake = json.loads(src.read_text())
lake["name"] = "ContractAeneasAudit"
for pkg in lake["packages"]:
    if pkg["type"] == "path":
        pkg["dir"] = os.path.relpath(src.parent / pkg["dir"], "lean")
Path("lean/lake-manifest.json").write_text(json.dumps(lake))
PY
"$cli" statements --manifest quota.json --signatures rule/Signatures.lean --out locks
# Candidate lock only. The review decision must remain open on both runs.
jq '.statement_lock="locks/theorems.lock.json"' rule/candidate.json > quota.json
for pass in first second; do
  python3 -I "$home/scripts/consumer.py" "$wheel" --manifest quota.json --goals rule/goals.json \
    --technical --out "$pass" > "$pass.json"
  jq -e '.status == "satisfied" and (.claims | length == 1) and
    (.claims[0] | .review == "required" and .audit.shape == "u32_min_v1" and
      .subject.roots.allowed == "quota_policy_srbl_audit.Quota.allowed" and
      .evidence.extracted_source == "proved_under_assumptions" and .evidence.wasm_export == "open")' "$pass.json"
done
cmp first/review-draft.json second/review-draft.json

#!/usr/bin/env bash
# A two-call property stated directly in Lean over a fresh quota extraction.
set -euo pipefail
home=$(cd "$(dirname "$0")/../.." && pwd)
mkdir "${1:?pass a fresh consumer directory}"
cd "$1"
export CARGO_NET_OFFLINE=true GIT_ALLOW_PROTOCOL=file MATHLIB_NO_CACHE_ON_UPDATE=1
unset PYTHONPATH CARGO_TARGET_DIR
invoke_srbl() {
  if [[ -n ${SRBL_BIN:-} ]]; then "$SRBL_BIN" "$@"; else python3 "$home/cli/srbl.py" "$@"; fi
}
cp -R "$home/tests/fixtures/quota"/{Cargo.toml,src,tests,formal} .
sed 's/fee-split-contract/quota-policy/g' "$home/experiments/wasm/fee.lock" > Cargo.lock
invoke_srbl init --soroban-lean "$home" --json >init.json
invoke_srbl extract --out extracted --json >extract.json
cp -R extracted/ContractAeneas lean/
printf 'import Aeneas\nabbrev soroban_sdk_aeneas_shim.Env := Unit\n' >lean/ContractAeneas/TypesExternal.lean

# Share the pinned dependencies, never the generated implementation.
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

jq --slurpfile goals formal/goals.json '
  .proof="formal/Proof.lean" |
  .properties=[$goals[0].goals[0] | {id,kind,endpoints,statement,theorem:"QuotaLaw.stable"}]
' srbl.json > unlocked.json
# Derive the entire proof from the separate proposition and fresh public root.
test ! -e formal/Proof.lean
invoke_srbl prove --auto --manifest unlocked.json --property quota-stability \
  --inventory extracted/rust-inventory.json --signatures formal/Signatures.lean \
  --out derived --json > derived.json
jq -e '.status == "candidate_checked" and .strategy == "builtin"' derived.json
cp derived/candidate.lean formal/Proof.lean
invoke_srbl statements --manifest unlocked.json --signatures formal/Signatures.lean \
  --formal-goals formal/goals.json --inventory extracted/rust-inventory.json --out candidate
jq '.statement_lock="candidate/theorems.lock.json"' unlocked.json > quota.json
args=(--manifest quota.json --goals formal/goals.json --json)

# No implicit credit for a custom theorem without the explicit formal binding.
status=0
invoke_srbl check --technical "${args[@]}" --out implicit >implicit.json || status=$?
test "$status" -eq 3
jq -e '.claims[0] | .evidence.extracted_source == "open" and
       (.missing | index("unsupported_requirement_or_signature") != null)' implicit.json

status=0
jq '.properties["quota-stability"].theorem="QuotaLaw.other"' candidate/formal-spec.json > changed.json
invoke_srbl check --technical "${args[@]}" --formal-spec changed.json --out stale >stale.json || status=$?
test "$status" -eq 4
jq -e '.exit_code == 4 and .diagnostics == ["formal_spec_mismatch"]' stale.json

invoke_srbl qualify "${args[@]}" --formal-spec candidate/formal-spec.json --out qualified >qualified.json
jq -e '.status == "qualified" and (.runs | length == 2) and
       (.sha256 as $sha | all(.runs[]; .sha256 == $sha and .exit_code == 0))' qualified.json
for pass in first repeat; do
  cmp candidate/formal-spec.json "qualified/$pass/formal-spec.json"
  jq -e '.claims[0] | .id == "quota-stability" and .audit.shape == "formal_spec_v1" and
         .subject.roots.allowed == "quota_policy_srbl_audit.Quota.allowed" and
         .evidence.extracted_source == "proved_under_assumptions" and
         .evidence.wasm_export == "open"' "qualified/$pass/result.json"
done

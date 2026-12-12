#!/usr/bin/env bash
# Exercise a new consumer outside the checkout with a primed dependency cache.
set -euo pipefail
home=$(cd "$(dirname "$0")/../.." && pwd)
wheel=$(realpath -e "${1:?pass the installed srbl wheel}")
mkdir "${2:?pass a fresh consumer directory}"
cd "$2"
operation=${3:-min}
fixture=quota
package=quota-policy
endpoint=allowed
root=quota_policy_srbl_audit.Quota.allowed
inputs='[2,1]'
extra=()
shape="u32_${operation}_v1"
if [[ $operation == fee-floor || $operation == fee-ceiling ]]; then
  fixture=rounded
  package=percentage-fee
  endpoint=quote
  root=percentage_fee_srbl_audit.Payment.quote
  inputs='[1,1]'
  extra=(--denominator 10000)
  shape="u32_${operation}-10000_v1"
fi
cp -R "$home/tests/fixtures/$fixture"/{Cargo.toml,src,tests,policy.md} .
case "$operation" in
  min) other=max; observed=1; expected=2 ;;
  max)
    other=min; observed=2; expected=1
    sed -i 's/demand > limit/demand < limit/;s/10, 4), 4/10, 4), 10/' src/lib.rs
    sed -i 's/), 3);/), 7);/g' tests/wasm_endpoint.rs
    sed -i 's/smaller/larger/' policy.md
    ;;
  fee-floor) other=fee-ceiling; observed='[1,0]'; expected='[0,1]' ;;
  fee-ceiling)
    other=fee-floor; observed='[0,1]'; expected='[1,0]'
    sed -i 's|product / 10000|(product + 9999) / 10000|' src/lib.rs
    sed -i 's/rounded down/rounded up/' policy.md
    ;;
  *) exit 2 ;;
esac
sed "s/fee-split-contract/$package/g" "$home/experiments/wasm/fee.lock" > Cargo.lock
export CARGO_NET_OFFLINE=true PIP_NO_INDEX=1 GIT_ALLOW_PROTOCOL=file MATHLIB_NO_CACHE_ON_UPDATE=1
cli=${SRBL_BIN:?pass the installed srbl path}
"$cli" init --soroban-lean "$home" --json
"$cli" extract --out extracted --json
status=0
"$cli" scalar --inventory extracted/rust-inventory.json --operation "$operation" --endpoint "$endpoint" "${extra[@]}" \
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
  jq -e --arg shape "$shape" --arg endpoint "$endpoint" --arg root "$root" '.status == "satisfied" and (.claims | length == 1) and
    (.claims[0] | .review == "required" and .audit.shape == $shape and
      .subject.roots[$endpoint] == $root and
      .evidence.extracted_source == "proved_under_assumptions" and .evidence.wasm_export == "open")' "$pass.json"
done
cmp first/review-draft.json second/review-draft.json

# Test a different requirement on the very same extracted method.
status=0
"$cli" scalar --inventory extracted/rust-inventory.json --operation "$other" --endpoint "$endpoint" "${extra[@]}" \
  --source "control-$other" --out opposite --json || status=$?
test "$status" -eq 3
cp opposite/candidate.json opposite.json
check_rule() {
  local status=0
  "$cli" check --technical --manifest "$1.json" --goals "$2/goals.json" --out "$3" --json \
    > "$3.json" || status=$?
  test "$status" -eq "$4"
  cmp <(jq -S . "$3.json") <(jq -S . "$3/result.json")
}
check_rule opposite opposite refutation 1
jq -e --argjson inputs "$inputs" --argjson actual "$observed" --argjson wanted "$expected" '
  .status == "failed" and (.claims[0] |
    .review == "required" and .evidence.extracted_source == "refuted" and .evidence.wasm_export == "open" and
    .counterexample.inputs == $inputs and .counterexample.observed == $actual and .counterexample.expected == $wanted and
    .counterexample.proposition_sha256 == .subject.propositions["ScalarRule.exact"])' refutation.json
grep -F 'ScalarRule.refuted : ¬ScalarRule.exact' refutation/counterexample.log

# Keep the genuine lock untouched. Applying it to the opposite rule is stale.
jq '.statement_lock="locks/theorems.lock.json"' opposite.json > stale.json
check_rule stale opposite changed 4
jq -e '.claims == [] and .diagnostics == ["statement_lock_mismatch"]' changed.json

# Deliberately break a proof of the correct rule. No contrary result exists.
printf 'import ContractAeneas\n#check missing_lemma\n' > rule/Unfinished.lean
jq '.proof="rule/Unfinished.lean"' quota.json > unfinished.json
check_rule unfinished rule unconfirmed 3
jq -e '.claims[0] | .evidence.extracted_source == "open" and (has("counterexample") | not)' unconfirmed.json

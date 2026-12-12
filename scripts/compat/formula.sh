#!/usr/bin/env bash
# A single owner-selected arithmetic example in a fresh copy of the synthetic quota fixture.
set -euo pipefail
home=$(cd "$(dirname "$0")/../.." && pwd)
mkdir "${1:?pass a fresh output directory}"
cd "$1"
export CARGO_NET_OFFLINE=true GIT_ALLOW_PROTOCOL=file MATHLIB_NO_CACHE_ON_UPDATE=1
unset PYTHONPATH CARGO_TARGET_DIR
invoke_srbl() {
  if [[ -n ${SRBL_BIN:-} ]]; then "$SRBL_BIN" "$@"; else python3 "$home/cli/srbl.py" "$@"; fi
}
cp -R "$home/tests/fixtures/quota"/{Cargo.toml,src,tests} .
sed 's/fee-split-contract/quota-policy/g' "$home/experiments/wasm/fee.lock" > Cargo.lock
python3 - <<'PY'
from pathlib import Path
src = Path("src/lib.rs")
src.write_text(src.read_text().replace("if demand > limit { limit } else { demand }",
    "let smaller = if demand > limit { limit } else { demand };\n        smaller + demand")
    .replace("10, 4), 4", "10, 4), 14"))
test = Path("tests/wasm_endpoint.rs")
test.write_text(test.read_text().replace("&7, &3), 3", "&7, &3), 10").replace("&3, &7), 3", "&3, &7), 6"))
PY
echo 'On representable inputs, return demand plus the lesser of demand and limit.' > policy.md
echo '{"inputs":[3,7],"observed":6}' > trace.json
echo '{"inputs":[7,3],"observed":10}' > agreement.json
echo '{"inputs":[3,7],"observed":5}' > unconfirmed.json
invoke_srbl init --soroban-lean "$home" --json >init.json
invoke_srbl extract --out extracted --json >extract.json
cp -R extracted/ContractAeneas lean/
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
draft_rule() {
  local name=$1 status=0
  shift
  invoke_srbl scalar --inventory extracted/rust-inventory.json --endpoint allowed --out "$name" \
      --json "$@" > "$name.json" || status=$?
  test "$status" -eq 3
  cp "$name/candidate.json" "$name-manifest.json"
}
check_rule() {
  local name=$1 status=0
  invoke_srbl check --technical --manifest "$name-manifest.json" --goals "$name/goals.json" \
    --out "$name-report" --json > "$name-result.json" || status=$?
  test "$status" -eq "$2"
  jq -e --arg scope "$3" '.claims[0] | .review == "required" and .evidence.extracted_source == $scope' \
    "$name-result.json"
}
draft_rule nested --operation expr --formula 'add(min(x,y),x)' --observation trace.json --source policy.md
cp nested/TypesExternal.lean lean/ContractAeneas/
invoke_srbl statements --manifest nested-manifest.json --signatures nested/Signatures.lean --out candidate
jq '.statement_lock="candidate/theorems.lock.json"' nested/candidate.json > nested-manifest.json
check_rule nested 0 proved_under_assumptions
for name in trace agreement unconfirmed; do
  draft_rule "$name-rule" --operation add --observation "$name.json" --source "synthetic addition control"
done
check_rule trace-rule 1 refuted
jq -e '.claims[0].counterexample | .inputs == [3,7] and .observed == 6 and .expected == 10' trace-rule-result.json
check_rule agreement-rule 3 open
check_rule unconfirmed-rule 3 open
draft_rule automatic --operation expr --formula 'add(x,y)' --source "synthetic addition control"
check_rule automatic 1 refuted
jq -e '.claims[0].counterexample | .inputs == [0,1] and .observed == 0 and .expected == 1' automatic-result.json
draft_rule conditional --operation expr --formula 'ifle(x,y,mul(2,x),add(y,x))' --source policy.md
invoke_srbl statements --manifest conditional-manifest.json --signatures conditional/Signatures.lean --out conditional-lock
jq '.statement_lock="conditional-lock/theorems.lock.json"' conditional/candidate.json > conditional-manifest.json
check_rule conditional 0 proved_under_assumptions

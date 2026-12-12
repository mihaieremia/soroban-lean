# Qualify a property automatically

`srbl qualify` runs two fresh offline technical checks and compares their
receipts. A successful result means both runs satisfied the requested scopes
under the recorded assumptions. The command needs no reviewer or signed
decision. It leaves [historical decisions](../verification/ledger.json) and
the optional [release review process](../verification/REVIEW.md) unchanged.

## Prepare a trusted checkout

On Linux x86_64, follow the [toolchain setup](quickstart.md#prepare-the-rust-and-lean-toolchains)
and [prime the fee example](quickstart.md#prime-the-fee-example) before going
offline. For the compiled check also install `wasm-tools` 1.263.0.
From a clean checkout at the desired revision, build and install the wheel
while build dependencies are available. The wheel contains the fee example
inputs and certificate pins used by the checker.

```bash
set -eu
export SRBL_HOME="$PWD"
mkdir -p .srbl
work="$(mktemp -d "$PWD/.srbl/qualification.XXXXXX")"
bash scripts/compat/wheel.sh "$work/wheels"
(cd "$work/wheels" && sha256sum -c SHA256SUMS)
python3 -m venv "$work/env"
"$work/env/bin/python" -m pip install --no-index "$work"/wheels/srbl-*.whl
export PATH="$work/env/bin:$PATH"
srbl doctor --json
```

The build script compares wheels from the checkout and a Git archive of
HEAD. Keep the revision and `wheels/SHA256SUMS` with the results. Use the same
shell for the commands below. Each `--out` must name a new directory.

## Check the source and Wasm samples

```bash
manifest=examples/fee-split/exact-fee.json
srbl qualify --manifest "$manifest" --goals examples/verification/fee.goals.json \
  --offline --out "$work/source" --json
jq '{status, sha256, properties}' "$work/source/qualification.json"
```

For every pair of u32 inputs, the extracted computation charges the lesser
of the amount and the requested fee. Net and charged amounts sum to the input.
The `wasm_test` evidence covers sampled calls only.

## Check the restricted compiled export

```bash
python3 - "$work/fee.wasm" <<'PY'
from pathlib import Path
import sys
with open(sys.argv[1], "xb") as output:
    output.write(bytes.fromhex(Path("experiments/wasm/fee.wasm.hex").read_text()))
PY
srbl qualify --manifest "$manifest" --goals examples/verification/fee-restricted.goals.json \
  --artifact "$work/fee.wasm" --certificate experiments/wasm/certificate.json \
  --offline --out "$work/compiled" --json
```

Each check compares the supplied bytes with a fresh build and rechecks the
[Lean certificate](../../experiments/wasm/README.md). The `wasm_export` proof
covers all canonical u32 pairs in a fresh instance of the restricted protocol
28 model. It assumes the modeled vector operation, a fresh slot, sufficient
resources and production host fidelity. Invalid encodings and resource
failures fall outside this scope.

## Compare receipts

Use the top-level `sha256` in a successful `qualification.json`. This digest
binds the full review draft and stable claims, including the goals,
implementation, theorem types, evidence and assumptions. For a compiled
check, each run verifies its own Lean log digest before excluding that field
from the comparison because timings and paths vary.

```bash
expected="$(jq -er 'select(.status == "qualified") | .sha256' "$work/source/qualification.json")"
srbl qualify --manifest "$manifest" --goals examples/verification/fee.goals.json \
  --offline --expect "$expected" --out "$work/source-again" --json
```

For an independent replay, supply the corresponding 64-character lowercase
digest from the first machine to `--expect` on a separately prepared machine.
Keep the checkout, wheel, locks, tool versions, Rustup configuration, goals
and flags identical. Use the compiled receipt with the compiled command.
A digest match alone cannot establish that the machines were independent.

Exit 0 means `qualified`. Exit 1 indicates a refuted claim, 2 a tool or input
error, 3 incomplete evidence and 4 changed inputs or a receipt mismatch.
A failed check can stop qualification before the second run. Inspect
`diagnostics` and `runs` in `qualification.json`, then the available
`first/result.json` or `repeat/result.json` and stage logs. Each completed
technical check retains its own `review-draft.json` when generated.

## Compare two runners automatically

On a push, the [qualification workflow](../../.github/workflows/qualify.yml)
builds the wheel on two Ubuntu runners. Each runs the [workspace
pipeline](pipeline.md) for the fee contract, checks the restricted export
and replays [eight fee calls](../../experiments/wasm/host30/README.md)
and [twelve storage calls](../../experiments/wasm/storage30/README.md).
A final job compares six SHA-256 values for the wheel, workspace, source,
restricted export, fee observations and storage observations.
Only the digests pass between jobs. The host samples have their own digest
and do not extend the scope of the restricted export theorem.

A successful local run supplies a comparison point. Evidence of a hosted
replay requires the actual workflow results. The historical ledger tracks
its original gates separately.

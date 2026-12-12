# Check a project from a pinned wheel

Use a trusted Linux x86_64 checkout and the [pinned tools and warmed caches](quickstart.md).
The consumer runs Cargo and Lean project code. Use an isolated worker for
third-party inputs. Offline package settings do not isolate the network.

## Prepare a wheel

From a clean checkout of the exact reviewed revision, run the following.

```bash
export SRBL_HOME="$PWD"
work=$(mktemp -d)
bash scripts/compat/wheel.sh "$work/wheels"
cat "$work/wheels/SHA256SUMS"
python3 -m venv "$work/venv"
"$work/venv/bin/python" -m pip install --no-index --no-deps "$work"/wheels/srbl-*.whl
export PATH="$work/venv/bin:$PATH"
srbl --version
```

The builder compares two wheels byte for byte, using the commit timestamp
and an archive of the same Git tree. Record the full revision, build tools,
wheel and SHA-256 together. A rebuild with a different backend may produce
a different digest. Select an independently reviewed wheel digest and keep
it in protected CI settings as `SRBL_WHEEL_SHA256`. Keep the script and
the project checkout at their reviewed revisions.

## Choose a requirement

Run `srbl start --workspace . --non-interactive --json` inside the project.
Read the reported plan and select a requirement with its owner. A draft
exits 3. Complete the [contract workflow](../../cli/README.md#bring-your-own-contract)
for other properties. Here is a supported rule for the separate
[quota project](../../tests/fixtures/quota/policy.md).

The `allowed` method takes demand and limit in that order. The selected
requirement says it succeeds for every input and returns their minimum.
The CLI checks this exact result even where both inputs are zero. Selecting
`max` describes a different requirement. The owner chooses the operation.

From a new project with the same shape, a reviewed Cargo.lock, a
`wasm-regression` test and no existing verification scaffold, run the following.
Use your own endpoint name and requirement path.

```bash
set -eu
srbl init --soroban-lean "$SRBL_HOME"
srbl extract --out extracted
status=0
srbl scalar --inventory extracted/rust-inventory.json --operation min \
  --endpoint allowed --source policy.md --out rule --json || status=$?
test "$status" -eq 3
```

Inspect the goals, proposed proof and statement in `rule/`. Review the
original and extracted methods together. Check that the environment can
be interpreted as Unit and that no other external bindings are needed.
Only then install the generated files in the new scaffold.

```bash
cp -R extracted/ContractAeneas lean/
cp rule/TypesExternal.lean lean/ContractAeneas/
cp rule/candidate.json quota.json
(cd lean && lake update && lake exe cache get)
srbl statements --manifest quota.json --signatures rule/Signatures.lean --out locks
```

The proof tactic targets a direct conditional. If it fails, refine
`rule/Proof.lean` while keeping the reviewed signature fixed. Inspect
the candidate lock before adding its path to a **new** manifest.

```bash
jq '.statement_lock="locks/theorems.lock.json"' quota.json > quota-locked.json
srbl check --technical --manifest quota-locked.json --goals rule/goals.json --out technical --json
```

This scope requires a single original method with a generated root,
two u32 inputs, one u32 result, matching signatures and a checked statement
lock. The canonical signature checks that Env reduces to Unit. Review
the Rust-to-Lean correspondence, the generated code and the requirement
reference. `--source` records attribution. Keep the referenced document
under revision control and review changes to it separately. The check
does not establish an arbitrary natural-language requirement or a compiled
export. Wasm samples remain separate.

## Repeat in CI

After [independent review](../verification/REVIEW.md), retain the decision
file and configure its protected `SRBL_REVIEW_SHA256` separately. On a
primed worker, set `SRBL_HOME` to the trusted tool checkout and `WHEEL`
to the local wheel. From the consumer project, run this command.

```bash
set -eu
: "${SRBL_WHEEL_SHA256:?missing wheel digest}" "${SRBL_REVIEW_SHA256:?missing review digest}"
python3 -I "$SRBL_HOME/scripts/consumer.py" "$WHEEL" \
  --manifest quota-locked.json --goals rule/goals.json --review reviewed.json \
  --out "$RUNNER_TEMP/verification" > "$RUNNER_TEMP/result.json"
```

The runner checks the wheel digest before installation, creates a new
virtual environment, installs without an index and runs `srbl check`
offline. Use a fresh output directory for each attempt. Preserve the exit
code, JSON and output tree. Setup failures exit 2 with diagnostics on
stderr. The CLI's [exit codes](../verification/CONTRACT.md) apply after
installation. If dependencies are missing, prime both Cargo manifests
with `cargo fetch --locked` and the Lean workspace with `lake exe cache get`
before retrying on a clean worker.

For a reproducible unsigned test, set `SRBL_BIN` to the installed CLI,
`SRBL_WHEEL_SHA256` to the selected digest and run
`bash scripts/compat/scalar.sh "$WHEEL" "$work/quota"` from the tool checkout.
It uses the fee project's cached dependencies, generates a throwaway
candidate lock, repeats the check twice and compares the complete review
draft. Both runs must still request independent review.

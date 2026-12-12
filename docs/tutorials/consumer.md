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

## Check an opposite rule automatically

Suppose a proposed requirement says `allowed` must return the larger input.
In the same quota project, keep the minimum rule and its lock untouched.
Use a fresh directory for this alternative.

```bash
status=0
srbl scalar --inventory extracted/rust-inventory.json --operation max \
  --endpoint allowed --source proposed-maximum --out alternative --json || status=$?
test "$status" -eq 3
cp alternative/candidate.json maximum.json
status=0
srbl check --technical --manifest maximum.json --goals alternative/goals.json \
  --out maximum-check --json > maximum-result.json || status=$?
test "$status" -eq 1
jq '.claims[0] | {evidence, counterexample, review}' maximum-result.json
```

For this direct method, Lean computes 1 on inputs `(2, 1)` where maximum
requires 2. On a maximum implementation the minimum rule requires 1 and
the method returns 2. After an unsuccessful positive proof, the CLI tries
this single input pair on the fresh generated method. It checks the
method's defining module, the selected signature and any existing lock.
The generated Lean theorem proves the negation of the exact proposition.

Exit 1 with `extracted_source: refuted` requires a checked negation.
Inspect `Counterexample.lean`, `counterexample.log` and `result.json`.
The claim records the inputs, expected and observed values, proposition,
proof and negation digests. The positive attempt remains in `report.json`.
A draft can be refuted before a positive lock exists. A positive proof
still needs its lock. An inconclusive attempt stays open (exit 3).
Changed generated inputs or an incompatible lock return 4.

This check runs only in source-only technical mode, without a review,
artifact or certificate. It assumes the same extraction and Unit model
as the positive rule. It cannot determine which policy the owner wants.
To exercise both directions with fresh disposable workspaces, run the
following from the trusted tool checkout with the same wheel settings.

```bash
bash scripts/compat/scalar.sh "$WHEEL" "$work/minimum" min
bash scripts/compat/scalar.sh "$WHEEL" "$work/maximum" max
```

## Prove how a percentage fee rounds

The [percentage fixture](../../tests/fixtures/rounded/src/lib.rs) uses a widened
product, integer division and a checked subtraction. Both rounding directions
conserve the input. They disagree over who receives the last unit. Choose the
rule from the contract requirements before checking the implementation.

With the same pinned wheel, installed `SRBL_BIN`, digest and primed caches
as the quota example, run each direction in a new directory.

```bash
bash scripts/compat/scalar.sh "$WHEEL" "$work/floor" fee-floor
bash scripts/compat/scalar.sh "$WHEEL" "$work/ceiling" fee-ceiling
jq '.claims[0] | {audit, evidence, counterexample}' "$work/floor/refutation.json"
```

For your own initialized project, after extraction, the draft step is

```bash
status=0
srbl scalar --inventory extracted/rust-inventory.json --operation fee-floor \
  --denominator 10000 --endpoint quote --source policy.md --out rule --json || status=$?
test "$status" -eq 3
```

Follow the quota procedure for review, the external environment, signatures,
lock and technical check. Use `fee-ceiling` to round the **charged amount** up.
The supported pure method takes `amount: u32, rate: u32` in order and returns
`(net, charge)` as two u32s. The theorem requires success, conservation and
exact rounding for every amount and rate at most the selected denominator
(2 through 4294967295). Rates above that bound and host effects are outside
the claim. The proof generator targets direct u64 multiplication and division,
with a numerator adjustment of denominator minus one for ceiling.

For amount 1 and rate 1, floor returns (1, 0) and ceiling returns (0, 1).
The CLI tries this witness against the extracted method. A refutation
requires Lean to check both the observed output and the negation. A different
implementation can stay open. Inspect `first.json`, `refutation.json`,
`changed.json` and `unconfirmed.json` separately. The Wasm tests exercise
sample inputs. The universal claim applies to the extraction.

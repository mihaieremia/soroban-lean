# A2 installed-wheel replay

Run from the root of a full Git checkout on Linux. Use Python 3.10+ with venv,
GNU patch, Git, Rust 1.100.1 with the wasm32v1-none target and the tools recorded
in [summary.json](summary.json). The [installed CLI workflow](../../../.github/workflows/srbl.yml)
shows how to set PATH and AENEAS_HOME. Select Rust globally or using environment
configuration that also applies to the temporary checkouts. The workflow's
Rust pin differs from the measured toolchain. No AI provider or credentials
are needed.

Build a wheel and prepare an external working directory.

```bash
set -euo pipefail
base=c986c6be6bb3c4027ff7955de0eec63774e903a3
dest=$(mktemp -d)
git archive "$base" | tar -xf - -C "$dest"
python3 -m pip wheel --no-deps "$dest/cli" --wheel-dir "$dest/wheels"
```

With empty caches, first fetch dependencies. Only the temporary copy gets
Cargo lockfiles. The two patches encode the exact differences between the three
contract dependency graphs.

```bash
(cd examples/fee-split/lean && lake exe cache get && lake build FeeSplitAeneas)
f=tests/fixtures/baseline
cp "$f/fee.lock" "$dest/examples/fee-split/contract/Cargo.lock"
patch -s -o "$dest/examples/storage-contract/contract/Cargo.lock" "$f/fee.lock" "$f/storage.patch"
patch -s -o "$dest/examples/two-contract/Cargo.lock" "$f/fee.lock" "$f/counters.patch"
for crate in fee-split/contract storage-contract/contract two-contract; do
  cargo fetch --locked --manifest-path "$dest/examples/$crate/Cargo.toml"
done
```

Replay the frozen cases with Cargo offline. A different wheel can be supplied
to check backward compatibility. Keep the output directory new and external.

```bash
CARGO_BUILD_JOBS=6 python3 scripts/compat/baseline.py --out "$dest/run" \
  --wheel "$dest"/wheels/srbl-*.whl --jobs 3
```

Each case starts in a separate clean clone at the revision above. The first
invocation has no project build outputs. The second keeps those outputs and
writes fresh reports. Both reuse installed tools, cached crates and external
Lake packages. The runner retains raw stdout, stderr, arguments and artifacts
under the run directory. Its summary strips the run directory prefix in JSON
diagnostics. Artifact bytes sum regular files in each CLI output tree.
Durations are wall seconds for one invocation each with concurrent jobs.
Timing, log sizes and wheel archive hashes can vary across runs.

The three unedited v1 reports were byte-identical across cold and warm runs.
The runner checks their contents except tool metadata, plus lock digests,
actual Wasm bytes by SHA-256 and the exact v1 results in [errors.json](errors.json).
Of eleven attempts, six succeeded and five exercised expected failures.
The staged native failure counts toward all 63 stages. Doctor is a separate
prerequisite probe.

Fee uses the fresh dependency resolution. Its Wasm digest differs from the
historical compiled arithmetic fixture. Both single-contract runs still
require review. The suite checks the handwritten model and regression.
This baseline makes no compiled export equivalence claim.

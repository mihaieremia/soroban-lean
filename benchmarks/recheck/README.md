# Reproduce the property panel

Use the trusted checkout matching the installed wheel and the [pinned registry](../registry/README.md). Prime all three Rust toolchains and SDK dependencies, including the observation harnesses described in [Increment](../external/increment/README.md), [Capped](../external/capped/README.md) and [Governor](../external/governor/README.md). Prepare the fee Lake dependencies. Running the adapters executes project builds and tests. Use an isolated environment for third-party code.

```sh
set -eu
work=$(mktemp -d)
python3 benchmarks/registry/replay.py --cache .srbl/panel --out "$work/frozen" --build
for pass in first second; do
  status=0
  srbl bench --panel benchmarks/panel.lock.json --cache "$work/frozen" --offline \
    --out "$work/$pass" --json > "$work/$pass.json" || status=$?
  test "$status" -eq 3
done
python3 benchmarks/recheck/controls.py "$work/first"
python3 benchmarks/recheck/compare.py "$work/first" "$work/second" \
  --increment-out "$work/export" > "$work/comparison.json"
echo "$work"
```

A completed technical run exits 3 while independent approval is pending. A blocked adapter produces exit 2. Keep the scorecard and all three output directories, including logs from failed cases. A different machine can use a different cache root with `--cache`. Increment and Capped rebuild during the property run. Governor consumes the two exact release binaries built during registry replay. All three require project-specific adapters. No provider is needed. The denominator is three properties, independent of the historical translation benchmark.

The comparison checks the fixed panel, observation results, proof logs, statement digests, selected files and byte identities. It cannot establish that two runs were performed independently or that a model describes the host. A reviewer must inspect the locked requirements against the upstream references, follow the extracted roots through the bindings, check preconditions and witnesses, and record a dated decision separately.

The controls change six fields in memory and require rejection of each change.
The optional `--increment-out` step needs the [Increment checker tools](../../experiments/wasm/increment/README.md).
It reruns the restricted certificate on each observer's actual Wasm, retains both
Lean logs and reports, and compares all certificate fields except elapsed time
and log digest. Each log digest is separately checked. The original source
scorecards stay unchanged. Look for `increment_export` in the combined report.
Omit the flag for a source-only comparison. The [local replay record](../../docs/verification/status/F4.json)
links both scorecards to the common certificate. Both runs used one computer.

## Additional project trials

The project trials have separate inputs and never change the three-property denominator. Use the [owner intake](../registry/README.md#owner-project-intake) for final acceptance. The Blend replay needs a local copy with the verification branch and its base commit available. It builds a disposable checkout, compares production source directories against the base, re-extracts the amount and share helpers, compares their statement locks and runs the backstop suite. Set `SRBL_BIN` to an absolute installed executable.

```sh
SRBL_BIN="$(command -v srbl)" bash benchmarks/recheck/blend.sh ../blend-contracts-v2 .srbl/blend-run
```

See the separate [factory membership observations](factory/README.md), [Comet getter proof](comet/README.md) and [one-step lending suite](lending/README.md). The lending suite uses a different lock and case from the two-settlement pilot. The one-step result cannot close the original pilot.

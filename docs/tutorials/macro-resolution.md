# Inspect compiler-expanded SDK conversions

Run a strict repository check in a trusted, locked Cargo workspace. The
macro evidence directory for each captured contract contains five relevant
artifacts.

| File | Evidence |
| --- | --- |
| `expanded.rs` | Selected library as printed by rustc after expansion |
| `typed.mir` | Release compiler MIR for the same tracked input paths, with ordinary type checking |
| `dependencies.txt` | Locked Cargo dependency tree and enabled features for the selected target |
| `macro-resolution.json` | Fingerprints, declaration locations, implementation body spans, associated types and visible typed conversions |
| `expansion.log`, `typed.log` | Separate compiler diagnostics |

Use the implementation index to inspect a conversion without matching
source text in comments or unexpanded macro definitions. The offsets are
half-open Python string indices into `expanded.rs`. For example, from a
prepared SRBL checkout use a fresh output directory and substitute your
trusted workspace and package name.

```bash
PYTHONPATH=cli python3 - /path/to/workspace package-name /tmp/srbl-macros <<'PY'
from pathlib import Path
import sys
from srbl_core.macro_resolution import capture, validate_capture

workspace, package, output = sys.argv[1:]
out = Path(output)
result = capture(Path(workspace), package, out)
validate_capture(out, result["sha256"])
text = (out / "expanded.rs").read_text()
for item in result["implementations"]:
    if item["trait"] == "TryFromVal":
        print(item["module"], item["line"], item["sha256"])
        print(text[item["start"]:item["end"]])
PY
```

The default target is `wasm32v1-none`. Pass `target="native"` for the
compiler host, or `features=["name"]` and `default_features=False` for
a different Cargo configuration. Reuse a dedicated Cargo cache with
`target_dir=Path(...)` if desired. Each combination needs a separate
capture. Run with dependencies already cached. Cargo is frozen and uses
one build job. Build scripts and procedural macros execute local code.

## Evidence boundary

The expansion pass enables rustc's unstable pretty printer with
`RUSTC_BOOTSTRAP` scoped to the selected library name. The typed pass
runs without that setting. For Wasm metadata the capture reads the
installed Stellar CLI version and sets its SDK build flags. The release
Wasm for verification still comes from the separate Stellar build.

Each capture binds the compiler and target, approved workspace lockfile,
manifest, tracked Rust inputs, SDK and local dependency source selection,
expanded text and typed MIR. A changed input or artifact requires replay.
`validate_capture` checks stored artifacts against an independently held
receipt digest. Re-running `capture` in a fresh directory checks compiler
reproducibility. Changes in build paths, environment or generated files
can also require new evidence.

The index reports candidate implementations and visible MIR calls.
Optimizations can remove calls, and matching a Rust trait name does not
prove its semantics. The two compiler invocations may differ for
nondeterministic macros. A successful capture leaves source and host
correspondence open. Inspect the separate Lean projection proofs, their
assumptions and the unresolved conversion list before using the results.

## Composed conversion proofs

The strict workflow regenerates the ABI codecs and the conversion
templates together. It checks each declaration against the captured module,
layout and expanded source pin. For matched declarations Lean proves
concrete encoding equality, decoding equality under the declared input
conditions, readback of an encoded record, and injectivity. Both clean
builds must emit identical theorem hashes and import fingerprints.

When a validated compiler receipt is supplied, the report also records
the unique typed MIR conversion for each of the owned, borrowed and
decoding directions. Missing, ambiguous or inconsistent typed candidates
leave the affected record open. A typed match only links a signature and
body hash. It cannot establish the semantics of the optimized Rust body.

The combined theorem list includes the underlying model statements.
Exclude `model_statements` when counting additional projection theorems.
A conditional result depends on the generated template interpretation,
the field codecs and the admitted host operations. Review `assumptions`,
`diagnostics` and `unresolved` together.

# Replay generated contract codecs offline

The codec check generates Lean definitions for supported contract types and
ABI positions. It checks the generated model's conversion laws twice. Rust
macro correspondence, guest execution and production host correspondence
remain separate obligations.

## From a trusted compiled contract

From the checkout root with the pinned Lean toolchain and Stellar CLI
installed, pass the compiled Wasm path and its crate directory. Use a fresh
destination. No Lake build cache or AI provider is required.

```bash
PYTHONPATH=cli python3 -B - "$wasm" "$crate" "$out" <<'PY'
from pathlib import Path
import sys
from srbl_core.codec_replay import replay_wasm

wasm, crate, out = map(Path, sys.argv[1:])
result = replay_wasm(wasm, Path.cwd(), out, crate=crate)
print(result["status"], len(result["statements"]), result["diagnostics"])
raise SystemExit(0 if result["status"] == "replayed" else 3)
PY
```

Supply `expanded=Path(...)` to also compare the supplied compiler expansion.
The checker reads the Wasm and extracts the schema again after the Lean runs.
A mismatch prevents publication of the report. The alternative
`replay(schema, library, out)` checks a supplied schema without repeating
contract extraction. Both interfaces accept `expected`, a complete mapping
from theorem names to previously checked statement hashes, for exact replay.
Adding a generated theorem also requires a fresh lock, even if all earlier
statements still match. Inspect each stage's `checked.json` for its source
and theorem hashes when diagnosing a drift failure. Only the top-level
`report.json` indicates that the paired comparison finished.

## Read the evidence

- `report.json` records the schema fingerprint, source dependencies, actual
  Lean version, theorem type hashes, proof dependency graph digest,
  assumptions and unresolved declarations.
- `initial/CodecProof.lean` and `replay/CodecProof.lean` contain the generated
  source. Each `CodecProof.log` records the standard-axiom audit and emitted
  theorem types. Every retained statement must belong to this proof module.
- `replayed` indicates two matching, nonempty checks with no generation gaps.
  `partial` preserves successful statements alongside diagnostics. `open`
  indicates that the plan produced no theorems. Build and comparison errors
  raise an exception and leave no positive receipt.

Lean resolves imports in two isolated temporary directories. Each side
compiles its own local modules from source. Sequential packages inside one
`with codec_replay.session():` may reuse those freshly compiled dependencies
on their respective sides after checking source, object and compiler identity.
The generated contract proof is always elaborated again in each tree.
Temporary objects are discarded at the end of the session.

## Regression controls

```bash
SRBL_E2E=1 python3 -B cli/test_codec_replay.py
```

The Lean tests use a record, a map of records and an enum, check reuse in
one session and reject an unapproved axiom and a changed object file.
The [differential qualification fixture](../../experiments/codec-qualification/README.md)
checks generated codecs against native and Wasm SDK behavior. Portable controls also cover
missing audits, changed dependencies and locks, incomplete plans, and drift
between the first and final schema extraction.

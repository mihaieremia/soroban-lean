# Reusing Lean codec theorems

A strict repository run can index a complete, independently replayed codec
module in `.srbl/theorem-registry/theorems-v1.sqlite` under the SRBL checkout.
This is a local cache. Keep the run directory if you need the original
source, compiler output and both replay logs.

A matching model can supply previously recorded theorem type digests when
two contracts generate exactly the same Lean source with the same Lean
toolchain, imported files and assumptions. The runner compares those pins
against the two new Lean runs. It derives the proof source from the current
contract each time. It never executes a proof from the SQLite file.

The SDK implementation has a separate identity. Each index entry binds
the macro capture, compiler version, compilation target, enabled features,
SDK version, expansion, generated module, theorem type, imported source
digests, assumptions and log digests. A missing host version appears as
`unverified-model-only`. The Lean audit checks the allowed axioms. The
registry checks the audited statement list and dependency records agree
between runs. A partial codec replay, changed imports or stale macro
fingerprint prevents publication.

## Inspect a proof dependency graph

From the checkout, set `RUN` to a strict repository output directory. Select
a package whose `registry` field has entries. The example uses its first
indexed package.

```bash
PYTHONPATH=cli python3 -B - "$RUN" <<'PY'
import json
from pathlib import Path
import sys
from srbl_core.theorem_registry import snapshot

root = Path(sys.argv[1])
report = json.loads((root / "correspondence/report.json").read_text())
package = next(row for row in report["packages"].values() if row.get("registry"))
rows = snapshot(Path(".srbl/theorem-registry"), package["registry"])
for name, row in rows.items():
    print(name, row["statement_sha256"])
    print("Other indexed lemmas", row["dependencies"])
    print("Imported Lean constants", row["imported_constants"])
    print("Assumptions", row["assumptions"], row["inherited_assumptions"])
PY
```

Lean follows proof terms and theorem types through local definitions to
other generated theorems and to imported constants. Imported modules are
pinned as complete files. A direct reference to a constant does not establish
Rust implementation correspondence. Other registry clients that do not
emit dependency records have `imported_constants = null`.

To compare two snapshots use
`srbl_core.theorem_dependencies.invalidate(before, after)`. It reports
changed and removed entries, missing prerequisites, cycles and affected
dependents. A clean comparison only makes the candidate eligible for replay.
The registry never discharges SDK, Wasm or production host obligations.

## Test locally

```bash
python3 -B cli/test_theorem_dependencies.py
LEAN_NUM_THREADS=1 python3 -B cli/test_theorem_registry.py
```

The second command requires the checkout's built `SorobanLean.ProofAudit`
module. It runs Lean twice and verifies that a different Rust profile can
match the same model pins while receiving separate implementation entries.

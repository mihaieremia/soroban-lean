# Recover a build or a scoped translation

In the hybrid workflow, automatic repair retries the workspace scan on
a disposable copy when inventory fails. The scan still needs a trusted
Cargo project and a populated offline toolchain. Build scripts execute
locally. Leave `CARGO_TARGET_DIR` unset to use a fresh target in the copy.

A failed inventory keeps its diagnostics. The repair report records the
input digest, actions and failures in `build-repair/repair.json`. A successful
retry permits the next stage to run. The verifier still checks each requested
claim independently.

## Allowed actions

- **fresh-target** copies the locked workspace without its root `target`,
  `.git` and `.srbl` directories, or the repair output. It retries the
  original operation without carrying over the failing cache.
- **build-import** resolves one missing
  `target/wasm32v1-none/release/<library>.wasm` to a unique workspace
  cdylib. It uses Stellar CLI for Soroban SDK packages and Cargo for
  ordinary libraries. Both builds run offline with the supplied lockfile
  and record the generated Wasm digest before retrying.
- **scope-root** is available through the Python helper below. It retries
  Aeneas for an exact Rust function after reproducing a crate translation
  failure. Charon must still provide the original call graph. The selected
  function and all reachable static calls must retain their Rust paths,
  source spans and edges, have bodies and link to unique Lean declarations.
  The evidence covers that function only. A contract proof still needs
  independent dispatcher and translation review.

Offline runs choose a deterministic action. An enabled provider can select
an allowed action or abstain. Its packet contains only fixed categories and
actions. The provider cannot supply source edits, commands or compiler
options. An offline replay can read a previously recorded selection.

Unsupported lock changes, unavailable dependencies, unresolved calls,
symlinked inputs and unverified source changes remain open. The checker
compares file hashes and permissions in both trees before accepting a
recovery. This tests workspace identity under the build assumptions. Compiler
behavior and arbitrary build-script dependencies outside the workspace
remain external assumptions.

## Reproduce the controls

Use the [primed toolchain](quickstart.md) from the repository root.
The portable tests need Python. The second command also uses Cargo,
the wasm32v1-none target and the pinned Charon and Aeneas binaries.

```bash
PYTHONPATH=cli python3 cli/test_build_repair.py -v
SRBL_REPAIR_E2E=1 PYTHONPATH=cli python3 cli/test_build_repair.py -v
```

The integration fixtures exercise a stale target, a missing sibling Wasm
import and an unrelated floating-point function that blocks Aeneas. Recovery
of the integer method succeeds. Selecting the unsupported function itself
still fails.

For a separate diagnostic of one public Rust function, call the helper from
a checkout with `PYTHONPATH=cli` and choose a fresh output directory.

```python
from pathlib import Path
from srbl_core.build_repair import recover_translation

result = recover_translation(Path("sample"), Path("repair-output"),
                             package="sample", root="sample::double")
print(result["status"], result["diagnostics"])
```

Read `attempt-1/translation.json` for both extraction attempts and the
call-graph fingerprint. The helper leaves source correspondence open and
never modifies the original Rust files or awards a proof.

## Conditional endpoint wrappers

After exact translation retries, a blocked method with local helper calls
can still yield a conditional Aeneas definition. This diagnostic leaves the
original endpoint verdict and blockers intact. It never supplies a proof
candidate. If the scanner already produced a conditional codec translation,
the driver skips this broader abstraction.

The driver runs locked Cargo in the original workspace, retaining generated
build prerequisites. It checks workspace input hashes before and after the
retry. Charon selects the original SDK dispatchers and can treat direct
helpers and SDK conversion methods as opaque. The driver attempts at most
three batches per package, sharing a 60-second command budget. It rejects
ambiguous roots, changed dispatcher edges, differing direct calls and
definitions that cannot be linked uniquely to the complete Rust source span.

Inspect `translation-repair/<package>/boundary/report.json` in the run
directory. Each successful entry links to a batch containing the generated
Lean source and lists opaque helpers, external functions, unresolved calls
and assumptions. The declaration hash identifies a generated definition.
This does not establish that its callees are modeled, that the resulting
module type-checks, or that the Rust program satisfies a property.

Run the synthetic wrapper control from the repository root with

```bash
SRBL_REPAIR_E2E=1 PYTHONPATH=cli python3 -m unittest cli/test_boundary_translation.py
```

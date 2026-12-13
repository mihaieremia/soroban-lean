# Check extracted functions against all exports of a compiled contract

From the repository root, use the toolchain for [checked arithmetic](../checked/README.md)
plus Node.js. The output directory must be new.

```sh
python3 experiments/wasm/translation/test_check.py
python3 experiments/wasm/translation/check.py --controls --out .srbl/translation-first
```

The default run builds [five functions](Fixture.rs) in the quota fixture with its
protocol 28 lock. It invokes Stellar CLI, validates the Wasm with wasm-tools,
enumerates all function exports using Node's module reader, and extracts
the same Rust source with SRBL, Charon and Aeneas. Lean checks the named
function indices and body bytes against the loaded artifact by definitional
equality. It then proves that for every canonical U32 input pair the extracted
method succeeds and the restricted Wasm interpreter returns its encoded result.
The control changes a compiled AND to OR, validates the modified module and
requires the corresponding Lean theorem to fail.

Use a separate trusted standalone project with a locked Cargo manifest, sources
under `src` and optional `tests` via the following command.

```sh
python3 experiments/wasm/translation/check.py --project "$PROJECT" --out "$OUT"
```

Each function export must have an unambiguous extracted public method of the
same name with an unused environment and two U32 arguments. See
[Translation.lean](Translation.lean) for the accepted module layout, exact tag
checks, instruction and immediate set. The launcher accepts no host imports or
start function. It handles multiple exports, varying names, body lengths and
function indices. The tactic covers integer selection and bitwise expressions.
A failed tactic, missing function, unsupported operation or failed control
leaves the run incomplete. See `report.json`, `Proof.lean` and `replay.log` in
the output directory. Reports describe this local build and are unsigned.

The result assumes correct source extraction, the unused environment shim,
the build and validation tools, the byte loader and Lean. The interpreter
models canonical inputs after successful instantiation with sufficient
resources. It omits host effects, general control flow, malformed argument
handling, gas and general Wasm machine equivalence. Each result concerns
one freshly compiled artifact. No universal compiler theorem is claimed.

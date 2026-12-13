# Check extracted functions against all exports of a compiled contract

From the repository root, use the toolchain for [checked arithmetic](../checked/README.md)
plus Node.js. The output directory must be new.

```sh
python3 experiments/wasm/translation/test_check.py
python3 experiments/wasm/translation/check.py --controls --out .srbl/translation-first
```

The default run builds [twelve functions](Fixture.rs) in the quota fixture with its
protocol 28 lock. It invokes Stellar CLI, validates the Wasm with wasm-tools,
enumerates all function exports using Node's module reader, and extracts
the same Rust source with SRBL, Charon and Aeneas. Lean checks the named
function indices and body bytes against the loaded artifact by definitional
equality. For every canonical U32 input pair each theorem proves either
a matching return or a Wasm trap paired with the specific Aeneas arithmetic
error for that instruction. The generated `admitted` and `trap_iff_failure`
lemmas rule out unsupported execution as a successful proof and establish
the exact trap condition.

The five original functions exercise selection and bitwise operations. The
remaining functions use ordinary Rust addition, subtraction, multiplication,
division, remainder and unsigned shifts with overflow checks enabled in the
release profile.
Division and remainder compare the widened divisor with zero before the
unsigned 32-bit operation. Their only possible trap on canonical inputs
corresponds to `divisionByZero`. For both shifts Lean proves that comparing the
full tagged argument with 137438953472 implements the Rust count check. Counts
of 32 and above map to `integerOverflow`. For valid counts Wasm masks the
shift amount modulo 32, left shifts truncate the high bits, and unsigned
right shifts fill with zeros. The decoder accepts exact
checked instruction sequences and checks their branch depths, local types,
function indices, panic helpers, formatter and terminal `unreachable`. The
interpreter summarizes these recognized instruction blocks with bit-vector
operations. It observes trap versus return, omitting partial memory writes
and panic diagnostics. A different panic layout requires new decoder rules.

The optional controls run the built module on Node.js for 144 boundary pairs
per arithmetic export, with a fresh instance per call. They independently
check exact return words and arithmetic traps. They also require rejection
of four validated module changes. One replaces AND with OR, breaking the mask
theorem. The second replaces `i32.div_u` with `i32.rem_u`, retaining the same
trap condition while changing the result of successful calls. The third
swaps the two admitted shift opcodes, which preserves the count check while
breaking both result proofs. The fourth replaces the terminal unwind instruction with a no-op,
putting the call graph outside the accepted fragment.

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
function indices. The tactic covers integer selection, bitwise expressions and
the supported checked binary arithmetic operations.
A failed tactic, missing function, unsupported operation or failed control
leaves the run incomplete. See `report.json`, `Proof.lean` and `replay.log` in
the output directory. Reports describe this local build and are unsigned.

The result assumes correct source extraction, the unused environment shim,
the build and validation tools, the byte loader and Lean. The interpreter
models canonical inputs after successful instantiation with sufficient
resources. It omits host effects, general control flow, malformed argument
handling, gas and general Wasm machine equivalence. Each result concerns
one freshly compiled artifact. No universal compiler theorem is claimed.

## Replay typed overflow requirements

Run `bash experiments/wasm/translation/overflow.sh .srbl/overflow-fresh` from
the repository root. This offline workflow builds five exports from the
fixture and checks the guarded failure claims in [overflow.json](overflow.json)
first on the extracted Rust, then on the scanned Wasm. It checks addition
and multiplication above U32.max, subtraction below zero and unsigned shifts
by at least 32. The guards use mathematical integers. A proof for an overflow
region makes no additional assertion about the contract's behavior outside
that region.

The script requires a replayed source claim for each selected endpoint,
then transfers the claims in three parallel workers. The production samples
check the public Wasm host error class only. See the [coverage guide](../../../docs/READING_COVERAGE.md)
for the interpreter assumptions and the separate host evidence scope.

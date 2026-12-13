# Production x.3 registration, dispatch order and return conversion

This component uses the [frozen boundary](../BOUNDARY.md). From the repository
root with cached dependencies, the bridge built and the pinned tools in
`AENEAS_HOME`, choose a fresh directory.

```sh
python3 -B experiments/universal/dispatch/check.py --out .srbl/x3-dispatch
python3 -B experiments/universal/dispatch/controls.py .srbl/x3-dispatch
```

The runner rebuilds four Charon inputs. It checks the registry source,
normalized LLBC (only destination options discarded), generated Lean files
and elaborated claim types. All jobs use locked offline Cargo and two
build workers. The registration, callback and relative conversion use the
original host lock. The conversion wrapper names soroban-wasmi 29.0.0 as a
direct dependency so it can name the existing Value type. Its lock changes
only that root dependency list.

## Evidence

* The production `HOST_FUNCTIONS` initializer contains 202 entries before
  protocol filtering. Slot 4 contains the unique x.3 key, no protocol bounds
  and zero guest arguments. The projection resolves its closure pointer,
  follows the call_once, call_mut and call adapters and checks both literal
  strings and the dispatch function passed to Wasmi's func_wrap. Lean checks
  the resulting tuple against an independently written constant.
* The structured `get_ledger_sequence` callback body comes from the production
  macro expansion in vm/dispatch.rs. The projection follows all ordinary
  branches, including potentially infeasible ones, to a return. Lean proves
  that all 127 paths (31 distinct call sequences after projection) obey the
  phase order in [Order.lean](Order.lean). This includes both trace hooks,
  both exits during fuel handling, the error escalation branch and failures
  before refill. The report lists direct call sites before phase filtering.
* [Word.lean](Word.lean) checks every 32-bit sequence number through the
  production conversion from u32 to U32Val, the two relative conversion
  methods and WasmiMarshal for U32Val and Val. The result is Wasmi I64
  with exactly the bits of `SorobanLean.Host.Value.fromU32`. Host type, host
  error type, trap type and error conversion are arbitrary. Relative conversion
  always succeeds for this type and never uses the error conversion.

## Trust and remaining work

Trust includes Rust and Charon extraction, Aeneas and its primitive semantics,
the source and control-flow projection in [project.py](project.py), and Lean.
For the relative conversion extraction, only the two structured U32Val method
bodies are selected as local roots. Other bodies are made opaque before
Aeneas. The selected generated definitions are linked to the concrete
WasmiMarshal implementation and abstracted over the external types and error
conversion. Aeneas leaves an opaque NonZeroU32Inner in unrelated Wasmi
reference variants. The runner uses a nonzero U32 subtype there. Its contents
are never inspected by the proved functions.

The normal-path projection skips assignments, storage lifetime statements,
drops, unwind edges and core conversion and Result helpers. It does not show
which branches match specific results or whether each branch is reachable.
Registration consumption by the linker and the production callback's input,
state, borrow, error, tracing, check_env_arg, metering and rollback semantics
remain separate obligations. These results confer no complete import credit.

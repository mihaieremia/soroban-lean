# Production host import evidence

The first target is [x.3 get_ledger_sequence](BOUNDARY.md). A partial proof
never increments the import count. Each run needs a fresh directory, the
locked local Cargo cache, the pinned Aeneas and Charon in `AENEAS_HOME`,
and the project's Lean dependencies. All tools run offline.

```sh
out=.srbl/x3-run
rc=0
python3 -B experiments/universal/run.py --out "$out" || rc=$?
case "$rc" in 0|3) ;; *) exit "$rc" ;; esac
python3 -B experiments/universal/test_run.py "$out"
python3 -B experiments/universal/replay/test_check.py
```

Exit 3 means the checks completed and production obligations remain open.
Exit 0 requires closed coverage. A failed component prevents publication
of a fresh aggregate. Inspect `report.json` for component assumptions and
`replay/report.json` for all 200 import rows, the registry and proof duties.
The [independent replay](replay/README.md) alone computes coverage. The
additional reports supply component evidence without changing those rows.

## How to read the evidence

- [Extraction](body/README.md) and [state](state/README.md) cover the ledger
  accessor, shared borrow and its busy, missing and readable cases.
- [Dispatch](dispatch/README.md) covers registration, normal branch order and
  wire conversion. The [result proof](arg/README.md) connects these to the
  getter and checks the actual word through validation and conversion.
- The [trace gate](trace/README.md) is evaluated at entry and again on return.
  Entry hooks can affect the ledger. The general result theorem uses the
  ledger at read time. A stronger initial-state theorem requires preservation.
- [Metering](meter/README.md) and [fuel transfer](meter/flow/README.md) cover
  extracted primitives and projected cost tracking. Shared writeback and
  caller/store access remain separate from value computation.
- [Failure](failure/README.md) covers projected diagnostic, escalation and
  event rollback paths. A trap alone does not establish restored state.
- The [simulation](refinement/README.md) retains remaining phase obligations.
  The [family inventory](family/README.md) prepares similar getters and marks
  opaque calls. Neither artifact supplies a complete callback certificate.

## Trust boundary

The tools rely on the pinned build, Rust frontend, Charon, Aeneas and Lean
kernel. Each specialized projection describes additional assumptions. An
axiom audit checks Lean terms, not the correctness of a translation pass.
Each production result requires the representation, callback binding,
resource and observation proofs specified in the frozen boundary. Sampling
and projected normal execution cannot supply missing cases.

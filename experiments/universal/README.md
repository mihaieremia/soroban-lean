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
of a fresh aggregate. Read `summary.md` for the duty-by-duty status and blockers. Inspect `report.json` for component assumptions and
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
  extracted primitives and projected cost tracking. The [combined proof](delivery/README.md)
  tracks shared budget writes and fuel even on failure. [Store access](store/README.md)
  and [host field effects](frame/README.md) have separate proof obligations.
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

## Branch classification

[Outcome.agrees](outcome/Outcome.lean) checks both directions of the
success classification. The observations come from the projected schedule.
The [selection proof](selection/README.md) supplies the dispatch program
and the [delivery proof](delivery/README.md) supplies the caller, meter,
trace and return semantics. The final check uses only the delivery modules
just built by the parent run. It rejects a reversed refill condition.

The report counts distinct pinned Lean statement names across the registry
components and the additional component replays. The count excludes repeated
checks of upstream statements and includes conditional theorems. It measures
proof artifacts. It gives no percentage of production coverage.

## Projected execution and proof dependencies

The [typed program](operands/README.md) follows the pinned callback's
operands and guard values. [Dataflow](dataflow/README.md) connects this
program to the phase schedule. The [machine](representation/README.md)
resolves the caller's store and host allocation. [Correspondence](correspondence/README.md)
and [evaluation](evaluation/README.md) combine those results with extracted
primitive computations. The aggregate lists the conditional root and
its pinned theorem dependencies under `proof_graph`. Separately replayed
statements do not become part of a production certificate.

All three budget accesses use an exclusive borrow, including the remaining
fuel read. The replay rejects a change allowing a shared refill borrow, a
return replaced by zero, an omitted dispatch charge, and an off-by-one
final host count.

## Contract data footprint

The separate [ledger access replay](ledger_access/README.md) follows six
production contract-data and TTL methods to their enforcing footprint
guard. It checks the permission decision, metered map lookup and two
MemCpy charge inputs. Comparison and budget effects remain parameters.
Run it separately from the x.3 aggregate. The component adds no complete
imports to the production correspondence count.

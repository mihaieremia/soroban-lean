# x.3 diagnostic buffer insertion

Run from the repository root after replaying writeback, delivery and escalation
in the same bundle. Set AENEAS_HOME to the pinned installation.

```sh
python3 -B experiments/universal/eventpush/check.py \
  --bundle .srbl/universal/combined-v3 \
  --out .srbl/universal/eventpush/clean
```

The runner extracts the production host 30.0.1 InternalEventsBuffer.record
closure on x86_64 Linux. The normal diagnostic route calls that closure
inside the debug gate. The projection checks its early exit, captures,
tuple tag and push, along with the nested charge chain. It reads declared
sizes from the pinned declarations. The tuple uses 40 + 1 + 8 declared
bytes. The first copy concerns the 24-byte vector, followed by one 49-byte
allocation and one 49-byte copy. Each charge has one iteration and a present
input. These are metering requests. The configured rates determine actual cost.

InputCost proves the translated BudgetImpl transition for arbitrary present
inputs. EventMeter specializes the upstream writeback projection to that
input. EventPushProof proves short-circuit evaluation using the post-charge
heap even on failure. Its insertion theorem specializes Escalation.adapt
to EventPush.hooks. On success exactly one typed diagnostic is appended.
On failure the journal stays unchanged. Every previous index retains its
payload in either case. Other stages are delegated to the supplied operations.

The report records seven theorem type digests. Two LLBC mutations replace
the push and change the first cost helper. Two Lean controls claim a 48-byte
allocation or a missing prior entry. All four must fail.

## Trust boundary

This conditional component relies on the parent builds and their trusted
tools, including authentic upstream oleans. The script checks parent report
pins and hashes the generated specialization. Use clean replay to establish
the parent evidence. The structural projector, pinned declaration identity,
trait resolution, size specialization and interpretation of Rust primitives
remain trusted. The proof assumes normal allocation, valid layouts, successful
Vec.push with list append semantics and budget aliases referring to the
supplied live allocation. It starts at the insertion stage. It assumes the
outer gates supply the actual event inputs, sampled contract and heap.
It does not prove subsequent rollback, externalization or a whole import.

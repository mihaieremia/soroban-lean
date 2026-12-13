# x.3 internal diagnostic and trap construction

Run after a fresh delivery and diagnostics replay. Use a new output directory.

```sh
python3 -B experiments/universal/escalation/check.py \
  --bundle .srbl/universal/combined-v3 \
  --out .srbl/universal/escalation/fresh
```

By default the delivery objects in that bundle are trusted build inputs. Add
`--rebuild-delivery` to compile delivery and its Lean dependencies again.
The runner always rebuilds diagnostics and the new projection and proofs.
It checks the pinned host source files, normalized LLBC, generated modules
and theorem type digests. Three source mutations must fail extraction.
Lean must also reject the wrong topic word.

The projector reads the ledger messages from the checked borrow flow,
the escalation text from production dispatch LLBC and the symbol from the
production diagnostic closure. It requires the reviewed Rust expression
shapes for empty arguments, ordered topics, string construction, current
contract ID and event insertion. This source projection is trusted.

`Escalation.report` covers the two reachable Context/InternalError cases.
Its extension to other callback inputs serves only to totalize the interface.
`Escalation.raiseTrap` reconstructs a fresh error with the incoming error
word and no debug snapshot. Internal diagnostic recording can still succeed.
`emitted` gives the event and state after all three debug gates, borrow,
construction and charge succeed. The initial successful-call flag precedes
any outer failure marking. `extracted` relates the constructor to the
diagnostic projection for all stage outcomes.

`reports` and `raises` reduce correspondence to primitive operations on
the non-ledger state. Hooks observe the frame, including its borrow flag.
They must implement the actual debug gates, costs, event borrowing, retained
contract ID, append and cleanup. The successful value conversions are
assumed faithful. Nested diagnostics, event externalization, later failure
marking and rollback remain separate obligations. This component grants
no import certificate.

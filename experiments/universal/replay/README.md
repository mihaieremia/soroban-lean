# Protocol 30 callback evidence replay

Run from the repository root with Python 3.11+, the locked Linux x86_64 Rust
and Lean tools, Charon and Aeneas in `AENEAS_HOME`, the local Lean bridge
dependencies and the cached Cargo sources and crate archives.

```sh
python3 -B experiments/universal/replay/test_check.py
work=$(mktemp -d)
rc=0
python3 -B experiments/universal/replay/check.py --out "$work/replay" || rc=$?
test "$rc" = 3
jq '.coverage, (.imports[] | select(.id == "x.3")), .evidence' "$work/replay/report.json"
```

A new output directory is required. Exit 3 means the registered evidence
replayed and at least one production import is open. Exit 0 requires all 200
complete. Other nonzero exits indicate failed checks or missing prerequisites.
Treat a missing report as a failed run. Never use an existing directory to
infer the outcome of a different run.

## Scope of the count

The [frozen boundary](../BOUNDARY.md) determines what qualifies. The reviewed
[registry](pins.json) has no closed production entry. The x.3 component proofs
include an extracted getter with a parameterized accessor, a conditional borrow
schedule, a projected trace decision, a phase composition lemma and the
conditional getter-to-borrow composition. Their assumptions and open duties
are available in the report. Independent replay of these facts leaves
**0 of 200** complete. A duty marked `conditional` has only partial evidence.
An `open` duty has no replayed component in this registry. Other experiments
may have additional partial evidence.

1. Reconstruct the x86_64 Cargo dependency graph using the host lock, default
   features and offline metadata. Compare every selected dependency file with
   its checksum-verified crate archive before and after the proof runs.
2. Enumerate the protocol 30 production ABI from the locked common crate,
   excluding test-only and out-of-protocol functions. Reject missing,
   duplicate or stale import signatures. Keep references from the model
   index as metadata only.
3. Rebuild the audit module and elementary model dependencies. Run each
   pinned producer in a new directory. Import the emitted Lean modules in
   separate processes, traverse the dependencies for unsupported axioms and
   compare the exact elaborated statement hashes with the replay registry.
   Changes to the registered runners or their pin sets invalidate replay.
4. Require the actual parameterized `Sequence.compose` to fail the closed
   certificate check. Lean also tests rejection of a missing proof link, a
   conditional statement and an unsupported axiom in a separate synthetic
   module. No synthetic module is imported into a production proof.

The separate Python tests mutate the original source lock, the crate
contents, the ABI, the import set and the list of required duties. They also
compile a universally quantified Lean statement, replace it with a proof
of a single instance and check that the weaker theorem is rejected despite
passing Lean. Existing destinations and missing proof modules are rejected.

## Adding a reviewed certificate

Only the checked-in `linked` registry can supply candidates. The command
accepts no certificate paths or external result files. A future entry needs
a fresh producer, its input pins, a concrete ABI and reviewed observation
boundary, a frozen closed `SorobanUniversal.Agreement` theorem, seven named
duty proofs, exact type digests, explicit trusted assumptions and no open
obligations. The Lean gate requires those theorem names in the root proof
dependency graph. The count is per distinct registered import. A generic
family proof does not grant credit to other names.

The lock, registry, build tools, Lean kernel, Aeneas bridge and each
producer's documented extraction assumptions are trust inputs. Hash and
proof-link checks detect drift. Reviewing that a proposed concrete statement
uses the actual registered implementation and observes every mandatory
effect still requires semantic review before freezing its pins.

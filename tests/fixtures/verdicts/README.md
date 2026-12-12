# Verdict fixtures

Run from the repository root with the pinned Lean toolchain. Supply an absolute installed command path for the full check. The wheel needs the primed fee workspace and offline toolchain described in the verification guide.

```sh
SRBL_BIN=/absolute/path/to/venv/bin/srbl \
  SRBL_VERDICTS_OUT="$(mktemp -d)" CARGO_BUILD_JOBS=6 \
  python3 -m unittest discover -s cli -p test_verdicts.py -v
python3 cli/test_review.py
```

The arithmetic test compiles the specification and repository proof auditor into an empty import directory. It then uses those same imports a second time. Every proof attempt is elaborated again in its own module. The independent specification fixes the subject before the attempt. Only the local theorem of exactly the required type, audited for standard axioms, supplies model evidence. The description in `candidate.json` is present in every run and supplies no verdict.

| Exercise or check | Expected exit |
|---|---|
| Addition by one equals successor | 0 technical |
| Failed tactic, admitted term, missing proof or unrelated inequality | 3 |
| Checked negation of the claim that adding one leaves every natural number unchanged | 1 |
| Installed fee source proof and sampled Wasm, technical scope | 0 |
| Same proof without independent approval | 3 |
| Mismatched requested artifact | 4 |
| Removed test requirement or unsupported whole export | 3 |

The arithmetic harness exercises the production verdict policy and report writer. Its checked negation is a fixture for the model scope. It establishes nothing about a Soroban endpoint. The installed command separately exercises the real fee consumer. The review tests cover acceptance of a synthetic pinned decision, rejection of self-review and dependency changes. No real approval is created by these fixtures.

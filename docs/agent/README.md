# Advisory sessions

Run `srbl assist --manifest examples/fee-split/exact-fee.json --property exact-fee --out .srbl/preview --json` to preview all five prompts. The default uses zero provider calls. Drafts are advisory text. Translation, elaboration and proof checking still run through extract, statements and verify. No stage can approve a claim.

Use a new directory and `--fixture responses.json` for deterministic local drafts. Supply a JSON object with draft, translation, formalization, proof and review text. With explicit provider selection the same prompts contain the selected manifest property. Only use this with permission to send that property. A maximum of ten calls per session, a per-request timeout and payload limits constrain usage. The call budget defaults to zero. Provider billing is external and the adapters cannot enforce a currency limit. Use local mode for a hard zero-cost budget.

After cancellation or failure, repeat with the same options and `--resume`. Each provider call consumes budget before dispatch. Completed stages remain in place. A changed manifest or different provider requires a new directory. A session is local working data and cannot serve as verification evidence.

## Frozen local proof attempts

Supply `srbl prove` with `--signatures`, `--frozen review-draft.json`, a locked manifest, a template replacing a single proof line with `srbl_hole` and one or more local `--candidate` JSON tactic arrays. A frozen packet fixes the technical target. Even an unsigned packet can be used to explore tactics. This grants no release approval.

The checker compares the elaborated type, regenerates the source, runs native and Wasm tests again, checks the scratch proof in a new Lean process and compares the subject and dependency inputs. Only the proof file may change. The output remains a candidate. Keep the existing proof until the change has been reviewed. To exercise the fee fixture from the installed wheel set SRBL_BIN and run `python3 scripts/compat/repair.py --packet /path/to/review-draft.json --out /new/path`.

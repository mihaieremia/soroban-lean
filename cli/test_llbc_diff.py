"""The LLBC differential gate: what counts as lost, gained or equal."""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent / "evals"))
import llbc_diff  # noqa: E402

SET = dict(kind="storage", op="set", storage="persistent", key="DataKey::Balances", type="i128", arg=None)
GET = dict(SET, op="get")
AUTH = dict(kind="auth", op="require_auth", arg="from")


def row(status="drafted", drafts=(), effects=None):
    return dict(status=status, drafts=[dict(id=f"state-{o}-1", operation=o, status=s) for o, s in drafts],
                effects=effects)


class Diff(unittest.TestCase):
    def test_identical_is_clean(self):
        r = row(drafts=[("storage_frame", "checked_under_model")], effects=[GET, SET, AUTH])
        self.assertEqual(llbc_diff.diff_endpoint(r, dict(r)), dict(lost=[], gained=[]))

    def test_missing_llbc_result_is_lost(self):
        self.assertEqual(llbc_diff.diff_endpoint(row(effects=[SET]), None)["lost"], ["no LLBC result"])
        self.assertEqual(llbc_diff.diff_endpoint(dict(status=None, drafts=[], effects=None), None)["lost"], [])

    def test_weaker_status_is_lost(self):
        d = llbc_diff.diff_endpoint(row("drafted"), row("unsupported_effects"))
        self.assertEqual(d["lost"], ["status drafted -> unsupported_effects"])
        d = llbc_diff.diff_endpoint(row("unsupported_effects"), row("drafted"))
        self.assertEqual((d["lost"], d["gained"]), ([], ["status unsupported_effects -> drafted"]))

    def test_unsettled_draft_is_lost(self):
        text = row(drafts=[("storage_reconciliation", "refuted_under_model")])
        llbc = row(drafts=[("storage_reconciliation", "open")])
        self.assertEqual(llbc_diff.diff_endpoint(text, llbc)["lost"],
                         ["draft storage_reconciliation settled -> open"])
        self.assertEqual(llbc_diff.diff_endpoint(text, row())["lost"],
                         ["draft storage_reconciliation settled -> missing"])

    def test_effects_compare_as_multisets(self):
        d = llbc_diff.diff_endpoint(row(effects=[GET, SET, SET]), row(effects=[SET, GET, AUTH]))
        self.assertEqual(len(d["lost"]), 1)
        self.assertIn('"op": "set"', d["lost"][0])
        self.assertEqual(len(d["gained"]), 1)
        self.assertEqual(llbc_diff.diff_endpoint(row(effects=[SET]), row(effects=None))["lost"], ["no LLBC effects"])

    def test_stub_arm_flags_every_text_result(self):
        text = dict(endpoints={"p::a": row(effects=[SET]), "p::b": dict(status=None, drafts=[], effects=None)})
        rows = llbc_diff.compare(text, dict(stub="no flag", endpoints={}))
        self.assertEqual(rows["p::a"]["lost"], ["no LLBC result"])
        self.assertEqual(rows["p::b"]["lost"], [])
        summary = llbc_diff.summarize({"c": dict(endpoints=rows, llbc_note="stub")})
        self.assertEqual((summary["lost_endpoints"], summary["exit_code"]), (1, 1))


class Collect(unittest.TestCase):
    def test_reads_statuses_and_state_drafts(self):
        import json, tempfile
        repo = dict(storage_inference={"m::rebalance": dict(status="drafted", diagnostics=[])},
                    advisory=[dict(id="state-storage_reconciliation-abc", entrypoints=["m::rebalance"],
                                   status="refuted_under_model", description="d"),
                              dict(id="flow-storage-1", entrypoints=["m::rebalance"], status="open")],
                    accounting=dict(obligations=[dict(id="state-storage_reconciliation-abc",
                                                      predicate=dict(operation="storage_reconciliation"))]))
        with tempfile.TemporaryDirectory() as d:
            Path(d, "repository.json").write_text(json.dumps(repo))
            out = llbc_diff.collect(Path(d))
        r = out["endpoints"]["m::rebalance"]
        self.assertEqual(r["status"], "drafted")
        self.assertEqual([(x["operation"], x["status"]) for x in r["drafts"]],
                         [("storage_reconciliation", "refuted_under_model")])


class Canonical(unittest.TestCase):
    def test_text_effects_records(self):
        import llbc_effects_dump as dump
        analysis = dict(fields=dict(balances=dict(key="DataKey::Balances", storage="persistent", type="i128")),
                        endpoints=dict(f=dict(effects=[
                            dict(op="let", bind="x", value="1"),
                            dict(op="get", field="balances", address="from", bind="b"),
                            dict(op="require_auth", address="from"),
                            dict(op="opaque", kind="ttl", text="instance.extend_ttl(1,  2)")])))
        self.assertEqual(dump.canonical(analysis, "f"), [
            dict(kind="storage", op="get", storage="persistent", key="DataKey::Balances", type="i128", arg="from"),
            dict(kind="auth", op="require_auth", arg="from"),
            dict(kind="opaque", op="ttl", text="instance.extend_ttl(1, 2)")])


if __name__ == "__main__":
    unittest.main()

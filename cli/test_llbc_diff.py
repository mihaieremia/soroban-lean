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

    def test_llbc_arm_dump_from_ir_file(self):
        import json, tempfile
        import llbc_effects_dump as dump
        ir = dict(
            format="srbl-llbc-effects-v1",
            endpoints={
                "m::deposit": dict(
                    status="partial",
                    issues=["loop_writes_storage"],
                    paths=[
                        dict(
                            index=0,
                            outcome="ok",
                            effects=[
                                dict(id=0, effect="auth", address={"arg": "from"}),
                                dict(id=1, effect="read", op="get", durability="persistent",
                                     key={"ctor": "DataKey::Balances", "variant": "Balances",
                                          "fields": {"0": {"arg": "from"}}}, ty="i128"),
                                dict(id=2, effect="write", op="set", durability="persistent",
                                     key={"ctor": "DataKey::Balances", "variant": "Balances",
                                          "fields": {"0": {"arg": "from"}}}, ty="i128",
                                     value={"read": 1}),
                                dict(id=3, effect="token", method="transfer", token={"arg": "token"},
                                     args=[{"arg": "from"}, {"arg": "to"}, {"arg": "amount"}]),
                                dict(id=4, effect="opaque", reason="loop_writes_storage"),
                            ],
                        )
                    ],
                )
            },
        )
        with tempfile.TemporaryDirectory() as d:
            run_dir = Path(d) / "run"
            run_dir.mkdir()
            (run_dir / "effects-llbc.json").write_text(json.dumps(ir))
            out_file = Path(d) / "out.json"
            dump.main(["--arm", "llbc", str(run_dir), str(out_file)])
            got = json.loads(out_file.read_text())
        self.assertEqual(got["reader"], "llbc")
        ep = got["endpoints"]["m::deposit"]
        self.assertEqual(ep["llbc_status"], "partial")
        self.assertEqual(ep["llbc_issues"], ["loop_writes_storage"])
        self.assertEqual([e["op"] for e in ep["effects"]],
                         ["require_auth", "get", "set", "transfer", "call"])
        self.assertEqual(ep["effects"][4]["text"], "loop_writes_storage")

    def test_canonical_records_from_effect_dataclass_and_ir_fields(self):
        import llbc_effects_dump as dump
        sys.path.insert(0, str(Path(__file__).resolve().parent))
        from srbl_core import effect_records
        ep = dict(paths=[dict(effects=[
            dict(effect="read", op="get", durability="persistent",
                 key={"ctor": "map_ledger::DataKey", "variant": "Balances", "fields": {"0": {"arg": "from"}}},
                 ty="i128"),
        ])])
        fields = dump._fields_from_ir(ep)
        recs = [
            effect_records.Get(field="balances", address="from", bind="r0"),
            effect_records.RequireAuth(address="from"),
        ]
        self.assertEqual(dump.canonical_records(recs, fields), [
            dict(kind="storage", op="get", storage="persistent", key="DataKey::Balances", type="i128", arg="from"),
            dict(kind="auth", op="require_auth", arg="from"),
        ])

    def test_dump_text_batches_same_short_name_safely(self):
        import json, tempfile
        from unittest import mock
        import llbc_effects_dump as dump
        sys.path.insert(0, str(Path(__file__).resolve().parent))
        from srbl_core import helper_closure, source_resolution, state_candidates

        with tempfile.TemporaryDirectory() as d:
            ws = Path(d) / "ws"
            ws.mkdir()
            run_dir = Path(d) / "run"
            (run_dir / "scan").mkdir(parents=True)
            (run_dir / "scan" / "report.json").write_text(json.dumps({"workspace": str(ws)}))
            resolved = {"pkg1::initialize": {"status": "resolved"}, "pkg2::initialize": {"status": "resolved"}}
            calls = []

            def fake_analyze(scan, res, clo, selected=None):
                calls.append(list(selected))
                for t in selected:
                    key = "k1" if t.startswith("pkg1") else "k2"
                    state_candidates.extract(t, "initialize", {})
                    # override seen via extract mock below

            def fake_extract(source, name, closure, guarded=False):
                key = "DataKey::K1" if source.startswith("pkg1") else "DataKey::K2"
                return (dict(status="supported", fields={"k": dict(key=key, storage="instance", type="Address")},
                             endpoints={"initialize": dict(effects=[dict(op="set", field="k")])}), None, None)

            with mock.patch.object(source_resolution, "resolve", return_value=resolved), \
                 mock.patch.object(helper_closure, "resolve", return_value={}), \
                 mock.patch.object(state_candidates, "extract", side_effect=fake_extract), \
                 mock.patch.object(state_candidates, "analyze", side_effect=fake_analyze):
                out = dump._dump_text(run_dir)
        self.assertEqual(len(calls), 2)
        self.assertEqual(out["pkg1::initialize"]["effects"][0]["key"], "DataKey::K1")
        self.assertEqual(out["pkg2::initialize"]["effects"][0]["key"], "DataKey::K2")

    def test_markdown_surfaces_llbc_issues(self):
        text = dict(endpoints={"p::a": row(effects=[SET])})
        llbc = dict(endpoints={"p::a": dict(status="unsupported_effects", drafts=[], effects=[],
                                            llbc_issues=["loop_writes_storage"])})
        rows = llbc_diff.compare(text, llbc)
        self.assertEqual(rows["p::a"]["llbc_issues"], ["loop_writes_storage"])
        summary = llbc_diff.summarize({"c": dict(endpoints=rows)})
        md = llbc_diff.markdown(summary, {"c": dict(endpoints=rows)})
        self.assertIn("[issues: loop_writes_storage]", md)


if __name__ == "__main__":
    unittest.main()

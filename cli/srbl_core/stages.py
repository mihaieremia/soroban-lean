"""Bounded local tool attempts. Stage completion alone never establishes a proof."""
from copy import deepcopy
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time

from .execution import CheckError, require


def _seconds(value):
    return type(value) in (float, int) and 0 <= value <= sys.float_info.max


def _feedback(log):
    """Keep enough compiler context for the next attempt without loading a build log."""
    with log.open("rb") as stream:
        stream.seek(max(0, stream.seek(0, os.SEEK_END) - 16384))
        text = stream.read().decode("utf-8", errors="replace")
    lines = re.sub(r"\x1b\[[0-?]*[ -/]*[@-~]", "", text).splitlines()
    return [s.strip()[:1024] for s in lines if s.strip()][-8:]


def _execute(argv, cwd, stream, seconds):
    # On Linux and macOS, stop the whole build group on timeout, including
    # children still writing the attempt directory after a parent was stopped.
    posix = os.name == "posix"
    with subprocess.Popen(argv, cwd=cwd, stdin=subprocess.DEVNULL, stdout=stream,
                          stderr=subprocess.STDOUT, start_new_session=posix) as process:
        try:
            return process.wait(timeout=seconds)
        except BaseException:
            try:
                if posix:
                    os.killpg(process.pid, signal.SIGKILL)
                else:
                    process.kill()
            except ProcessLookupError:
                pass
            raise


def run_stage(name, command, cwd, out, *, attempts=2, budget=600, timeout=300,
              previous=(), checkpoint=None, check=None, terminal_codes=()):
    """Run argv or command(attempt_number, previous_diagnostics) -> argv.

    All time limits are seconds. Previous failed attempts count against both
    limits. A checkpoint receives a snapshot after each tool invocation.
    The optional trusted check(log_path) must raise CheckError on missing
    evidence. Callbacks run synchronously, so limit expensive work to tools.
    Explicit terminal_codes stop retries and preserve verifier dispositions.
    One attempt covers one foreground tool. The total stage budget includes
    command generation and validation. Checkpoint writes are excluded.
    """
    require(isinstance(name, str) and name.strip(), "expected a stage name")
    require(type(attempts) is int and attempts > 0, "expected a positive attempt count")
    require(_seconds(budget) and budget > 0 and _seconds(timeout) and timeout > 0,
            "expected positive finite second limits")
    require(isinstance(previous, (list, tuple)), "expected a list of previous attempts")
    history = deepcopy(list(previous))
    for number, item in enumerate(history, 1):
        require(isinstance(item, dict) and item.get("number") == number and
                item.get("stage") == name and item.get("status") in ("failed", "timeout", "interrupted")
                and _seconds(item.get("elapsed")) and isinstance(item.get("diagnostics"), list)
                and all(isinstance(s, str) for s in item["diagnostics"]), "invalid previous attempt")
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    spent = sum(row["elapsed"] for row in history)

    def report(status, code, diagnostics):
        return dict(stage=name, attempts=history, status=status, exit_code=code,
                    elapsed=spent, diagnostics=diagnostics)

    while len(history) < attempts and spent < budget:
        number = len(history) + 1
        start = time.monotonic()
        feedback = history[-1]["diagnostics"].copy() if history else []
        argv = command(number, feedback) if callable(command) else command
        require(isinstance(argv, (list, tuple)) and argv and
                all(isinstance(a, (str, Path)) for a in argv), "expected a local argument vector")
        log = out / f"attempt-{number}.log"
        status, code, diagnostics, rc = "failed", 2, [], None
        interrupted = None
        with log.open("xb") as stream:
            try:
                limit = min(timeout, budget - spent - (time.monotonic() - start))
                if limit <= 0:
                    raise subprocess.TimeoutExpired(argv, 0)
                rc = _execute(argv, cwd, stream, limit)
                if rc:
                    diagnostics = _feedback(log) or [f"tool exited {rc}"]
                    if rc in terminal_codes:
                        code = rc
                else:
                    if check:
                        check(log)
                    status, code = "passed", 0
            except subprocess.TimeoutExpired:
                status = "timeout"
                diagnostics = [f"attempt {number} timed out", *_feedback(log)]
            except (CheckError, OSError) as exc:
                diagnostics = [str(exc)]
            except KeyboardInterrupt as exc:
                status, interrupted = "interrupted", exc
                diagnostics = [f"attempt {number} interrupted"]
        elapsed = time.monotonic() - start
        spent += elapsed
        if status == "passed" and spent > budget:
            status, code, diagnostics = "timeout", 2, ["stage budget expired during validation"]
        history.append(dict(stage=name, number=number, log=str(log), elapsed=elapsed,
                            status=status, returncode=rc, exit_code=code, diagnostics=diagnostics))
        done = code == 0 or interrupted is not None or (rc is not None and rc in terminal_codes)
        if done:
            result = report("passed" if not code else "failed", code, diagnostics)
        else:
            result = report("exhausted" if spent >= budget or number == attempts else "failed",
                            code, diagnostics)
        if checkpoint:
            checkpoint(deepcopy(result))
        if interrupted:
            raise interrupted
        if done or result["status"] == "exhausted":
            return result
    return report("exhausted", 2, ["stage budget or attempt limit already consumed"])

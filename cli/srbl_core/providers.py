"""Optional draft providers."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from .execution import CheckError, require
from .manifest import string


def provider_availability():
    return {
        "claude": {"executable": shutil.which("claude")},
        "codex": {"executable": shutil.which("codex")},
        "agy": {"executable": shutil.which("agy")},
        "grok": {"credential_configured": bool(os.environ.get("XAI_API_KEY"))},
        "grok-cli": {"executable": shutil.which("grok")},
    }


def provider_complete(provider, model, prompt, *, timeout=180):
    import urllib.request

    if provider == "grok":
        token = os.environ.get("XAI_API_KEY")
        require(token and model, "Grok requires XAI_API_KEY and --model")
        request = urllib.request.Request(
            "https://api.x.ai/v1/responses",
            data=json.dumps({"model": model, "input": prompt, "store": False}).encode(),
            headers={"Authorization": f"Bearer {token}", "Content-Type": "application/json"},
        )
        with urllib.request.urlopen(request, timeout=timeout) as response:
            payload = json.load(response)
        try:
            require(payload["status"] == "completed", "Grok did not complete the draft")
            draft = "\n".join(part["text"] for item in payload["output"] if item["type"] == "message"
                              for part in item["content"] if part["type"] == "output_text")
        except (KeyError, IndexError, TypeError) as e:
            raise CheckError("Grok returned an invalid completion") from e
    else:
        with tempfile.TemporaryDirectory(prefix="srbl-draft-") as scratch:
            config = ["--model", model] if model else []
            if provider == "codex":
                final = Path(scratch) / "draft.txt"
                cmd = ["codex", "exec", "--ephemeral", "--sandbox", "read-only", "--skip-git-repo-check",
                       "--output-last-message", str(final), *config, "-"]
            elif provider == "claude":
                cmd = ["claude", "-p", "--tools", "", "--strict-mcp-config",
                       "--no-session-persistence", *config]
            elif provider == "grok-cli":
                cmd = ["grok", "-p", prompt, "--output-format", "json", "--max-turns", "1",
                       "--tools", "read_file", "--deny", "mcp__*", "--no-auto-update", *config]
            else:
                cmd = ["agy", "-p", prompt, "--mode", "plan", "--output-format", "json",
                       "--print-timeout", "60s", "--disable-slash-commands",
                       "--settings", '{"toolPermission":"strict"}', *config]
            process = subprocess.run(cmd, input=prompt if provider in ("codex", "claude") else None,
                                     cwd=scratch, capture_output=True, text=True, timeout=timeout)
            if provider == "agy" and process.returncode and "authentication required" in process.stderr.casefold():
                raise CheckError("Antigravity requires sign-in. Run agy login on this host and retry.")
            require(process.returncode == 0, f"{provider} exited {process.returncode}: {process.stderr.strip()}")
            if provider == "codex":
                draft = final.read_text()
            elif provider == "agy":
                envelope = json.loads(process.stdout)
                require(envelope.get("status") == "SUCCESS", "Antigravity did not complete the draft")
                draft = envelope.get("response")
            elif provider == "grok-cli":
                envelope = json.loads(process.stdout)
                require(envelope.get("stopReason") == "end_turn", "Grok Build did not complete the draft")
                draft = envelope.get("text")
            else:
                draft = process.stdout
    require(string(draft), "provider returned an empty draft")
    return draft

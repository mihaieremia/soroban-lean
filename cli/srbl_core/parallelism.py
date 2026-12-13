"""Conservative defaults for independent offline proof processes."""
import os
from pathlib import Path


HELP = "Parallel proof workers (offline default up to 8 based on CPU and available memory)"


def _limits(cpu, memory, group, root):
    """Apply the tightest visible cgroup v2 limits, including parent quotas."""
    while group.is_relative_to(root):
        if (group / "cpu.max").is_file():
            quota, period = (group / "cpu.max").read_text().split()
            if quota != "max":
                cpu = min(cpu, int(quota) // int(period))
        if (group / "memory.max").is_file():
            cap = (group / "memory.max").read_text().strip()
            if cap != "max":
                used = int((group / "memory.current").read_text())
                memory = min(memory, int(cap) - used)
        if group == root:
            break
        group = group.parent
    # Leave room for Cargo, the kernel and filesystem caches. A single
    # Aeneas import can map several GiB and uses multiple Lean threads.
    return max(1, min(8, cpu // 2, memory // (6 * 1024**3)))


def proof_jobs(args):
    """Never reorder provider responses or shared strategy index updates."""
    if args.jobs is not None:
        return args.jobs
    if (getattr(args, "mode", None) not in (None, "offline")
            or getattr(args, "provider", "offline") != "offline"
            or getattr(args, "knowledge", None)):
        return 1
    try:
        cpu = len(os.sched_getaffinity(0))
        mem = Path("/proc/meminfo").read_text()
        memory = int(mem.split("MemAvailable:", 1)[1].split()[0]) * 1024
        root = Path("/sys/fs/cgroup")
        group, = (s[3:] for s in Path("/proc/self/cgroup").read_text().splitlines()
                  if s.startswith("0::"))
        if not (root / "cgroup.controllers").is_file() or ".." in Path(group).parts:
            return 1
        return _limits(cpu, memory, root / group.lstrip("/"), root)
    except (AttributeError, OSError, ValueError, IndexError, ZeroDivisionError):
        return 1

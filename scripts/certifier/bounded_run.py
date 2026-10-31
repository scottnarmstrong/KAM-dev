#!/usr/bin/env python3
"""Run one command with Linux resource limits and a machine-readable receipt.

Limits apply to the new command, never to existing processes. Address-space
and CPU limits are per process; this is intended for single-process tooling,
not an aggregate memory budget for a parallel build. No shell is involved.
"""
import argparse
import json
import math
import os
from pathlib import Path
import resource
import signal
import subprocess
import tempfile
import time


def run_command(command, *, timeout=45, memory_mib=768, cpu_seconds=30, rss_mib=None, cwd=None):
    if not command or not math.isfinite(timeout) or timeout <= 0:
        raise ValueError("a command and a finite positive timeout are required")
    if memory_mib < 32 or cpu_seconds < 1:
        raise ValueError("memory_mib must be >= 32 and cpu_seconds must be >= 1")
    if rss_mib is not None and (not math.isfinite(rss_mib) or rss_mib < 32):
        raise ValueError("rss_mib must be finite and >= 32")
    env = dict(os.environ)
    for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
                "NUMEXPR_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS"):
        env[key] = "1"
    env["PYTHONDONTWRITEBYTECODE"] = "1"

    def limits():
        os.nice(15)
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
        for kind, limit in ((resource.RLIMIT_AS, memory_mib * 1024**2),
                            (resource.RLIMIT_CPU, cpu_seconds),
                            (resource.RLIMIT_FSIZE, 16 * 1024**2),
                            (resource.RLIMIT_CORE, 0)):
            _, hard = resource.getrlimit(kind)
            limit = min(limit, hard) if hard != resource.RLIM_INFINITY else limit
            # A one-second grace period lets SIGXCPU identify the CPU limit.
            upper = limit + 1 if kind == resource.RLIMIT_CPU else limit
            if hard != resource.RLIM_INFINITY:
                upper = min(upper, hard)
            resource.setrlimit(kind, (limit, upper))

    start = time.monotonic()
    timed_out = False
    rss_exceeded = False
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        proc = subprocess.Popen(command, cwd=cwd, env=env, stdout=out, stderr=err,
                                start_new_session=True, preexec_fn=limits)
        try:
            while True:
                pid, status, usage = os.wait4(proc.pid, os.WNOHANG)
                if pid:
                    break
                if rss_mib is not None:
                    try:
                        pages = int(Path(f"/proc/{proc.pid}/statm").read_text().split()[1])
                        rss_exceeded = pages * os.sysconf("SC_PAGE_SIZE") > rss_mib * 1024**2
                    except FileNotFoundError:
                        pass
                timed_out = time.monotonic() - start >= timeout
                if timed_out or rss_exceeded:
                    os.killpg(proc.pid, signal.SIGKILL)
                    _, status, usage = os.wait4(proc.pid, 0)
                    break
                time.sleep(0.02)
            proc.returncode = os.waitstatus_to_exitcode(status)
        finally:
            # Also reap descendants of this invocation if its parent exited.
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            if proc.returncode is None:
                proc.wait()
        elapsed = time.monotonic() - start
        captured = {}
        for name, stream in (("stdout", out), ("stderr", err)):
            stream.seek(0)
            data = stream.read(65537)
            captured[name] = data[:65536].decode("utf-8", errors="replace")
            captured[name + "_truncated"] = len(data) > 65536
    state = "completed" if proc.returncode == 0 else "failed"
    if timed_out:
        state = "timeout"
    elif rss_exceeded:
        state = "rss_limit"
    elif proc.returncode in (-signal.SIGXCPU, -signal.SIGXFSZ):
        state = "resource_limit"
    return dict(command=list(command), status=state, returncode=proc.returncode,
                wall_seconds=elapsed, cpu_seconds=usage.ru_utime + usage.ru_stime,
                peak_rss_mib=usage.ru_maxrss / 1024,
                limits=dict(wall_seconds=timeout, address_space_mib=memory_mib,
                            rss_mib=rss_mib, cpu_seconds=cpu_seconds, cpu_count=1, output_file_mib=16),
                **captured)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--timeout", type=float, default=45)
    parser.add_argument("--memory-mib", type=int, default=768)
    parser.add_argument("--cpu-seconds", type=int, default=30)
    parser.add_argument("--rss-mib", type=float, help="polled RSS cutoff for the direct child (Linux)")
    parser.add_argument("--json", type=Path, help="receipt destination (stdout if omitted)")
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.command[1:] if args.command[:1] == ["--"] else args.command
    try:
        receipt = run_command(command, timeout=args.timeout, memory_mib=args.memory_mib,
                              cpu_seconds=args.cpu_seconds, rss_mib=args.rss_mib)
    except (ValueError, OSError) as exc:
        parser.error(str(exc))
    payload = json.dumps(receipt, indent=2) + "\n"
    if args.json:
        args.json.write_text(payload, encoding="utf-8")
    else:
        print(payload, end="")
    return 0 if receipt["status"] == "completed" else 1


if __name__ == "__main__":
    raise SystemExit(main())

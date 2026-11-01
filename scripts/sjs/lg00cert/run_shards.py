#!/usr/bin/env python3
"""LG00-CERT: the shard run (untrusted tooling).

Builds the given generated modules bottom-up, one `lake build` per module (all its imports already built, so lake
builds exactly one module), at most WORKERS at once, each in a memory-capped scope (run_probe.sh, CAP GB).  Before
each start: at least MIN_DISK GB free on / (else it stops and prints `LG00-CERT BLOCKED disk`) and the user cgroup
anon + shmem below MEM_WAIT bytes (else it waits).  After each passing module its setup file (.setup.json; lake tracks the .c) is
deleted.  One ledger row per module: module, user s, system s, wall, max RSS kB, sampled cgroup peak, exit.
A failed module's dependants are not started (the others go on); a rerun skips the modules already passed.
Beyond 2 workers, a further process starts only while the user cgroup's anon memory is under EXTRA_ANON bytes.
Exceptions: LOGDIR/solo.txt (re-read every step), lines `MODULE CAP`: such a module runs ALONE (once it is ready,
nothing new starts; it starts when nothing of the run is running; nothing starts while it runs) under its own cap,
and its row is also appended to LOGDIR/exceptions.tsv with the cap.
Usage: python3 -I run_shards.py LOGDIR CAP_GB WORKERS MODULE_LIST_FILE
"""
import os, re, sys, time, shutil, subprocess

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", "..", "applications", "lg00"))   # the package (D51)
CG = "/sys/fs/cgroup/user.slice/user-1004.slice/memory.stat"
MIN_DISK = 30
MEM_WAIT = 22 * 10 ** 9
EXTRA_ANON = 20 * 10 ** 9      # owner decision 2026-11-01 14:05Z: a third process only while anon < 20 GB
IMP = re.compile(r"^public import (LG00\.\S+)", re.M)


def path_of(m):
    return os.path.join(ROOT, *m.split(".")) + ".lean"


def deps_of(m, mods):
    return [d for d in IMP.findall(open(path_of(m)).read()) if d in mods]


def free_gb():
    st = shutil.disk_usage("/")
    return st.free // 10 ** 9


def mem():
    """the user cgroup's anonymous and shared memory (memory.current also counts reclaimable file cache)."""
    try:
        st = dict(l.split() for l in open(CG))
        return int(st.get("anon", 0)) + int(st.get("shmem", 0))
    except (OSError, ValueError):
        return 0


def anon():
    """the user cgroup's anonymous memory (memory.stat `anon`)."""
    try:
        st = dict(l.split() for l in open(CG))
        return int(st.get("anon", 0))
    except (OSError, ValueError):
        return 0


def clean(m):
    """delete the module's setup file (1.7 MB; not a tracked artifact). The `.c` and `.c.hash` files are tracked by
    lake: deleting them makes every later build that imports the module rebuild it."""
    base = os.path.join(ROOT, ".lake", "build", "ir", *m.split("."))
    for ext in (".setup.json",):
        try:
            os.remove(base + ext)
        except OSError:
            pass


def row(log, m):
    t = open(log).read()

    def g(pat):
        x = re.search(pat, t, re.M)
        return x.group(1) if x else "?"
    return "\t".join([m, g(r"User time \(seconds\): (\S+)"), g(r"System time \(seconds\): (\S+)"),
                      g(r"Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): (\S+)"),
                      g(r"Maximum resident set size \(kbytes\): (\S+)"), g(r"cgroup_sampled_peak_bytes (\S+)"),
                      g(r"^exit (\S+)")])


def solo_caps(logdir):
    try:
        return {l.split()[0]: l.split()[1] for l in open(os.path.join(logdir, "solo.txt")) if len(l.split()) == 2}
    except OSError:
        return {}


def main():
    logdir, cap, workers, lst = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
    os.makedirs(logdir, exist_ok=True)
    ledger = os.path.join(logdir, "ledger.tsv")
    order = [l.split()[0] for l in open(lst) if l.strip()]
    mods = set(order)
    deps = {m: deps_of(m, mods) for m in order}
    done, failed = set(), set()
    if os.path.exists(ledger):
        for l in open(ledger):
            f = l.rstrip("\n").split("\t")
            if f[-1] == "0":
                done.add(f[0])
    running = {}
    pending = [m for m in order if m not in done]
    print("%d modules, %d already done" % (len(order), len(done)), flush=True)
    while pending or running:
        for m, (p, log) in list(running.items()):
            if p.poll() is not None:
                del running[m]
                r = row(log, m)
                open(ledger, "a").write(r + "\n")
                print(r, flush=True)
                cap_m = solo_caps(logdir).get(m)
                if cap_m:
                    open(os.path.join(logdir, "exceptions.tsv"), "a").write(r + "\t" + cap_m + "\n")
                if r.endswith("\t0"):
                    done.add(m)
                    clean(m)
                else:
                    failed.add(m)
        ready = [m for m in pending if all(d in done for d in deps[m])]
        if failed and not ready and not running:
            print("STOPPED: failed %s; %d modules not started" % (sorted(failed), len(pending)), flush=True)
            return 1
        solo = solo_caps(logdir)
        if any(m in solo for m in running):
            time.sleep(2)
            continue
        rs = [m for m in ready if m in solo]
        if rs:
            if running:
                time.sleep(2)
                continue
            ready = rs
        if ready and len(running) < workers:
            if free_gb() < MIN_DISK:
                print("LG00-CERT BLOCKED disk (%d GB free)" % free_gb(), flush=True)
                return 3
            if mem() > MEM_WAIT:
                time.sleep(20)
                continue
            if len(running) >= 2 and anon() >= EXTRA_ANON:
                time.sleep(10)
                continue
            m = ready[0]
            pending.remove(m)
            log = os.path.join(logdir, m + ".log")
            p = subprocess.Popen([os.path.join(HERE, "run_probe.sh"), solo.get(m, cap), log, m],
                                 stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            running[m] = (p, log)
            time.sleep(1)
            continue
        if not ready and not running and pending:
            print("STOPPED: unmet dependencies for %d modules" % len(pending), flush=True)
            return 2
        if not ready and not running and not pending and failed:
            print("STOPPED: failed %s" % sorted(failed), flush=True)
            return 1
        time.sleep(2)
    print("ALL DONE: %d modules" % len(done), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())

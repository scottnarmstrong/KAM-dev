"""Run a second specialization of the cubic frame test, on a wider calendar.

Only the multiplier of A-G and its allowed |t| change. Keep the 1/1000
error budgets and the original 201-pair proof unchanged. Each invocation
compiles or checks an independent proof in a separate output directory.
"""
from pathlib import Path
import os
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[2]


def replace(text, old, new, n=1):
    if text.count(old) != n:
        raise ValueError(f"changed template {old!r}")
    return text.replace(old, new)


def sources():
    files = {f: (HERE/f).read_text() for f in
             ("Sensitivity.lean", "Inverse.lean", "pilots.py", "tabulate.py",
              "frames.py", "inverse.py")}
    # Use exact phrases rather than global replacement. The 1000 in the
    # row-norm tests is a denominator independent of the direction.
    a = replace(files["Sensitivity.lean"], "one thousand differences", "375 differences")
    for term, count in [
        ("1000*(f j-g j)", 1), ("(1000:ℤ)*", 2), ("1000*(times p", 1),
        ("1000*(54*", 1), ("1000*u j", 1), ("1000 * dot u", 1),
        ("(1000:ℝ)", 2), ("|t| ≤ 1000", 1), ("t/1000", 4), ("(0:ℝ)<1000", 1),
    ]:
        a = replace(a, term, term.replace("1000", "375"), count)
    files["Sensitivity.lean"] = a
    f = replace(files["frames.py"], "1000", "375", 4)
    f = replace(f, "default=200000", "default=250000")
    files["frames.py"] = replace(
        f, "integer_report=sha(archive.REPORTS/'overlap.json'),integer=integer)",
        "integer_report=sha(archive.REPORTS/'overlap-250000.json'),\n"
        "                interface_report=sha(archive.REPORTS/'prefix-170000.json'),\n"
        "                extension=sha(archive.REPORTS/'checkpoints-250000.json'),integer=integer)")
    files["inverse.py"] = replace(files["inverse.py"], "1000", "375", 2)
    return files


def main():
    if len(sys.argv) < 2 or sys.argv[1] not in ("frames", "inverse"):
        raise SystemExit("use extended.py {frames,inverse} [original driver arguments]")
    with tempfile.TemporaryDirectory() as work:
        d = Path(work)/"formal/million/pilots"
        d.mkdir(parents=True)
        for f, source in sources().items():
            (d/f).write_text(source)
        env = dict(os.environ, PYTHONPATH=str(PROJECT/"million"))
        command = [sys.executable, "-B", d/(sys.argv[1]+".py"), *sys.argv[2:]]
        subprocess.run(command, env=env, check=True)


if __name__ == "__main__":
    main()

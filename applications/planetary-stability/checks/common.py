"""Common evidence paths and independent checks of Lean's assumption reports."""
from pathlib import Path
import re
from cost import estimate as c

BASE = Path(__file__).resolve().parents[1]
DATA = BASE / "reports"
PILOTS = BASE / "formal/million/pilots"
check = c.require


def record(name):
    return c.read(DATA / (name + ".json"))


def audit_names(text, targets, extra):
    """Require the full ordered target list. Reject stray diagnostics or duplicates."""
    standard = {"propext","Classical.choice","Quot.sound"}
    expected = standard | set(extra)
    check(len(expected)==3+len(extra),"duplicate expected assumption")
    reports = []
    end = 0
    for m in re.finditer(r"'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]",text):
        check(not text[end:m.start()].strip(),"unexpected text in assumption report")
        end = m.end()
        target, raw = m.groups()
        reports.append(target)
        names = [name.strip() for name in raw.split(",")]
        check(len(names)==len(expected) and set(names)==expected,"assumptions of "+target)
    check(not text[end:].strip() and reports==targets,"theorems in assumption report")


def decision(m, field="passed"):
    return f"_private.{m}.0.{m}.{field}._native.native_decide.ax_1_1"


def assumptions(name, expected_targets, prefix, count, ticks, field="passed", first=0):
    raw = (DATA / name).read_text()
    modules = [f"{prefix}From{t}To{t+ticks}" for t in range(first,first+count*ticks,ticks or 1)]
    check(len(modules)==count,"group count")
    audit_names(raw,expected_targets,[decision(m,field) for m in modules])


def compilation(folder, module, goals, decisions, engines=None, imported=()):
    """Match the declarations, statement file and all private compiled assumptions."""
    root = DATA/folder
    proof,meta = (record(folder+"/"+k) for k in ("summary","manifest"))
    index = record(folder+"/result")
    files = index.get("files",index)
    targets = [module+"."+goal for goal in goals]
    check(proof["targets"]==targets and proof.get("manifest",c.digest(root/"manifest.json"))
          ==c.digest(root/"manifest.json") and
          c.digest(root/"statement.txt")==files[module+".lean"] and
          c.digest(root/"assumptions.txt")==files[module+".log"]==proof["audit"] and
          files[module+".olean"]==proof.get("result",proof["modules"].get(module)),
          "import and statement "+folder)
    if engines is not None:
        check(proof["engine"]==meta["engine"] and proof["engine"] in engines,"wrong pilot engine")
    check(set(proof["modules"])-{module}==set(decisions)|set(imported),"decision names "+folder)
    audit_names((root/"assumptions.txt").read_text(), targets, [decision(m) for m in decisions])
    return proof,meta

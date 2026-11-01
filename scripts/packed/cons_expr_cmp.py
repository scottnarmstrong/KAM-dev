#!/usr/bin/env python3
"""V2-PACKED-CONS (untrusted tooling; the comparison runs in Lean): compare the elaborated TYPES of declarations
across built oleans, read as data with `Lean.readModuleData`: nothing is imported, so two modules that declare
the same names (LG00's own `Main` and a release's) can be compared.

For each pair, it prints whether the types are equal: `==` (structural, up to binder names) and `Expr.equal`
(strict). With --rename=OLD:NEW, every constant `OLD.…` in the first type is renamed `NEW.…` first, as
AUDIT-V2-PACKED-JETROUTE-1 did for a renamed copy. The Lean program is written to a scratch file (not into the
repo) and run with `lean --run`, in one process under 4 GB (cons_perf_run.sh's cap and anon wait are not used: the
process only reads oleans).
Usage: python3 -I scripts/packed/cons_expr_cmp.py A.olean:NAME B.olean:NAME [A.olean:NAME B.olean:NAME …]
       [--rename=OLD:NEW] [--scratch=DIR]
Exit status 0 when every pair is equal under `==`.
"""
import os
import subprocess
import sys
import tempfile

LEAN = os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean")
args = [a for a in sys.argv[1:] if not a.startswith("--")]
ren = next((a.split("=", 1)[1] for a in sys.argv if a.startswith("--rename=")), "")
scratch = next((a.split("=", 1)[1] for a in sys.argv if a.startswith("--scratch=")), tempfile.mkdtemp())
if len(args) % 2:
    sys.exit("pairs of FILE:NAME expected")
pairs = [(args[i], args[i + 1]) for i in range(0, len(args), 2)]


def q(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


files = sorted({p.rsplit(":", 1)[0] for pr in pairs for p in pr})
idx = {f: i for i, f in enumerate(files)}
old, new = (ren.split(":", 1) + [""])[:2] if ren else ("", "")
prog = """import Lean
open Lean

def findC (m : ModuleData) (n : Name) : Option ConstantInfo := m.constants.find? (·.name == n)

def renameE (old new : Name) (e : Expr) : Expr :=
  if old.isAnonymous then e else
  e.replace fun
    | .const n us => if old.isPrefixOf n then some (.const (n.replaceP old new) us) else none
    | _ => none
where
  _unused := ()

def main : IO UInt32 := do
  let files : Array System.FilePath := #[%s]
  let mut mods : Array ModuleData := #[]
  for f in files do
    let (m, _) ← readModuleData f
    mods := mods.push m
  let pairs : Array (Nat × Name × Nat × Name) := #[%s]
  let old : Name := %s.toName
  let new : Name := %s.toName
  let mut ok := true
  for (ia, na, ib, nb) in pairs do
    match findC mods[ia]! na, findC mods[ib]! nb with
    | some ca, some cb =>
      let ta := renameE old new ca.type
      let eq1 := ta == cb.type
      let eq2 := ta.equal cb.type
      ok := ok && eq1
      IO.println s!"{na} vs {nb}: == {eq1}, Expr.equal {eq2}"
    | a, b => ok := false; IO.println s!"{na} vs {nb}: MISSING (found {a.isSome}, {b.isSome})"
  return if ok then 0 else 1
""" % (", ".join(q(f) for f in files),
       ", ".join("(%d, %s.toName, %d, %s.toName)" % (idx[a.rsplit(":", 1)[0]], q(a.rsplit(":", 1)[1]),
                                                    idx[b.rsplit(":", 1)[0]], q(b.rsplit(":", 1)[1]))
                 for a, b in pairs), q(old), q(new))
# Name.replaceP does not exist in core: rename by string prefix
prog = prog.replace("""    | .const n us => if old.isPrefixOf n then some (.const (n.replaceP old new) us) else none""",
                    """    | .const n us =>
      let s := n.toString
      let o := old.toString
      if s.startsWith (o ++ ".") then some (.const ((new.toString ++ (s.drop o.length)).toName) us) else none""")
prog = prog.replace("""where
  _unused := ()
""", "")
os.makedirs(scratch, exist_ok=True)
src = os.path.join(scratch, "ExprCmp.lean")
open(src, "w").write(prog)
r = subprocess.run(["systemd-run", "--user", "--scope", "-q", "-p", "MemoryMax=4G", "-p", "MemorySwapMax=0",
                    "nice", "-n", "5", LEAN, "--run", src], capture_output=True, text=True)
sys.stdout.write(r.stdout)
sys.stderr.write(r.stderr)
sys.exit(r.returncode)

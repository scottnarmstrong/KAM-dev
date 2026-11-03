#!/usr/bin/env python3
"""The HD 11964 application manifest `applications/hd11964/manifest.json`: approved statements, pinned (Apache-2.0).

For each anchor it checks (or, with --write, records):
- `statement.bytes_sha256`: the sha256 of the declaration's exact source bytes in `path`, from its `def` line through
  the last line before the next blank line (the docstring is not included), and their line range;
- `abi_sha256`: the sha256 of `#print <export>` under `pp.all true`, the method of the core's
  `scripts/abi_hashes.py`, so a change of meaning in an instance or an unfolded body shows;
- `closure`: every constant of `KAM` or `HD11964` the declaration's body mentions, each with its ABI hash. Those of
  the application also carry their source bytes; core ones that are frozen anchors of `manifest/frozen-anchors.json`
  are marked `frozen` (their files are pinned there). The computed set must equal the recorded one.
Anchors of kind `parameter` (approved data) are checked by source bytes and ABI hash only.

Usage, from `applications/hd11964`, under the capped scope (it runs one `lake env lean`):
    python3 -I scripts/check_manifest.py [--write]
Exit 0: all pins hold (or were written); 1: drift; 2: a tool error.
"""
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

PKG = Path(__file__).resolve().parent.parent
REPO = PKG.parent.parent
MANIFEST = PKG / "manifest.json"
MARK = "ABI_HASH_BOUNDARY"


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def decl_bytes(path, export):
    """The declaration's source text: its `def`/`theorem` line through the line before the next blank line."""
    lines = (REPO / path).read_text().split("\n")
    short = export.rsplit(".", 1)[-1]
    pat = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:def|theorem|abbrev) %s\b" % re.escape(short))
    starts = [i for i, s in enumerate(lines) if pat.match(s)]
    if len(starts) != 1:
        raise SystemExit("%s: %d declarations named %s" % (path, len(starts), short))
    a = b = starts[0]
    while b + 1 < len(lines) and lines[b + 1].strip():
        b += 1
    return "\n".join(lines[a:b + 1]) + "\n", [a + 1, b + 1]


def module_of(path):
    return ".".join(Path(path).relative_to("applications/hd11964").with_suffix("").parts)


def lean_run(modules, exports, closure_of):
    """`#print` under pp.all for `exports`, and the KAM/HD11964 constants used by each of `closure_of`."""
    out = ["import %s" % m for m in modules] + ["set_option pp.all true", "set_option pp.oneline false"]
    for e in exports:
        out += ['#eval IO.println "%s %s"' % (MARK, e), "#print %s" % e]
    for e in closure_of:
        out += ['#eval IO.println "%s closure:%s"' % (MARK, e),
                "open Lean in",
                "#eval show CoreM Unit from do",
                "  let cs := (← getConstInfo `%s).value!.getUsedConstants" % e,
                "  for c in cs.toList.eraseDups do",
                "    if (`KAM).isPrefixOf c || (`HD11964).isPrefixOf c then IO.println c"]
    scratch = PKG / ".lake" / "abi-scratch"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=scratch, delete=False) as f:
        f.write("\n".join(out) + "\n")
        tmp = Path(f.name)
    try:
        r = subprocess.run(["lake", "env", "lean", str(tmp)], cwd=PKG, capture_output=True, text=True,
                           env={**__import__("os").environ, "ELAN_NO_OVERRIDE_NOTICE": "1"})
    finally:
        tmp.unlink()
    if r.returncode != 0:
        print((r.stdout + r.stderr)[-4000:], file=sys.stderr)
        sys.exit(2)
    chunks = re.split(r"^%s (\S+)\s*$" % MARK, r.stdout, flags=re.M)
    res = {}
    for i in range(1, len(chunks), 2):
        res[chunks[i]] = re.sub(r"^\S+\.lean:\d+:\d+: ", "", chunks[i + 1].strip(), flags=re.M)
    return res


def main():
    write = "--write" in sys.argv
    man = json.loads(MANIFEST.read_text())
    frozen = {a["export"] for a in json.loads((REPO / "manifest/frozen-anchors.json").read_text())["anchors"]}
    stmts = [a for a in man["anchors"] if a["kind"] == "statement"]
    modules = sorted({module_of(a["path"]) for a in man["anchors"]})
    first = lean_run(modules, [], [a["export"] for a in stmts]) if write else {}
    if write:
        for a in stmts:
            names = sorted(first["closure:" + a["export"]].split())
            old = {c["export"]: c for c in a.get("closure", [])}
            a["closure"] = [dict(export=n, **({"path": old[n]["path"]} if old.get(n, {}).get("path") else {}))
                            for n in names]
    exports = [a["export"] for a in man["anchors"]]
    exports += sorted({c["export"] for a in stmts for c in a["closure"]} - set(exports))
    got = lean_run(modules, exports, [a["export"] for a in stmts])
    drift = []

    def pin(rec, key, value, label):
        if write:
            rec[key] = value
        elif rec.get(key) != value:
            drift.append("%s: %s" % (label, key))

    for a in man["anchors"]:
        text, rng = decl_bytes(a["path"], a["export"])
        st = a.setdefault("statement", {})
        pin(st, "bytes_sha256", sha(text), a["export"])
        pin(st, "lines", rng, a["export"])
        pin(a, "abi_sha256", sha(got[a["export"]]), a["export"])
        if a["kind"] != "statement":
            continue
        names = sorted(got["closure:" + a["export"]].split())
        if [c["export"] for c in a["closure"]] != names:
            drift.append("%s: closure set" % a["export"])
            continue
        for c in a["closure"]:
            pin(c, "abi_sha256", sha(got[c["export"]]), c["export"])
            if c["export"].startswith("HD11964."):
                if not c.get("path"):
                    raise SystemExit("closure entry %s needs a path" % c["export"])
                pin(c, "bytes_sha256", sha(decl_bytes(c["path"], c["export"])[0]), c["export"])
            else:
                pin(c, "frozen", c["export"] in frozen, c["export"])
    if write:
        MANIFEST.write_text(json.dumps(man, indent=1, ensure_ascii=False) + "\n")
        print("written: %s (%d anchors)" % (MANIFEST.relative_to(REPO), len(man["anchors"])))
        return
    if drift:
        print("MANIFEST DRIFT: " + "; ".join(drift), file=sys.stderr)
        sys.exit(1)
    print("MANIFEST OK (%d anchors, %d closure constants)" % (
        len(man["anchors"]), sum(len(a.get("closure", [])) for a in man["anchors"])))


if __name__ == "__main__":
    main()

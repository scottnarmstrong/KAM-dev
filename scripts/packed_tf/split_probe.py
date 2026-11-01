#!/usr/bin/env python3
"""HD-LAYER: split a generated product-coefficient probe into one probe per output coefficient (for a probe the 4 GiB
cap OOM-kills). Keeps the header, the book and only the node definitions each block reads; the statement is
`(jBookOk 2 gW jbk && tfCoefOk … out) = true` per output. The original probe's conjunction is the conjunction of the
parts. Usage: python3 -I split_probe.py SRC.lean OUTDIR   -> OUTDIR/<name>_s<j>.lean. Apache-2.0."""
import os
import re
import sys

src, outdir = sys.argv[1], sys.argv[2]
s = open(src).read()
name = os.path.basename(src)[:-5]
i0 = s.index("def jbk : JBook where")
i1 = s.index("\n\n", i0) + 2
head, rest = s[:i1], s[i1:]
j = rest.index("set_option profiler true")
defs_txt, tail = rest[:j], rest[j:]
# definitions: blocks starting at "def " at column 0
blocks = re.split(r"(?m)^(?=def )", defs_txt)
defs = {}
order = []
for b in blocks:
    m = re.match(r"def (\S+) :", b)
    if m:
        defs[m.group(1)] = b
        order.append(m.group(1))
stmt = tail[tail.index("theorem probe"):]
conj = re.findall(r"tfCoefOk 2 gW jbk\s*(\[[^\]]*\])\s*(\S+?)(?=\s*(?:&&|\)))", stmt)
assert conj, "no tfCoefOk conjunct"
ns = re.search(r"namespace (\S+)", head).group(1)
for k, (pairs, out) in enumerate(conj):
    used = set(re.findall(r"[A-Za-z][A-Za-z0-9]*_\d+", pairs)) | {out}
    keep = []
    for nm in order:
        base = nm if nm in used else re.sub(r"_[01]$", "", nm)
        if nm in used or (base in used and nm != base):
            keep.append(defs[nm])
    sub = "%s_s%d" % (name, k)
    h = head.replace(ns, ns.rsplit(".", 1)[0] + "." + sub)
    body = ("set_option profiler true\nset_option profiler.threshold 1\n\ntheorem probe :\n    (jBookOk 2 gW jbk &&\n"
            "      tfCoefOk 2 gW jbk %s %s) = true := by\n  decide +kernel\n\nend %s\n"
            % (pairs, out, ns.rsplit(".", 1)[0] + "." + sub))
    with open(os.path.join(outdir, sub + ".lean"), "w") as f:
        f.write(h + "".join(keep) + body)
    print(sub, len(keep))

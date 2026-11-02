#!/usr/bin/env python3
"""HD-LAYER: split a generated probe of any block kind into one probe per conjunct (after `jBookOk`), keeping only the
node definitions each conjunct reads. The original statement is the conjunction of the parts.
Usage: python3 -I split_any.py SRC.lean OUTDIR   -> OUTDIR/<name>_s<j>.lean. Apache-2.0."""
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
defs, order = {}, []
for b in re.split(r"(?m)^(?=def )", rest[:j]):
    m = re.match(r"def (\S+) :", b)
    if m:
        defs[m.group(1)] = b
        order.append(m.group(1))
st = rest[rest.index("theorem probe :"):]
body = st[st.index("(") + 1:st.index(") = true := by")]
parts = [p.strip() for p in re.split(r"&&\n", body)]
conj = [p for p in parts if not p.startswith("jBookOk")]
ns = re.search(r"namespace (\S+)", head).group(1)
base_ns = ns.rsplit(".", 1)[0]
for k, c in enumerate(conj):
    used = set(re.findall(r"\b[A-Za-z][A-Za-z0-9]*_\d+\b", c))
    keep = [defs[nm] for nm in order if nm in used or re.sub(r"_[01]$", "", nm) in used and nm not in used]
    sub = "%s_s%d" % (name, k)
    h = head.replace("namespace " + ns, "namespace " + base_ns + "." + sub)
    txt = (h + "".join(keep) + "set_option profiler true\nset_option profiler.threshold 1\n\ntheorem probe :\n"
           "    (jBookOk 2 gW jbk &&\n      %s) = true := by\n  decide +kernel\n\nend %s.%s\n" % (c, base_ns, sub))
    open(os.path.join(outdir, sub + ".lean"), "w").write(txt)
    print(sub, len(keep))

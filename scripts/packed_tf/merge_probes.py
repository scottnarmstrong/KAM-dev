#!/usr/bin/env python3
"""HD-LAYER: merge generated probes of one book into one probe (the union of their node definitions, the
conjunction of their blocks), to measure the amortization of the per-process fixed cost.
Usage: python3 -I merge_probes.py OUT.lean SRC1.lean SRC2.lean ...   Apache-2.0."""
import os
import re
import sys

out, srcs = sys.argv[1], sys.argv[2:]
name = os.path.basename(out)[:-5]
head = None
defs, order, conj = {}, [], []
for src in srcs:
    s = open(src).read()
    i0 = s.index("def jbk : JBook where")
    i1 = s.index("\n\n", i0) + 2
    if head is None:
        head = s[:i1]
    rest = s[i1:]
    j = rest.index("set_option profiler true")
    for b in re.split(r"(?m)^(?=def )", rest[:j]):
        m = re.match(r"def (\S+) :", b)
        if m and m.group(1) not in defs:
            defs[m.group(1)] = b
            order.append(m.group(1))
    st = rest[rest.index("theorem probe :"):]
    body = st[st.index("(") + 1:st.index(") = true := by")]
    parts = [p.strip() for p in re.split(r"&&\n", body)]
    conj += [p for p in parts if not p.startswith("jBookOk")]
ns = re.search(r"namespace (\S+)", head).group(1)
nsn = ns.rsplit(".", 1)[0] + "." + name
head = head.replace("namespace " + ns, "namespace " + nsn)
txt = head + "".join(defs[n] for n in order)
txt += ("set_option profiler true\nset_option profiler.threshold 1\n\ntheorem probe :\n    (jBookOk 2 gW jbk &&\n      "
        + " &&\n      ".join(conj) + ") = true := by\n  decide +kernel\n\nend " + nsn + "\n")
open(out, "w").write(txt)
print(name, len(order), "defs", len(conj), "blocks")

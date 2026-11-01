#!/usr/bin/env python3
"""HD-LAYER: copy generated probes onto the balanced-table blocks of `PackedTF/Fast.lean` (`tfCoefOkB`, `jCandB`,
`tfAddOkB`, `tfAffZOkB`, `tfScaleZOkB`, each proved equal to its `Block.lean` twin).
Usage: python3 -I make_fast.py SRCDIR OUTDIR NAME...   -> OUTDIR/<NAME>B.lean. Apache-2.0."""
import os
import re
import sys

src, out, names = sys.argv[1], sys.argv[2], sys.argv[3:]
os.makedirs(out, exist_ok=True)
for n in names:
    f = os.path.join(src, n + ".lean")
    if not os.path.exists(f):
        print("missing", n)
        continue
    s = open(f).read()
    s = s.replace("public import KAM.CertificateSharp.Packed.JetIngest\n",
                  "public import KAM.CertificateSharp.Packed.JetIngest\npublic import KAM.CertificateSharp.PackedTF.Fast\n", 1)
    for a, b in (("tfCoefOk 2 gW jbk", "tfCoefOkB 2 gW jbk"), ("jCand gW jbk", "jCandB gW jbk"),
                 ("tfAddOk 2 gW jbk", "tfAddOkB 2 gW jbk"), ("tfAffZOk 2 gW jbk", "tfAffZOkB 2 gW jbk"),
                 ("tfScaleZOk 2 gW jbk", "tfScaleZOkB 2 gW jbk")):
        s = s.replace(a, b)
    s = re.sub(r"Cell\." + n + r"\b", "Cell." + n + "B", s)
    open(os.path.join(out, n + "B.lean"), "w").write(s)

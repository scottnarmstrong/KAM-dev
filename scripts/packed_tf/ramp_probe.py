#!/usr/bin/env python3
"""HD-LAYER: the ramp probe (`KAM/CertificateSharp/PackedTF/Ramp.lean`, list-walk form) on a full-size node, cut from a
generated coefficient probe (its book and node literals kept, its statement replaced). Measures the kernel cost of
`pcRamp` along both axes: the ramped parts must pass `boxOk` at load 2^(lb+8) (|k| <= 255).
Usage: python3 -I ramp_probe.py SRC.lean NODE OUT.lean  (NODE: a node defined in SRC). Apache-2.0."""
import re
import sys

src, node, out = sys.argv[1], sys.argv[2], sys.argv[3]
s = open(src).read()
s = s.replace("public import KAM.CertificateSharp.PackedTF.Block\n",
              "public import KAM.CertificateSharp.PackedTF.Block\npublic import KAM.CertificateSharp.PackedTF.Ramp\n", 1)
i = s.index("theorem probe")
name = re.search(r"namespace KAM\.CertificateSharp\.PackedTF\.Cell\.(\S+)", s).group(1)
stmt = ("theorem probe :\n    (jBookOk 2 gW jbk && rampKeyOk jbk.Lb 0 255 && rampKeyOk jbk.Lb 1 255 &&\n"
        "      boxOk jbk.Lb (jbk.lb + 8) (rampZ jbk.Lb 0 %s.x.re) &&\n"
        "      boxOk jbk.Lb (jbk.lb + 8) (rampZ jbk.Lb 0 %s.x.im) &&\n"
        "      boxOk jbk.Lb (jbk.lb + 8) (rampZ jbk.Lb 1 %s.x.re) &&\n"
        "      boxOk jbk.Lb (jbk.lb + 8) (rampZ jbk.Lb 1 %s.x.im)) = true := by\n"
        "  decide +kernel\n\nend KAM.CertificateSharp.PackedTF.Cell.%s\n") % (node, node, node, node, name)
open(out, "w").write(s[:i] + stmt)

#!/usr/bin/env python3
"""MAG-PACKED-GATE: the jet chain input of the MAG certificate (`jet_extract_low.py`'s JSON, untrusted tooling).

LG00's extraction reads a landed generator state; MAG has none (only its sofx JSON), so this computes the same JSON
from the packed-gate package with the bit-exact mirror of the landed models that MAG's own tooling uses
(`scripts/spin_orbit/sofx_{arith,model,packed}.py` of main) and MAG's Hamiltonian expression
(`scripts/magnetic/sofx_mag.py` at the pinned `origin/mag-pilot` commit, read into a temporary directory):
  - the program `adv_jet.jet(2, mag_ham_expr())` (the Lean literal `magJet` is emitted from it and checked against
    `magHamExpr.jet` in the kernel), its live slots for the stage's wanted slots (Low: `d1`, `d2`; Full: `v0`, `d1`);
  - the leaves exactly as `jLeaf` computes them: the model at degree 0 (`toDeg`, pi enclosure), the terms without a
    slot on the box dropped into the radius (`supNormUp`), mantissas at scale 2^P: the constants (one slot), the
    actions (`actionModel`), the two angles (`angleModel`, for the packed characters) and the constants of the
    packed characters;
  - the box: an l-infinity box of half-widths (HK, HL) (rectangular: MAG's support is 111 x 65 at 1e-26).
Usage: python3 -I scripts/packed/mag_jet_extract.py DATA OUT.json --stage=Low|Full --box=HK,HL [--rev=0098a0310]
"""
import json
import os
import subprocess
import sys
import tempfile
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
CORE = os.path.abspath(os.path.join(HERE, "..", ".."))
REV = "0098a0310"
P, n = 128, 2


def git(*a):
    return subprocess.run(["git", "-C", CORE] + list(a), check=True, capture_output=True).stdout


def tooling(rev):
    """main's sofx mirror and adv_jet, and mag-pilot's sofx_mag (temporary copy), importable."""
    tmp = tempfile.mkdtemp(prefix="magjet-")
    open(os.path.join(tmp, "sofx_mag.py"), "wb").write(git("show", "%s:scripts/magnetic/sofx_mag.py" % rev))
    sys.path[:0] = [os.path.join(CORE, "scripts", "spin_orbit"), tmp]
    import sofx_arith as SA
    import sofx_model as SM
    import sofx_packed as SP
    import adv_jet
    import sofx_mag
    blob = git("rev-parse", "%s:scripts/magnetic/sofx_mag.py" % rev).decode().strip()
    return SA, SM, SP, adv_jet, sofx_mag, blob


def main():
    opts = dict(a[2:].split("=", 1) for a in sys.argv[1:] if a.startswith("--"))
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    data, out = args[0], args[1]
    stage = opts.get("stage", "Low")
    hk, hl = (int(x) for x in opts["box"].split(","))
    rev = opts.get("rev", REV)
    SA, SM, SP, adv_jet, sofx_mag, blob = tooling(rev)
    d = json.load(open(os.path.join(data, "mag_cert.json")))
    B = SA.FixedB(P)
    W = SM.Weight(F(d["weight"][0]), F(d["weight"][1]))
    pe_ = d["piEnc"]
    pe = SA.PiEnclosure(int(pe_["centre"]), int(pe_["rad"]), int(pe_["machinK"]), int(pe_["machinJ"]))

    def rpoly(x):
        return SM.RealPoly(int(x["zero"]), [(tuple(k), (int(c[0]), int(c[1]))) for k, c in x["half"]])
    e = d["emb"]
    K = SM.Embedding(e["angleDeg"], [rpoly(x) for x in e["angle"]], e["actionDeg"], [rpoly(x) for x in e["action"]])
    J = adv_jet.jet(n, sofx_mag.mag_ham_expr())
    prog = J["prog"]
    d2 = [x for row in J["d2"] for x in row]
    wanted = J["d1"] + d2 if stage == "Low" else [J["v0"]] + J["d1"]
    live = sorted(adv_jet.closure(prog, wanted))
    stop = max(live + wanted) + 1

    def leaf(m, inbox):
        m0 = SM.toDeg(B, W, pe, 0, m)
        kept = [t for t in m0.poly if inbox(t[0])]
        drop = [t for t in m0.poly if not inbox(t[0])]
        rad = B.upAdd(m0.rad, SM.supNormUp(B, W, drop))
        tm = SP.toMants(B, P, kept)
        assert tm is not None
        re, im = tm
        return dict(re=[[list(k), v] for k, v in re], im=[[list(k), v] for k, v in im], rad=rad,
                    dropped=len(drop))

    box = lambda k: abs(k[0]) <= hk and abs(k[1]) <= hl
    unit = lambda k: tuple(k) == (0, 0)
    leaves = {}
    for j in live:
        op = prog[j]
        if op[0] == "const":
            leaves[j] = dict(kind="const", **leaf(SM.constModel(B, n, op[1], op[2], op[3]), unit))
        elif op[0] == "action":
            leaves[j] = dict(kind="action", **leaf(SM.realCompModel(B, n, K.actionDeg[op[1]], K.action[op[1]]), box))
        elif op[0] in ("inv", "sqrt", "exp"):
            sys.exit("MAG's program has no %s operation; this extraction does not handle it" % op[0])
    angles = {str(j): dict(kind="angle", **leaf(SM.realCompModel(B, n, K.angleDeg[j], K.angle[j]), box))
              for j in range(n)}
    consts = {}
    for re_, im_, deg in [(F(0), F(-1), 1), (F(0), F(1), 1), (F(1), F(0), 0)] + \
            [(F(1, m + 1), F(0), 0) for m in range(64)]:
        consts["%s/%s/%d" % (re_, im_, deg)] = dict(kind="const", **leaf(SM.constModel(B, n, re_, im_, deg), unit))

    def fr(q):
        return [q.numerator, q.denominator]

    def op_json(op):
        if op[0] == "const":
            return ["const", fr(F(op[1])), fr(F(op[2])), op[3]]
        if op[0] == "char":
            return ["char", list(op[1])]
        return list(op)
    res = dict(ops=[op_json(op) for op in prog[:stop]], live=live, wanted=wanted,
               leaves={str(j): v for j, v in leaves.items()}, angles=angles, consts=consts,
               weight=dict(rho=fr(W.rho), w=fr(W.w)), stage=stage, cfg="cfg" + stage, H=max(hk, hl), box=[hk, hl],
               jet=dict(v0=J["v0"], d1=J["d1"], d2=J["d2"], prog_len=len(prog)),
               full_prog=[op_json(op) for op in prog],
               source=dict(mag_pilot=git("rev-parse", rev).decode().strip(), sofx_mag_blob=blob,
                           cert_sha256=subprocess.run(["sha256sum", os.path.join(data, "mag_cert.json")],
                                                      capture_output=True, text=True).stdout.split()[0]))
    json.dump(res, open(out, "w"))
    from collections import Counter
    print("stage", stage, "box", (hk, hl), "program", len(prog), "live", len(live), "stop", stop,
          Counter(v["kind"] for v in leaves.values()), "dropped terms", sum(v["dropped"] for v in leaves.values()),
          {j: a["dropped"] for j, a in angles.items()},
          "max leaf radius %.3e" % max(float(F(v["rad"], 2 ** P)) for v in list(leaves.values()) + list(angles.values())))


if __name__ == "__main__":
    main()

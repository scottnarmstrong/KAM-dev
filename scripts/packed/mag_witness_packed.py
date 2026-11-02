#!/usr/bin/env python3
"""MAG-PACKED-GATE: a route A refined witness for the MAG certificate whose frame claims are the packed frame bounds
(untrusted tooling; the kernel re-checks everything).

The packed frame tests (`trFrameLOk`, `trFrameNOk`, `trFrameTOk`) bound each entry by its weighted l1 norm on the
strip (`nb + r`), where the landed tests take the joint corner bound (`rowCornerLeq`, signed exponents at the
strip's vertices). MAG's claims `bL`, `bN`, `bNt`, `bT` are the landed values rounded up (4 significant digits), so
the packed bounds exceed them by 4-7 %. The witness is untrusted input of the certifier: `CertifiedTorus c ωstar`
does not mention it. This recomputes MAG's witness (`scripts/magnetic/mag_witness.py`, the same functions of main's
`scripts/spin_orbit/{v2_r2,v2_q}.py`) with the frame claims replaced by the packed edges rounded UP to 4 significant
digits, the Hamiltonian claims `dh`, `dx`, `d2x`, `d2h` kept from MAG's witness, and checks `okB` and `refinedCore`.
Writes OUT.json and, with a package directory, PKG/MagP/WitnessP.lean (`refClaimP`, `refinedWitP`: MAG's own
witness emitter `mag_sofx_lean.emit_witness`, the definitions renamed into the namespace `MagP`).
Usage: python3 -I scripts/packed/mag_witness_packed.py DATA TORS_PKL OUT.json [PKG]
       python3 -I scripts/packed/mag_witness_packed.py --clean-only IN.json OUT.json
"""
import json
import os
import pickle
import subprocess
import sys
import tempfile
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
CORE = os.path.abspath(os.path.join(HERE, "..", ".."))
sys.set_int_max_str_digits(0)


# fields of MAG's `mag_witness.json` entry that describe MAG's own claims (landed corner-bound frame checks), not
# this witness: moved under `inherited_from_mag` in the JSON (AUDIT-MAG-PACKED-GATE-1 C3)
STALE = ("frameMajorants", "frame_parts", "disp_min")


def clean(res):
    """The JSON record: the stale fields moved under `inherited_from_mag`, and where each claim is checked."""
    r = {k: v for k, v in res.items() if k not in STALE}
    inh = {k: res[k] for k in STALE if k in res}
    ex = dict(res.get("exact", {}))
    if "frame" in ex:
        inh["exact_frame"] = ex.pop("frame")
        r["exact"] = ex
    r["inherited_from_mag"] = dict(note="MAG's mag_witness.json values for MAG's own claims (landed corner-bound "
                                        "frame tests); not about this witness", **inh)
    r["checked"] = dict(frames="kernel: MagP.pkFramesJ (packed frame tests at these claims)",
                        hamClaim="kernel: MagP.magHamClaim (the Hamiltonian claims are MAG's)",
                        refinedCore="kernel: MagP.magRefinedCore",
                        okB="kernel: MagP.magRefinedCore (refinedCore contains Q.okB, V2/RouteARefined.lean:63-68); "
                            "also this script (Python mirror)")
    return r


def main():
    if sys.argv[1] == "--clean-only":          # re-record an existing JSON (no recomputation)
        src, dst = sys.argv[2:4]
        json.dump([clean(json.load(open(src))[0])], open(dst, "w"), indent=1, default=str)
        return
    data, torsp, out = sys.argv[1:4]
    tmp = tempfile.mkdtemp(prefix="magwit-")
    blob = subprocess.run(["git", "-C", CORE, "show", "0098a0310:scripts/magnetic/sofx_mag.py"],
                          check=True, capture_output=True).stdout
    open(os.path.join(tmp, "sofx_mag.py"), "wb").write(blob)
    sys.path[:0] = [os.path.join(CORE, "scripts", "spin_orbit"), tmp]
    import v2_r2 as D
    import v2_q as V
    import sofx_mag as SM
    d = json.load(open(os.path.join(data, "mag_cert.json")))
    old = json.load(open(os.path.join(data, "mag_witness.json")))[0]
    tp = pickle.load(open(torsp, "rb"))
    edges = tp["frames"]["edges"]
    R = {k: F(v) for k, v in old["witness"]["R"].items()}
    newR = dict(R)
    for k, e in (("bL", "L"), ("bN", "N"), ("bNt", "Nt"), ("bT", "T")):
        newR[k] = max(R[k], V.up(float(edges[e]) * (1 + 1e-12), 4))
        assert newR[k] >= edges[e], (k, newR[k], edges[e])
    KP, TH, J = 3, F(1, 8), 20
    p = dict(SM.magParams(0, 0), kappa=SM.KAPPA)
    box = [(F(a), F(b)) for a, b in d["freqBox"]]
    err = F(d["params"]["err"])
    d0 = min(F(1), (p["rho"] - p["rhoInf"]) / 6)
    st = {}
    for s in range(KP):
        st[("d", s)] = V.classical_c(2, 1, J, F(1, 2) ** s * d0)
        st[("b", s)] = V.classical_c(2, 1, J, min(p["rho"] - 6 * d0 * (1 - F(1, 2) ** s), F(1)))
    sc = p["gamma"] ** 4 * d0 ** 4
    g2 = p["gamma"] ** 2 * p["rho"] ** 2
    Xs = V.up(float(2 * err / sc), 3)
    ok, why, w = D.okB_at("refined", p, box, KP, TH, J, Xs, newR, st, detail=True)
    print("okB with the packed frame claims:", ok, why)
    Q = V.refined_num(w, 2, p, box)
    C = V.disp_coefs(Q, 2, p, Xs, False)[0]
    dj = F(d["params"]["disp"])
    disp_ok = C * err <= dj * g2
    print("certificate disp admissible:", disp_ok, float(C * err / g2), float(dj))
    pe = dict(p, err=err, disp=dj)
    fin = V.refinedCore(2, pe, box, dict(w), detail=True)
    print("refinedCore:", fin)
    Xmax = D.max_Xs("refined", p, box, KP, TH, J, newR, st, lo=-30, hi=15, steps=26)
    print("log10 err/threshold: %.2f (MAG's claims: %s)" % (D.lg(err / (Xmax * sc)), old["log10_err_over_thr"]))
    res = dict(old, R=None, okB=ok, why=why, refinedCore=fin, disp=str(dj), log10_err_over_thr=D.lg(err / (Xmax * sc)),
               log10_thr=D.lg(Xmax * sc), packed_frame_edges={k: str(v) for k, v in edges.items()},
               witness=dict(old["witness"], c=[str(w["c"][s]) for s in range(KP)],
                            cbar=[str(w["cbar"][s]) for s in range(KP)], ctail=str(w["ctail"]), sB=str(w["sB"]),
                            sT=str(w["sT"]), sLt=str(w["sLt"]), sN=str(w["sN"]), sNt=str(w["sNt"]), t=str(w["t"]),
                            R={k: str(v) for k, v in newR.items()}))
    json.dump([clean(res)], open(out, "w"), indent=1, default=str)
    print("new R", {k: str(v) for k, v in newR.items()})
    assert ok and disp_ok and (fin is True or (isinstance(fin, (list, tuple)) and fin[0])), "the witness fails"
    if len(sys.argv) > 4:
        pkg = sys.argv[4]
        src = subprocess.run(["git", "-C", CORE, "show", "0098a0310:scripts/magnetic/mag_sofx_lean.py"],
                             check=True, capture_output=True).stdout
        open(os.path.join(tmp, "mag_sofx_lean.py"), "wb").write(src)
        import mag_sofx_lean as ML
        tree = ML.Tree(tmp, "Mag")
        ML.emit_witness(tree, "mag", res)
        t = tree.files["Witness"]
        t = t.replace("namespace KAM.Magnetic.Data.Mag\n", "namespace MagP\n")
        t = t.replace("end KAM.Magnetic.Data.Mag\n", "end MagP\n")
        t = t.replace("def refClaim : RefClaim", "def refClaimP : RefClaim").replace("R := refClaim\n", "R := refClaimP\n")
        t = t.replace("def refinedWit : RefinedWit", "def refinedWitP : RefinedWit")
        t = t.replace("# The magnetic torus: the v2 refined-route witness (generated)",
                      "# The magnetic torus: a refined-route witness at the packed frame bounds (generated)")
        t = t.replace("Generated by `scripts/magnetic/mag_sofx_lean.py`. Do not edit.",
                      "MAG's `mag_sofx_lean.emit_witness` on the witness of `scripts/packed/mag_witness_packed.py`:\n"
                      "the frame claims are the packed frame bounds (MAG-PACKED-GATE). Do not edit.")
        assert "KAM.Magnetic.Data.Mag" not in t and "refinedWitP" in t and "refClaimP" in t
        open(os.path.join(pkg, "MagP", "WitnessP.lean"), "w").write(t)
        print("wrote", os.path.join(pkg, "MagP", "WitnessP.lean"))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""LG00-CERT: write KAM/LG00Cert/Main.lean, the final statement of LG00-CERT (untrusted tooling).

Since LG00-SPLIT the model (LG00's coefficient table, `lg00H11`, the chart, `lg00OmegaStar`) is the hand-maintained
KAM/LG00Cert/Model.lean (owner LG00-PHYS); this script writes only the theorem module, importing the model and the
certificate data.  Usage: python3 -I lg00_emit_main.py [ROOT]
"""
import os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, HERE)
import lg00_lean as LL          # noqa: E402


FINAL = ["  refine ⟨lg00_ham_identity, ?_⟩",
         "  obtain ⟨Kinf, sinf, h⟩ := (lg00_certifiedTorus_iff lg00Cert lg00OmegaStar).mp",
         "    (checkTorusCertificateV2_sound routeV2All lg00_check lg00_freqEncloses lg00_diophantine)",
         "  refine ⟨Kinf, sinf, h, ?_⟩",
         "  have hs : lg00Cert.params.s = 1000001 / 1000000 := by decide +kernel",
         "  have hd : lg00Cert.params.disp = 1 / 10000000000 := by decide +kernel",
         "  have hdisp := h.2.2.2.2.2.2.2.2.2.2",
         "  rw [hs, hd] at hdisp",
         "  rw [hs]",
         "  exact lg00_window (by norm_num) hdisp"]


def emit(root, final=False):
    body = [
        "/-- **A KAM torus of LG00's secular Sun–Jupiter–Saturn model with frequency inside LG00's segment",
        "`Γ′`** (eq. (51)): a torus of LG00's family `T′` (working draft, final approval by the owner; the",
        "body is `sorry` until the kernel run completes).",
        "",
        "1. The certificate's Hamiltonian is exactly LG00's (11) in the chart `Ψ`, scaled by `κ/ℓ`: at every",
        "   real point with positive actions, `lg00Cert.H (θ, a) = (κ/ℓ) H₁₁(ξ(θ, a), η(θ, a))`.",
        "2. There are `K∞`, `s∞` with `lg00TorusWith lg00Cert lg00OmegaStar K∞ s∞` (the landed",
        "   `CertifiedTorus` with its witnesses named, `lg00_certifiedTorus_iff`): an analytic, primary,",
        "   real torus `K∞` on the strip `T_{ρ∞}`, invariant for the flow of `lg00Cert.H` with frequency",
        "   `s∞ ω*` (`1 < s∞ < σ_ω`, `|s∞ ω* − s ω*| ≤ disp`), on the energy level `E₀`, within `disp` of",
        "   the emitted torus; and its physical frequency `ω₂ = (s∞ / s) ω₂,centre` rad/yr (with",
        "   `ω₂,centre = −0.000259234375151694060`; the frequency vector is `ω₂ (r′, 1)`) lies in LG00's",
        "   segment `Γ′`: `|1 + ω₂ / 0.000259234375151694060| ≤ 5·10⁻¹⁰` (eq. (51)).",
        "",
        "It is obtained from a passing kernel check of the v2 certifier at route A refined",
        "(`checkTorusCertificateV2 routeV2All lg00Cert w`, `checkTorusCertificateV2_sound`), with",
        "`FreqEncloses` of the certificate's box and the Diophantine premise `isDiophantine_smul_rP`; the",
        "window follows from the displacement clause with `disp = 10⁻¹⁰` (`|s∞/s − 1| ≤ 2.4·10⁻¹²`). -/",
        "theorem lg00_kamTorus :",
        "    (∀ θ a : Fin 2 → ℝ, (∀ j, 0 < lg00Act a j) →",
        "      lg00Cert.H (fun j => (θ j : ℂ), fun j => (a j : ℂ)) =",
        "        ((((lg00Kappa / lg00Ell : ℚ) : ℝ) * lg00H11 (lg00Xi θ a) (lg00Eta θ a) : ℝ) : ℂ)) ∧",
        "    ∃ (Kinf : (Fin 2 → ℂ) → (Fin 2 → ℂ) × (Fin 2 → ℂ)) (sinf : ℝ),",
        "      lg00TorusWith lg00Cert lg00OmegaStar Kinf sinf ∧",
        "      |1 + (sinf / (lg00Cert.params.s : ℝ)) * (-0.000259234375151694060 : ℝ) /",
        "        0.000259234375151694060| ≤ 5e-10 := by",
    ] + (FINAL if final else ["  sorry"])
    if final:
        body[1:3] = [
            "`Γ′`** (eq. (51)): a torus of the `Γ′` frequency family on the certified level `E₀`. `E₀` is the",
            "certificate's level, not the energy of LG00's Table 3 point: matching that energy (the",
            "confinement theorem's `T′`) is open (LG00-T2).",
            "Proved from the kernel check of `lg00Cert` (`lg00_check`) and LG00-PHYS's identity."]
    imps = ["KAM.LG00Cert.Data.Cert", "KAM.LG00Cert.Model"] + (
        ["KAM.LG00Cert.Final.Check", "KAM.LG00Cert.Final.Freq", "KAM.LG00Cert.Physical.HamIdentity",
         "KAM.CertificateSharp.V2.RouteAll"] if final else [])
    text = LL.module(imps,
                     "# LG00-CERT: the final theorem%s\n\n" % ("" if final else " (DRAFT)") +
                     "A KAM invariant torus of Locatelli–Giorgilli's secular Sun–Jupiter–Saturn Hamiltonian (11)\n"
                     "(Celest. Mech. Dyn. Astron. 78 (2000) 47–74), with frequency inside the segment `Γ′` of LG00\n"
                     "eq. (51), from the certificate `lg00Cert` (`KAM/LG00Cert/Data/Cert.lean`). The model and the\n"
                     "chart are `KAM/LG00Cert/Model.lean`; the binders and the coefficients are mapped to the paper in\n"
                     "`docs/campaign/handoffs/LG00-STATEMENT.md` (audit AUDIT-LG00-STMT-1).\n\n"
                     + ("Proved: the kernel run of LG00-CERT (`KAM/LG00Cert/Final/Check.lean`) and LG00-PHYS's\n"
                        "Hamiltonian identity (this branch is never merged into the library).\n"
                        if final else
                        "DRAFT: `lg00_kamTorus` is `sorry` until the kernel run of LG00-CERT completes (this branch is\n"
                        "never merged into the library; AGENTS rule 4 is waived for this draft by the orchestrator).\n")
                     + "Generated by `scripts/sjs/lg00cert/lg00_emit_main.py`.",
                     body, opens=("KAM", "KAM.Certificate", "KAM.Planetary.LG00", "KAM.CertificateSharp.V2"),
                     cap=800)
    out = [LL.write(root, "KAM.LG00Cert.Main", text)]
    if final:
        orb = open(os.path.join(root, "KAM", "LG00Cert", "Physical", "Orbits.lean")).read()
        concl = orb[orb.index("theorem lg00_physical_orbits"):]
        concl = concl[concl.index("    ∃ (L :"):concl.index(" := by")]
        pbody = ["/-- **LG00's physical orbits on the certified torus**: a real-analytic, period-one torus `L`",
                 "solving Hamilton's equations of LG00's (11) with frequency inside the segment `Γ′` (LG00-PHYS's",
                 "`lg00_physical_orbits` applied to `lg00_kamTorus`). -/",
                 "theorem lg00_physical_torus :"] + concl.split("\n") + ["  := lg00_physical_orbits lg00_kamTorus"]
        out.append(LL.write(root, "KAM.LG00Cert.PhysicalTorus", LL.module(
            ["KAM.LG00Cert.Main", "KAM.LG00Cert.Physical.Orbits"],
            "# LG00-CERT: the physical torus (generated)\n\nThe closed corollary of `lg00_kamTorus` in LG00's\n"
            "physical variables (`KAM/LG00Cert/Physical/Orbits.lean`).", pbody,
            opens=("KAM", "KAM.Certificate", "KAM.Planetary.LG00", "KAM.LG00Cert.Physical"), cap=800)))
    return out


if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if a != "--final"]
    print(emit(args[0] if args else ROOT, final="--final" in sys.argv))

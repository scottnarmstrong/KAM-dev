#!/usr/bin/env python3
"""LG00-CERT: write KAM/LG00Cert/Main.lean, the final statement of T' (untrusted tooling).

The coefficient table of LG00's eq. (11) is transcribed mechanically from scripts/sjs/lg00/lg00_data.py (`H11`, the
printed decimals verbatim, as Lean scientific literals), and the chart constants from lg00_chart.py (the rational
normal-mode matrix Q, I_c = s^2, kappa, ell).  Usage: python3 -I lg00_emit_main.py [ROOT]
"""
import os, sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, "scripts", "sjs", "lg00"))
import lg00_lean as LL          # noqa: E402
import lg00_data as D           # noqa: E402
import lg00_chart as CH         # noqa: E402

S = [F(253, 10000), F(91141, 5000000)]
KAPPA, ELL = F(160000), F(3, 1000)


def q(x):
    x = F(x)
    return "(%d / %d : ℚ)" % (x.numerator, x.denominator) if x.denominator != 1 else "(%d : ℚ)" % x.numerator


def emit(root):
    ch = CH.Chart(KAPPA, ELL, S, 19, form="sqrt")
    Q = ch.Q
    Qi = CH.inv2(Q)
    QiT = [[Qi[j][i] for j in range(2)] for i in range(2)]
    w2 = F(D.GAMMA_P["omega2"])
    scale = KAPPA * w2 / (1 + F(1, 10 ** 6))
    rows = []
    for c, e in D.H11:
        rows.append("(%s, %d, %d, %d, %d)" % (c, e[0], e[1], e[2], e[3]))
    body = [
        "/-! ### LG00's Hamiltonian (11) -/",
        "",
        "/-- **The coefficient table of LG00's eq. (11)** (Locatelli–Giorgilli, Celest. Mech. Dyn.",
        "Astron. 78 (2000) 47–74, Appendix A), verbatim: `(c, i₁, i₂, j₁, j₂)` is the monomial",
        "`c ξ₁^i₁ ξ₂^i₂ η₁^j₁ η₂^j₂`.",
        "The 69 monomials of degrees 2, 4, 6 even in `η`; the additive constant is omitted, as in the paper",
        "(\"it has no influence on the equations of motion\"). Units: AU, year, `G = 1`, solar mass `(2π)²`",
        "(LG00 Table 1). -/",
        "def lg00H11Table : List (ℚ × ℕ × ℕ × ℕ × ℕ) :=",
    ]
    body += LL.wrap("[" + ", ".join(rows) + "]", indent="  ")
    body += [
        "",
        "/-- **LG00's secular Sun–Jupiter–Saturn Hamiltonian (11)** in its variables `(ξ, η)` (LG00 eq. (11):",
        "`ξ` the momenta, `η` the coordinates of the two planets' secular (Poincaré-type) variables). -/",
        "def lg00H11 (ξ η : Fin 2 → ℝ) : ℝ :=",
        "  (lg00H11Table.map fun t => (t.1 : ℝ) * ξ 0 ^ t.2.1 * ξ 1 ^ t.2.2.1 * η 0 ^ t.2.2.2.1 *",
        "    η 1 ^ t.2.2.2.2).sum",
        "",
        "/-! ### The certificate's chart -/",
        "",
        "/-- The time scale `κ` (the certificate's flow is LG00's at time scale `2πκ`). -/",
        "def lg00Kappa : ℚ := %d" % KAPPA,
        "",
        "/-- The action scale `ℓ`. -/",
        "def lg00Ell : ℚ := %s" % q(ELL),
        "",
        "/-- The reference actions `I_c = (s₁², s₂²)`, `s = (253/10000, 91141/5000000)`. -/",
        "def lg00Ic : Fin 2 → ℚ := ![%s, %s]" % (q(ch.Ic[0]), q(ch.Ic[1])),
        "",
        "/-- The normal-mode matrix `Q` (rational: the double-precision diagonalization of the quadratic part",
        "of (11), exactly; any invertible `Q` gives a symplectic change of variables). -/",
        "def lg00Q : Fin 2 → Fin 2 → ℚ :="]
    body += LL.wrap("![![%s, %s], ![%s, %s]]" % (q(Q[0][0]), q(Q[0][1]), q(Q[1][0]), q(Q[1][1])), indent="  ")
    body += ["", "/-- `Q⁻ᵀ` (exact). -/", "def lg00QinvT : Fin 2 → Fin 2 → ℚ :="]
    body += LL.wrap("![![%s, %s], ![%s, %s]]" % (q(QiT[0][0]), q(QiT[0][1]), q(QiT[1][0]), q(QiT[1][1])),
                    indent="  ")
    body += [
        "",
        "/-- The actions `I = I_c + ℓ a` of the certificate's action coordinates `a`. -/",
        "def lg00Act (a : Fin 2 → ℝ) (j : Fin 2) : ℝ := (lg00Ic j : ℝ) + (lg00Ell : ℝ) * a j",
        "",
        "/-- The Cartesian normal-mode variables `X_j = √(2 I_j) cos 2πθ_j` (LG00 eq. (14)). -/",
        "def lg00X (θ a : Fin 2 → ℝ) (j : Fin 2) : ℝ :=",
        "  Real.sqrt (2 * lg00Act a j) * Real.cos (2 * Real.pi * θ j)",
        "",
        "/-- The Cartesian normal-mode variables `Y_j = √(2 I_j) sin 2πθ_j` (LG00 eq. (14)). -/",
        "def lg00Y (θ a : Fin 2 → ℝ) (j : Fin 2) : ℝ :=",
        "  Real.sqrt (2 * lg00Act a j) * Real.sin (2 * Real.pi * θ j)",
        "",
        "/-- The chart `Ψ`, momenta: `ξ = Q⁻ᵀ X`. -/",
        "def lg00Xi (θ a : Fin 2 → ℝ) (i : Fin 2) : ℝ := ∑ k, (lg00QinvT i k : ℝ) * lg00X θ a k",
        "",
        "/-- The chart `Ψ`, coordinates: `η = Q Y`. -/",
        "def lg00Eta (θ a : Fin 2 → ℝ) (i : Fin 2) : ℝ := ∑ k, (lg00Q i k : ℝ) * lg00Y θ a k",
        "",
        "/-! ### The frequency -/",
        "",
        "/-- The certificate's reference frequency `ω* = (κ ω₂ / s) (r′, 1)`: `r′ = rP` is LG00's frequency",
        "ratio on `Γ′` (eq. (51), `rP_eq_moebius`), `ω₂ = −0.000259234375151694060` rad/yr the centre of",
        "LG00's `ω₂` range on `Γ′` (Sect. 4.3), `s = 1 + 10⁻⁶` the certificate's ray scalar. -/",
        "def lg00OmegaStar : Fin 2 → ℝ :=",
        "  fun i => (%s : ℝ) * ![rP, 1] i" % q(scale),
        "",
        "/-! ### The theorem -/",
        "",
        "/-- **A KAM torus of LG00's secular Sun–Jupiter–Saturn model** (T′; DRAFT: the body is `sorry`",
        "until the kernel run completes).",
        "",
        "1. The certificate's Hamiltonian is exactly LG00's (11) in the chart `Ψ`, scaled by `κ/ℓ`: at every",
        "   real point with positive actions, `lg00Cert.H (θ, a) = (κ/ℓ) H₁₁(ξ(θ, a), η(θ, a))`.",
        "2. `CertifiedTorus lg00Cert lg00OmegaStar`: an analytic, primary, real torus `K∞` on the strip",
        "   `T_{ρ∞}`, invariant for the flow of `lg00Cert.H` with frequency `s∞ ω*` (`1 < s∞ < σ_ω`,",
        "   `|s∞ ω* − s ω*| ≤ disp`), on the energy level `E₀`, within `disp` of the emitted torus.",
        "",
        "It is obtained from a passing kernel check of the v2 certifier at route A refined",
        "(`checkTorusCertificateV2 routeV2All lg00Cert w`, `checkTorusCertificateV2_sound`), with",
        "`FreqEncloses` of the certificate's box and the Diophantine premise `isDiophantine_smul_rP`. -/",
        "theorem lg00_kamTorus :",
        "    (∀ θ a : Fin 2 → ℝ, (∀ j, 0 < lg00Act a j) →",
        "      lg00Cert.H (fun j => (θ j : ℂ), fun j => (a j : ℂ)) =",
        "        ((((lg00Kappa / lg00Ell : ℚ) : ℝ) * lg00H11 (lg00Xi θ a) (lg00Eta θ a) : ℝ) : ℂ)) ∧",
        "    CertifiedTorus lg00Cert lg00OmegaStar := by",
        "  sorry",
    ]
    text = LL.module(["KAM.LG00Cert.Data.Cert", "KAM.Planetary.LG00.Frequency",
                      "Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic",
                      "Mathlib.Analysis.SpecialFunctions.Pow.Real"],
                     "# LG00-CERT: the final theorem of T′ (DRAFT)\n\n"
                     "A KAM invariant torus of Locatelli–Giorgilli's secular Sun–Jupiter–Saturn Hamiltonian (11)\n"
                     "(Celest. Mech. Dyn. Astron. 78 (2000) 47–74), at the frequency direction `Γ′` of LG00 eq. (51),\n"
                     "from the certificate `lg00Cert` (`KAM/LG00Cert/Data/Cert.lean`). The binders and the\n"
                     "coefficients are mapped to the paper in `docs/campaign/handoffs/LG00-STATEMENT.md`.\n\n"
                     "DRAFT: `lg00_kamTorus` is `sorry` until the kernel run of LG00-CERT completes (this branch is\n"
                     "never merged into the library; AGENTS rule 4 is waived for this draft by the orchestrator).",
                     body, opens=("KAM", "KAM.Certificate", "KAM.Planetary.LG00"), cap=800)
    return LL.write(root, "KAM.LG00Cert.Main", text)


if __name__ == "__main__":
    print(emit(sys.argv[1] if len(sys.argv) > 1 else ROOT))

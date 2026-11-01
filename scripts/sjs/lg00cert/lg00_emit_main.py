#!/usr/bin/env python3
"""LG00-T2: the frequency module and the torus theorem of a torus (untrusted tooling).

Writes, for LG00_TREE = TP (T', Gamma') or TPP (T'', Gamma''), under the package:
  LG00/<TREE>/Final/Freq.lean   lg00_freqEncloses (the reference frequency in the certificate's box, by the sqrt 5
                                bracket of LG00/Window.lean), lg00_diophantine (isDiophantine_smul_rP / _rPP),
                                lg00_window (the eq. (51) window from the displacement clause, `window_of`)
  LG00/<TREE>/Main.lean         lg00_kamTorus (the statement of docs/campaign/handoffs/LG00-T2-STATEMENT.md),
                                lg00_kamTorusStatement (LG00-CONF's `LG00TorusStatement`), conf_static, conf_hamBounds
The box constants are read from the generated `lg00Box` of LG00/<TREE>/Data/Cert.lean.
Usage: python3 -I lg00_emit_main.py
"""
import os, re, sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import lg00_lean as LL          # noqa: E402

S0 = "((1000001 / 1000000 : ℚ) : ℝ)"
TORI = {
    "TP": dict(name="T′", gam="Γ′", omega="lg00OmegaStar", rdef="rP", A=40910990645045, sign=+1, D=72803604474722,
               C=F(-12961718757584703, 312500312500000), dio="isDiophantine_smul_rP", frac="9 / 40",
               window="lg00WindowTP", w="0.000259234375151694060"),
    "TPP": dict(name="T″", gam="Γ″", omega="lg00OmegaStarPP", rdef="rPP", A=19011945873543, sign=-1, D=33685634671322,
                C=F(-5158159422566943, 125000125000000), dio="isDiophantine_smul_rPP", frac="7 / 100",
                window="lg00WindowTPP", w="0.00025790797112834715"),
}
OPENS = ("KAM", "KAM.Certificate", "LG00", "LG00.Confinement", "KAM.CertificateSharp.V2")
# Final.Freq imports no KAM.CertificateSharp.V2 module, so it must not open that namespace (`unknown namespace`;
# found by kamx-pk-gen, V2-PACKED-GEN 73d2aed2); it uses none of its names
OPENS_FREQ = OPENS[:-1]


def q(x):
    x = F(x)
    return "(%d / %d : ℚ)" % (x.numerator, x.denominator)


def box_names(root):
    s = open(os.path.join(root, *LL.mod("Data.Cert").split(".")) + ".lean").read()
    m = re.search(r"def lg00Box : FreqBox := \[\((\w+), (\w+)\), \(", s)
    assert m, "no lg00Box in Data.Cert"
    return m.group(1), m.group(2)


def gamma_lit(T):
    num, den = (int(x) for x in T["frac"].split(" / "))
    return abs(T["C"]) * F(num, den)


def freq_module(root, T):
    bc, br = box_names(root)
    sq = "+" if T["sign"] > 0 else "-"
    # c < 0: with +√5 the first coordinate decreases in √5 (lower end at sqrt5Hi), with −√5 it increases
    lo_end, hi_end = ("sqrt5Hi", "sqrt5Lo") if T["sign"] > 0 else ("sqrt5Lo", "sqrt5Hi")
    C, om, A, D = q(T["C"]), T["omega"], T["A"], T["D"]
    absC = "(%d / %d : ℝ)" % (-T["C"].numerator, T["C"].denominator)
    body = [
        "/-- **The reference frequency is in the certificate's box.** -/",
        "theorem lg00_freqEncloses : FreqEncloses 2 lg00Cert.freqBox %s := by" % om,
        "  intro i", "  fin_cases i",
        "  · show |%s 0 - ((%s : ℚ) : ℝ)| ≤ ((%s : ℚ) : ℝ)" % (om, bc, br),
        "    have e : %s 0 =" % om,
        "        (%s : ℝ) *" % C,
        "          ((%d %s Real.sqrt 5) / %d) := by" % (A, sq, D),
        "      simp [%s, %s]" % (om, T["rdef"]),
        "    rw [e]", "    have hlo := sqrt5Lo_le", "    have hhi := sqrt5_le_hi",
        "    have n₁ : -%s ≤ %s *" % (br, C),
        "        ((%d %s %s) / %d) - %s := by decide +kernel" % (A, sq, lo_end, D, bc),
        "    have n₂ : %s *" % C,
        "        ((%d %s %s) / %d) - %s ≤ %s := by decide +kernel" % (A, sq, hi_end, D, bc, br),
        "    have n₁' : (-(%s : ℝ)) ≤ (%s : ℝ) *" % (br, C),
        "        ((%d %s (%s : ℝ)) / %d) - (%s : ℝ) := by exact_mod_cast n₁" % (A, sq, lo_end, D, bc),
        "    have n₂' : (%s : ℝ) *" % C,
        "        ((%d %s (%s : ℝ)) / %d) - (%s : ℝ) ≤ (%s : ℝ) := by" % (A, sq, hi_end, D, bc, br),
        "      exact_mod_cast n₂",
        "    push_cast at n₁' n₂' ⊢", "    rw [abs_le]", "    constructor <;> nlinarith",
        "  · show |%s 1 - ((%s : ℚ) : ℝ)| ≤" % (om, C), "      ((0 : ℚ) : ℝ)",
        "    simp [%s]" % om, "",
        "/-- **The Diophantine premise** at the certificate's parameters. -/",
        "theorem lg00_diophantine :",
        "    IsDiophantine (lg00Cert.params.γ : ℝ) (lg00Cert.params.tau : ℝ) %s := by" % om,
        "  have h := %s (%s : ℝ)" % (T["dio"], C),
        "  have hγ : lg00Cert.params.γ = %s := by decide +kernel" % q(gamma_lit(T)),
        "  have hτ : lg00Cert.params.tau = 1 := by decide +kernel",
        "  rw [hγ, hτ]",
        "  have e : (%s : ℝ) =" % q(gamma_lit(T)),
        "      %s * |(%s : ℝ)| := by" % (T["frac"], C),
        "    rw [abs_of_neg (by norm_num)]", "    push_cast", "    norm_num",
        "  rw [e, Nat.cast_one]", "  exact h", "",
        "/-- **The %s window** (LG00 eq. (51)) from the displacement clause:" % T["gam"],
        "`|s∞ − s₀| ≤ disp/|ω*₂| + |s − s₀|`, with the certificate's scalar `s = s₀ λ*` within `10⁻¹²`",
        "of `s₀`. -/",
        "theorem lg00_window {sinf : ℝ}",
        "    (h : ‖sinf • %s - ((lg00Cert.params.s : ℚ) : ℝ) • %s‖ ≤" % (om, om),
        "      ((lg00Cert.params.disp : ℚ) : ℝ)) :",
        "    %s sinf := by" % T["window"],
        "  have hc : %s ≤ ‖%s‖ := by" % (absC, om),
        "    have h1 := norm_le_pi_norm %s 1" % om,
        "    have e : %s 1 = (%s : ℝ) := by" % (om, C),
        "      simp [%s]" % om,
        "    rw [e, Real.norm_eq_abs, abs_of_neg (by norm_num)] at h1",
        "    push_cast at h1", "    linarith",
        "  have hq : |lg00Cert.params.s - 1000001 / 1000000| ≤ (1 / 1000000000000 : ℚ) := by",
        "    decide +kernel",
        "  have hd : lg00Cert.params.disp = 1 / 10000000000 := by decide +kernel",
        "  have hsd : |((lg00Cert.params.s : ℚ) : ℝ) - %s| ≤" % S0,
        "      ((1 / 1000000000000 : ℚ) : ℝ) := by",
        "    exact_mod_cast hq",
        "  rw [hd] at h",
        "  exact window_of (by norm_num) (by norm_num) (by norm_num) hc h hsd (by norm_num)"]
    imps = [LL.mod("Data.Cert"), "LG00.Model", "LG00.Window", "LG00.Confinement.Main"]
    text = LL.module(imps, "# LG00 %s final: the reference frequency (generated)\n\n"
                     "`scripts/sjs/lg00cert/lg00_emit_main.py`: `lg00_freqEncloses`, `lg00_diophantine`, "
                     "`lg00_window`." % T["name"], body, opens=OPENS_FREQ)
    return LL.write(root, LL.mod("Final.Freq"), text)


def statement(T):
    return [
        "    (∀ θ a : Fin 2 → ℝ, (∀ j, 0 < lg00Act a j) →",
        "      lg00Cert.H (fun j => (θ j : ℂ), fun j => (a j : ℂ)) =",
        "        ((((lg00Kappa / lg00Ell : ℚ) : ℝ) * lg00H11 (lg00Xi θ a) (lg00Eta θ a) : ℝ) : ℂ)) ∧",
        "    lg00Cert.params.E0 = lg00Kappa / lg00Ell * lg00EStarQ ∧",
        "    ∃ (Kinf : (Fin 2 → ℂ) → (Fin 2 → ℂ) × (Fin 2 → ℂ)) (sinf : ℝ),",
        "      lg00TorusWith lg00Cert %s Kinf sinf ∧" % T["omega"],
        "      |1 + (sinf / %s) * (-%s : ℝ) /" % (S0, T["w"]),
        "        %s| ≤ 5e-10" % T["w"]]


def main_module(root, T):
    body = [
        "/-- **A KAM torus of LG00's secular Sun–Jupiter–Saturn model (11) on the energy level of LG00's",
        "Table 3 point, with frequency inside LG00's segment `%s`** (eq. (51)): the model-(11) counterpart" %
        T["gam"],
        "of LG00's `%s` (deviation D-CONF-1: LG00's Theorem 1 is stated for their Hamiltonian (19)," % T["name"],
        "truncated at order 70, with the Table 4 data).", "",
        "1. The certificate's Hamiltonian is exactly LG00's (11) in the chart `Ψ`, scaled by `κ/ℓ`.",
        "2. The certificate's energy level is `E₀ = (κ/ℓ) H₁₁(Table 3)`, exactly (`lg00EStarQ`).",
        "3. There are `K∞`, `s∞` with `lg00TorusWith lg00Cert %s K∞ s∞` (the landed" % T["omega"],
        "   `CertifiedTorus`: an analytic, primary, real torus invariant for the flow of `lg00Cert.H` with",
        "   frequency `s∞ ω*`, on the energy level `E₀`), and its physical frequency",
        "   `ω₂ = (s∞/s₀) ω₂,centre` lies in `%s`:" % T["gam"],
        "   `|1 + ω₂/%s| ≤ 5·10⁻¹⁰`." % T["w"], "",
        "Proved from the kernel check of `lg00Cert` at route A refined with the certified sharp sites",
        "(`lg00_check`, `checkTorusCertificateV2_sound`), `lg00Ham_identity`, and the window lemma. -/",
        "theorem lg00_kamTorus :"] + statement(T)[:-1] + [statement(T)[-1] + " := by",
        "  refine ⟨lg00Ham_identity, by decide +kernel, ?_⟩",
        "  obtain ⟨Kinf, sinf, h⟩ := (lg00_certifiedTorus_iff lg00Cert %s).mp" % T["omega"],
        "    (checkTorusCertificateV2_sound routeV2AllS lg00_check lg00_freqEncloses lg00_diophantine)",
        "  exact ⟨Kinf, sinf, h, lg00_window h.2.2.2.2.2.2.2.2.2.2⟩", "",
        "/-- `lg00_kamTorus` in the form of LG00-CONF's assembly. -/",
        "theorem lg00_kamTorusStatement : LG00TorusStatement lg00Cert %s %s :=" % (T["omega"], T["window"]),
        "  ⟨lg00_kamTorus.1, lg00_kamTorus.2.2⟩", "",
        "/-- `checkStatic` of the main check (LG00-CONF TF3). -/",
        "theorem conf_static : checkStatic lg00Cert = true := lg00_checkStatic", "",
        "/-- `checkHamBounds` of the main check (LG00-CONF TF3). -/",
        "theorem conf_hamBounds : checkHamBounds lg00Cert = true := lg00_hamBounds"]
    imps = [LL.mod("Final.Check"), LL.mod("Final.Freq"), "LG00.Physical.HamIdentity",
            "KAM.CertificateSharp.V2.RouteARefinedS"]
    text = LL.module(imps, "# LG00 %s: the torus theorem (generated)\n\n"
                     "The statement of `docs/campaign/handoffs/LG00-T2-STATEMENT.md`;\n"
                     "`scripts/sjs/lg00cert/lg00_emit_main.py`." % T["name"], body, opens=OPENS)
    return LL.write(root, LL.mod("Main"), text)


if __name__ == "__main__":
    T = TORI[LL.TREE]
    print(freq_module(LL.PKG, T))
    print(main_module(LL.PKG, T))

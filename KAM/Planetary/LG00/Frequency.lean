/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.Planetary.LG00.CFCertificate
public import KAM.CertificateSharp.Freq.QuadraticLunar
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The two frequency directions of LG00 are Diophantine with `τ = 1`

LG00's frequency ratios on the curves `Γ'` and `Γ''` are the quadratic surds
`r' = (40910990645045 + √5)/72803604474722` and `r'' = (19011945873543 - √5)/33685634671322`,
the Moebius images `(a + b g)/(c + d g)` of `g = (√5 - 1)/2` of LG00 eq. (51)
(`rP_eq_moebius`, `rPP_eq_moebius`). Their continued fractions are a prefix of `21` (resp. `18`)
partial quotients followed by the golden tail `[1, 1, 1, …]`.

`CF.CFData.isDiophantine` (Legendre's theorem, explicit convergents, golden tail) certifies, by
kernel `decide` on the rational data `rPData`, `rPPData`:

* `(r', 1)` is `(9/40, 1)`-Diophantine (numerically, the infimum of `|k|₁ |k·ω|` is
  `0.2250971845…`, attained at the convergent `15764/28053`);
* `(r'', 1)` is `(7/100, 1)`-Diophantine (numerically, the infimum is `0.0717898080…`, attained
  at the convergent `149/264`).

The constants are near-optimal: the same test fails for `γ = 2251/10000`, resp. `718/10000`, at
the prefix convergents.

`isDiophantine_smul_rP`, `isDiophantine_smul_rPP` transfer the constants to `c • (r, 1)`.
-/

@[expose] public section

namespace KAM.Planetary.LG00

open Real KAM KAM.Planetary.LG00.CF

/-- LG00's frequency ratio on `Γ'`. -/
noncomputable def rP : ℝ := (40910990645045 + Real.sqrt 5) / 72803604474722

/-- LG00's frequency ratio on `Γ''`. -/
noncomputable def rPP : ℝ := (19011945873543 - Real.sqrt 5) / 33685634671322

/-- LG00 eq. (51) on `Γ'`: `r' = (a + b g)/(c + d g)`, `g = (√5 - 1)/2`. -/
theorem rP_eq_moebius :
    rP = (5797287 + 2625484 * ((Real.sqrt 5 - 1) / 2)) /
      (10316626 + 4672209 * ((Real.sqrt 5 - 1) / 2)) := by
  have h5 := sq_sqrt5
  have h1 := one_lt_sqrt5
  rw [rP, div_eq_div_iff (by norm_num) (by nlinarith)]
  linear_combination (4672209 / 2 : ℝ) * h5

/-- LG00 eq. (51) on `Γ''`: `r'' = (a + b g)/(c + d g)`, `g = (√5 - 1)/2`. -/
theorem rPP_eq_moebius :
    rPP = (2899483 + 818219 * ((Real.sqrt 5 - 1) / 2)) /
      (5137345 + 1449732 * ((Real.sqrt 5 - 1) / 2)) := by
  have h5 := sq_sqrt5
  have h1 := one_lt_sqrt5
  rw [rPP, div_eq_div_iff (by norm_num) (by nlinarith)]
  linear_combination (-724866 : ℝ) * h5

/-- The certificate of `r'`: chain of complete quotients, Moebius coefficients `(a, b, c, d)` of
LG00 eq. (51), and `γ = 9/40`. -/
def rPData : CFData where
  A := 40910990645045
  B := 1
  D := 72803604474722
  steps := [
    (0, 40910990645045, -1, 22989372128410),
    (1, 17921618516635, 1, 13970995313042),
    (1, 3950623203593, -1, 1117130408182),
    (3, 599231979047, 1, 321429765122),
    (1, 277802213925, -1, 240096215210),
    (1, 37705998715, 1, 5921552482),
    (6, 2176683823, -1, 800119982),
    (2, 576443859, 1, 415297118),
    (1, 161146741, -1, 62529382),
    (2, 36087977, 1, 20827682),
    (1, 15260295, -1, 11181110),
    (1, 4079185, 1, 1488202),
    (2, 1102781, -1, 817178),
    (1, 285603, 1, 99818),
    (2, 85967, -1, 74038),
    (1, 11929, 1, 1922),
    (6, 397, -1, 82),
    (4, 69, 1, 58),
    (1, 11, -1, 2),
    (4, 3, 1, 2),
    (2, 1, 1, 2)]
  P1 := 5797287
  P0 := 2625484
  Q1 := 10316626
  Q0 := 4672209
  slo := 223606797749978969640917366873127 / 10 ^ 32
  shi := 223606797749978969640917366873128 / 10 ^ 32
  γ := 9 / 40

theorem rPData_check : rPData.check = true := by decide +kernel

/-- The certificate of `r''`, with `γ = 7/100`. -/
def rPPData : CFData where
  A := 19011945873543
  B := -1
  D := 33685634671322
  steps := [
    (0, 19011945873543, 1, 10730214509102),
    (1, 8281731364441, -1, 6391957433338),
    (1, 1889773931103, 1, 558709213558),
    (3, 213646290429, -1, 81696768742),
    (2, 50252752945, 1, 30911126810),
    (1, 19341626135, -1, 12102389662),
    (1, 7239236473, 1, 4330264202),
    (1, 2908972271, -1, 1954180918),
    (1, 954791353, 1, 466500578),
    (2, 21790197, -1, 1017818),
    (21, 416019, 1, 170042),
    (2, 75935, -1, 33910),
    (2, 8115, 1, 1942),
    (4, 347, -1, 62),
    (5, 37, 1, 22),
    (1, 15, -1, 10),
    (1, 5, 1, 2),
    (3, 1, 1, 2)]
  P1 := 2899483
  P0 := 818219
  Q1 := 5137345
  Q0 := 1449732
  slo := 223606797749978969640917366873127 / 10 ^ 32
  shi := 223606797749978969640917366873128 / 10 ^ 32
  γ := 7 / 100

theorem rPPData_check : rPPData.check = true := by decide +kernel

/-- **`(r', 1)` is `(9/40, 1)`-Diophantine** (infimum `0.2250971845…`). -/
theorem isDiophantine_rP : IsDiophantine ((9 / 40 : ℚ) : ℝ) 1 ![rP, 1] := by
  have h := rPData.isDiophantine rPData_check
  have e : surd (rPData.A, rPData.B, rPData.D) = rP := by
    simp only [surd, rPData, rP]
    push_cast
    ring
  rw [e] at h
  exact h

/-- **`(r'', 1)` is `(7/100, 1)`-Diophantine** (infimum `0.0717898080…`). -/
theorem isDiophantine_rPP : IsDiophantine ((7 / 100 : ℚ) : ℝ) 1 ![rPP, 1] := by
  have h := rPPData.isDiophantine rPPData_check
  have e : surd (rPPData.A, rPPData.B, rPPData.D) = rPP := by
    simp only [surd, rPPData, rPP]
    push_cast
    ring
  rw [e] at h
  exact h

/-- The scaled frequency `c • (r', 1)` is `(9/40 |c|, 1)`-Diophantine. -/
theorem isDiophantine_smul_rP (c : ℝ) :
    IsDiophantine (9 / 40 * |c|) 1 (fun i => c * ![rP, 1] i) := by
  have h := KAM.CertificateSharp.isDiophantine_smul isDiophantine_rP c
  rw [show ((9 / 40 : ℚ) : ℝ) = 9 / 40 by norm_num] at h
  exact h

/-- The scaled frequency `c • (r'', 1)` is `(7/100 |c|, 1)`-Diophantine. -/
theorem isDiophantine_smul_rPP (c : ℝ) :
    IsDiophantine (7 / 100 * |c|) 1 (fun i => c * ![rPP, 1] i) := by
  have h := KAM.CertificateSharp.isDiophantine_smul isDiophantine_rPP c
  rw [show ((7 / 100 : ℚ) : ℝ) = 7 / 100 by norm_num] at h
  exact h

end KAM.Planetary.LG00

end

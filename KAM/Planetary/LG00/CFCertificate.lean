/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.Planetary.LG00.ContFrac
public import KAM.CertificateSharp.Freq.QuadraticExact
public import KAM.Frozen.Defs.IsDiophantine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Exact Diophantine constants of surds with a golden tail, by Legendre's theorem

* `isDiophantine_of_convBound`: if every convergent `p/q` (lowest terms) of `ξ` satisfies
  `γ ≤ (q + |p|) |q ξ - p|` and `γ ≤ 1/2`, then `(ξ, 1)` is `(γ, 1)`-Diophantine. A violating
  `k` gives a rational `-k₂/k₁` within `1/(2 q²)` of `ξ`, hence a convergent by Legendre's
  theorem (`Real.exists_rat_eq_convergent`), and `k` is an integer multiple of `(q, -p)`.
* `tail_convBound`: for `ξ = (P₁ φ + P₀)/(Q₁ φ + Q₀)` with `P₁ Q₀ - P₀ Q₁ = ±1` and nonnegative
  coefficients, the convergents `(P₁ F(m+2) + P₀ F(m+1))/(Q₁ F(m+2) + Q₀ F(m+1))` satisfy the bound
  as soon as `γ (3 Q₁ + 2 Q₀) ≤ P₁ + Q₁`.
* `CFData.check` is a computable test (kernel `decide`) of the continued-fraction chain of
  `(A + B√5)/D` down to `φ`, of the Moebius coefficients, of the tail condition and of the bound
  on the finitely many convergents before the tail; `CFData.isDiophantine` is its soundness.
-/

@[expose] public section

namespace KAM.Planetary.LG00.CF

open Real KAM KAM.CertificateSharp
open scoped goldenRatio

/-! ### Legendre's theorem reduces the Diophantine bound to the convergents -/

/-- The convergent bound `γ ≤ (q + |p|) |q ξ - p|` at `c = p/q` in lowest terms. -/
def ConvBound (γ ξ : ℝ) (c : ℚ) : Prop :=
  γ ≤ ((c.den : ℝ) + |(c.num : ℝ)|) * |(c.den : ℝ) * ξ - c.num|

theorem le_of_convBound {γ ξ : ℝ} (hγ : γ ≤ 1 / 2) (h : ∀ n, ConvBound γ ξ (ξ.convergent n))
    {a b : ℤ} (hab : a ≠ 0 ∨ b ≠ 0) : γ ≤ (|(a : ℝ)| + |(b : ℝ)|) * |a * ξ + b| := by
  by_contra hlt
  push Not at hlt
  have hγ0 : 0 < γ := lt_of_le_of_lt (by positivity) hlt
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := by tauto
    have hb1 : (1 : ℝ) ≤ |(b : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hb
    rw [Int.cast_zero, abs_zero, zero_add, zero_mul, zero_add] at hlt
    nlinarith
  set q : ℚ := ((-b : ℤ) : ℚ) / (a : ℚ) with hq_def
  have hden_dvd : (q.den : ℤ) ∣ a := by
    have := Rat.den_dvd (-b) a
    rwa [Rat.divInt_eq_div] at this
  obtain ⟨s, hs⟩ := hden_dvd
  have hdpos : (0 : ℝ) < q.den := by exact_mod_cast q.pos
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact ha (by simpa using hs)
  have hqa : q * a = -b := by
    rw [hq_def]
    push_cast
    field_simp
  have hnum : b = -(q.num * s) := by
    have h1 : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
    have ha2 : (a : ℚ) = q.den * s := by rw [hs]; push_cast; ring
    have h2 : ((b : ℤ) : ℚ) = ((-(q.num * s) : ℤ) : ℚ) := by
      push_cast
      rw [h1]
      linear_combination hqa - q * ha2
    exact_mod_cast h2
  have ha' : (a : ℝ) = q.den * s := by rw [hs]; push_cast; ring
  have hb' : (b : ℝ) = -(q.num * s) := by rw [hnum]; push_cast; ring
  have hs1 : (1 : ℝ) ≤ |(s : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hs0
  have hq : (q : ℝ) = q.num / q.den := Rat.cast_def q
  have hE : |(a : ℝ) * ξ + b| = |(s : ℝ)| * q.den * |ξ - q| := by
    have : (a : ℝ) * ξ + b = s * q.den * (ξ - q) := by
      rw [ha', hb', hq]
      field_simp
      ring
    rw [this, abs_mul, abs_mul, abs_of_pos hdpos]
  have hA : |(a : ℝ)| = |(s : ℝ)| * q.den := by rw [ha', abs_mul, abs_of_pos hdpos]; ring
  have hxq := abs_nonneg (ξ - q)
  have hss : (1 : ℝ) ≤ |(s : ℝ)| * |(s : ℝ)| := by nlinarith
  have h1 : (q.den : ℝ) ^ 2 * |ξ - q| ≤ |(a : ℝ)| * |(a : ℝ) * ξ + b| := by
    rw [hA, hE]
    have h0 : 0 ≤ (q.den : ℝ) ^ 2 * |ξ - q| := by positivity
    calc (q.den : ℝ) ^ 2 * |ξ - q| = 1 * ((q.den : ℝ) ^ 2 * |ξ - q|) := by ring
      _ ≤ (|(s : ℝ)| * |(s : ℝ)|) * ((q.den : ℝ) ^ 2 * |ξ - q|) :=
        mul_le_mul_of_nonneg_right hss h0
      _ = _ := by ring
  have h2 : |(a : ℝ)| * |(a : ℝ) * ξ + b| ≤ (|(a : ℝ)| + |(b : ℝ)|) * |(a : ℝ) * ξ + b| :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (b : ℝ)]) (abs_nonneg _)
  have hleg : |ξ - q| < 1 / (2 * (q.den : ℝ) ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  obtain ⟨n, hn⟩ := Real.exists_rat_eq_convergent hleg
  have hc := h n
  rw [← hn] at hc
  unfold ConvBound at hc
  set T := ((q.den : ℝ) + |(q.num : ℝ)|) * |(q.den : ℝ) * ξ - q.num| with hT_def
  have hT : 0 ≤ T := by positivity
  have e1 : |(a : ℝ)| + |(b : ℝ)| = |(s : ℝ)| * ((q.den : ℝ) + |(q.num : ℝ)|) := by
    rw [hA, hb', abs_neg, abs_mul]
    ring
  have e2 : |(a : ℝ) * ξ + b| = |(s : ℝ)| * |(q.den : ℝ) * ξ - q.num| := by
    rw [← abs_mul, ha', hb']
    congr 1
    ring
  rw [e1, e2] at hlt
  have : (|(s : ℝ)| * |(s : ℝ)|) * T < γ := by
    rw [hT_def]
    linarith
  nlinarith

/-- **Legendre reduction.** If `γ ≤ 1/2` and every convergent of `ξ` satisfies the convergent
bound, then `(ξ, 1)` is `(γ, 1)`-Diophantine. -/
theorem isDiophantine_of_convBound {γ ξ : ℝ} (hγ : γ ≤ 1 / 2)
    (h : ∀ n, ConvBound γ ξ (ξ.convergent n)) : IsDiophantine γ 1 ![ξ, 1] := by
  intro k hk
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.rpow_one, mul_one]
  have hab : k 0 ≠ 0 ∨ k 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hk
    ext i
    fin_cases i
    · simpa using hc.1
    · simpa using hc.2
  have hS : 0 < |(k 0 : ℝ)| + |(k 1 : ℝ)| := by
    rcases hab with h0 | h0
    · have := abs_pos.mpr (Int.cast_ne_zero.mpr h0 : ((k 0 : ℤ) : ℝ) ≠ 0)
      positivity
    · have := abs_pos.mpr (Int.cast_ne_zero.mpr h0 : ((k 1 : ℤ) : ℝ) ≠ 0)
      positivity
  rw [div_le_iff₀ hS, mul_comm]
  exact le_of_convBound hγ h hab

/-! ### The golden tail -/

theorem tail_convBound {P1 P0 Q1 Q0 : ℤ} {γ : ℝ}
    (hdet : P1 * Q0 - P0 * Q1 = 1 ∨ P1 * Q0 - P0 * Q1 = -1)
    (hP1 : 0 ≤ P1) (hP0 : 0 ≤ P0) (hQ1 : 0 < Q1) (hQ0 : 0 ≤ Q0) (hγ0 : 0 ≤ γ)
    (hγ : γ * (3 * Q1 + 2 * Q0) ≤ P1 + Q1) (m : ℕ) :
    ConvBound γ ((P1 * φ + P0) / (Q1 * φ + Q0))
      (((P1 * Nat.fib (m + 2) + P0 * Nat.fib (m + 1) : ℤ) : ℚ) /
        ((Q1 * Nat.fib (m + 2) + Q0 * Nat.fib (m + 1) : ℤ) : ℚ)) := by
  set F2 : ℤ := (Nat.fib (m + 2) : ℤ) with hF2_def
  set F1 : ℤ := (Nat.fib (m + 1) : ℤ) with hF1_def
  have hF1 : 0 < F1 := by rw [hF1_def]; exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hF12 : F1 ≤ F2 := by rw [hF1_def, hF2_def]; exact_mod_cast Nat.fib_le_fib_succ
  have hF2 : 0 < F2 := by omega
  set X : ℤ := Q1 * F2 + Q0 * F1 with hX_def
  set Y : ℤ := P1 * F2 + P0 * F1 with hY_def
  have hX : 0 < X := by positivity
  have hY : 0 ≤ Y := by positivity
  -- `Y/X` is in lowest terms
  have hcopF : IsCoprime F1 F2 := by
    rw [hF1_def, hF2_def, Nat.isCoprime_iff_coprime]
    exact Nat.fib_coprime_fib_succ (m + 1)
  have hcop : IsCoprime Y X := by
    obtain ⟨u, v, huv⟩ := hcopF
    rcases hdet with hd | hd
    · exact ⟨v * Q0 - u * Q1, u * P1 - v * P0, by
        rw [hX_def, hY_def]
        linear_combination huv + (u * F1 + v * F2) * hd⟩
    · exact ⟨-(v * Q0 - u * Q1), -(u * P1 - v * P0), by
        rw [hX_def, hY_def]
        linear_combination huv - (u * F1 + v * F2) * hd⟩
  have hcop' : Nat.Coprime Y.natAbs X.natAbs := Int.isCoprime_iff_gcd_eq_one.mp hcop
  have hnum : ((Y : ℚ) / X).num = Y := Rat.num_div_eq_of_coprime hX hcop'
  have hden : ((((Y : ℚ) / X).den : ℤ) : ℝ) = (X : ℝ) := by
    rw [Rat.den_div_eq_of_coprime hX hcop']
  unfold ConvBound
  rw [hnum]
  push_cast at hden
  rw [hden]
  -- the real estimate
  have hφ1 := one_lt_goldenRatio
  have hφ2 := goldenRatio_lt_two
  have hψ : ψ = 1 - φ := one_sub_goldenConj.symm
  have hF1r : (0 : ℝ) < F1 := by exact_mod_cast hF1
  have hF12r : (F1 : ℝ) ≤ F2 := by exact_mod_cast hF12
  have he : (F2 : ℝ) - φ * F1 = ψ ^ (m + 1) := by
    rw [hF2_def, hF1_def]
    push_cast
    exact Real.fib_succ_sub_goldenRatio_mul_fib (m + 1)
  have he' : (F2 : ℝ) - ψ * F1 = φ ^ (m + 1) := by
    rw [hF2_def, hF1_def]
    push_cast
    exact Real.fib_succ_sub_goldenConj_mul_fib (m + 1)
  set e : ℝ := (F2 : ℝ) - φ * F1 with he_def
  set e' : ℝ := (F2 : ℝ) - ψ * F1 with he'_def
  have he'pos : 0 < e' := by rw [he']; positivity
  have hee : |e| * e' = 1 := by
    rw [← abs_of_pos he'pos, ← abs_mul, he, he', ← mul_pow, goldenConj_mul_goldenRatio,
      abs_pow, abs_neg, abs_one, one_pow]
  have he'le : e' ≤ φ * F2 := by
    rw [he'_def, hψ]
    nlinarith
  have hD : (0 : ℝ) < Q1 * φ + Q0 := by
    have : (0 : ℝ) < Q1 := by exact_mod_cast hQ1
    have : (0 : ℝ) ≤ Q0 := by exact_mod_cast hQ0
    positivity
  have hdet' : |((P1 * Q0 - P0 * Q1 : ℤ) : ℝ)| = 1 := by
    rcases hdet with hd | hd <;> rw [hd] <;> norm_num
  have hdiff : (X : ℝ) * ((P1 * φ + P0) / (Q1 * φ + Q0)) - Y =
      -((P1 * Q0 - P0 * Q1 : ℤ) : ℝ) * e / (Q1 * φ + Q0) := by
    rw [hX_def, hY_def, he_def]
    push_cast
    field_simp
    ring
  rw [hdiff, abs_div, abs_mul, abs_neg, hdet', one_mul, abs_of_pos hD, abs_of_nonneg
    (by exact_mod_cast hY : (0 : ℝ) ≤ Y)]
  -- `γ (Q₁ φ + Q₀) ≤ (X + Y) |e|`
  have hγr : γ * (3 * Q1 + 2 * Q0) ≤ P1 + Q1 := hγ
  have hP1r : (0 : ℝ) ≤ P1 := by exact_mod_cast hP1
  have hP0r : (0 : ℝ) ≤ P0 := by exact_mod_cast hP0
  have hQ1r : (0 : ℝ) < Q1 := by exact_mod_cast hQ1
  have hQ0r : (0 : ℝ) ≤ Q0 := by exact_mod_cast hQ0
  have hea := abs_nonneg e
  have h1 : (P1 + Q1 : ℝ) * F2 ≤ X + Y := by
    rw [hX_def, hY_def]
    push_cast
    nlinarith
  have h2 : 1 ≤ φ * ((F2 : ℝ) * |e|) := by
    calc (1 : ℝ) = |e| * e' := hee.symm
      _ ≤ |e| * (φ * F2) := mul_le_mul_of_nonneg_left he'le hea
      _ = _ := by ring
  have h3 : γ * (Q1 * φ + Q0) * φ ≤ P1 + Q1 := by
    have hφsq : φ * φ = φ + 1 := by rw [← sq, goldenRatio_sq]
    have : (Q1 * φ + Q0) * φ ≤ 3 * Q1 + 2 * Q0 := by nlinarith
    nlinarith
  have hγD : 0 ≤ γ * (Q1 * φ + Q0) := by positivity
  rw [← mul_div_assoc, le_div_iff₀ hD]
  calc γ * (Q1 * φ + Q0) = γ * (Q1 * φ + Q0) * 1 := by ring
    _ ≤ γ * (Q1 * φ + Q0) * (φ * ((F2 : ℝ) * |e|)) := mul_le_mul_of_nonneg_left h2 hγD
    _ = (γ * (Q1 * φ + Q0) * φ) * ((F2 : ℝ) * |e|) := by ring
    _ ≤ (P1 + Q1) * ((F2 : ℝ) * |e|) := by
      apply mul_le_mul_of_nonneg_right h3
      positivity
    _ = ((P1 + Q1 : ℝ) * F2) * |e| := by ring
    _ ≤ (X + Y) * |e| := mul_le_mul_of_nonneg_right h1 hea

/-! ### The finitely many convergents before the tail -/

theorem convBound_of_quadLb {γ rlo rhi : ℚ} {ξ : ℝ} (h1 : (rlo : ℝ) ≤ ξ) (h2 : ξ ≤ rhi) {c : ℚ}
    (hc : γ ≤ ((c.den : ℚ) + |(c.num : ℚ)|) * quadLb rlo rhi c.den (-c.num)) :
    ConvBound γ ξ c := by
  have hlb := quadLb_le h1 h2 (c.den : ℤ) (-c.num)
  rw [show ((c.den : ℤ) : ℝ) * ξ + ((-c.num : ℤ) : ℝ) = (c.den : ℝ) * ξ - c.num by
    push_cast; ring] at hlb
  have hc' : (γ : ℝ) ≤ ((c.den : ℝ) + |(c.num : ℝ)|) * (quadLb rlo rhi c.den (-c.num) : ℝ) := by
    exact_mod_cast hc
  unfold ConvBound
  calc (γ : ℝ) ≤ _ := hc'
    _ ≤ _ := mul_le_mul_of_nonneg_left hlb (by positivity)

/-! ### The rational certificate -/

/-- The rational data of a continued-fraction certificate for `ξ = (A + B√5)/D`. -/
structure CFData where
  /-- The integer part of the numerator of `ξ`. -/
  A : ℤ
  /-- The coefficient of `√5` in the numerator of `ξ`. -/
  B : ℤ
  /-- The denominator of `ξ`. -/
  D : ℤ
  /-- The chain: entries `(aⱼ, Pⱼ₊₁, Qⱼ₊₁, Rⱼ₊₁)`, the partial quotient `aⱼ` and the next
  complete quotient `(Pⱼ₊₁ + Qⱼ₊₁ √5)/Rⱼ₊₁`. -/
  steps : List (ℤ × ℤ × ℤ × ℤ)
  /-- Moebius coefficient: `ξ = (P₁ φ + P₀)/(Q₁ φ + Q₀)`. -/
  P1 : ℤ
  /-- Moebius coefficient `P₀`. -/
  P0 : ℤ
  /-- Moebius coefficient `Q₁`. -/
  Q1 : ℤ
  /-- Moebius coefficient `Q₀`. -/
  Q0 : ℤ
  /-- Lower bound of `√5`. -/
  slo : ℚ
  /-- Upper bound of `√5`. -/
  shi : ℚ
  /-- The certified constant. -/
  γ : ℚ

namespace CFData

variable (d : CFData)

/-- The partial quotients before the golden tail. -/
def quots : List ℤ := d.steps.map Prod.fst

/-- A rational lower bound of `ξ`. -/
def rlo : ℚ := (d.A + d.B * (if 0 ≤ d.B then d.slo else d.shi)) / d.D

/-- A rational upper bound of `ξ`. -/
def rhi : ℚ := (d.A + d.B * (if 0 ≤ d.B then d.shi else d.slo)) / d.D

/-- The enclosure of `√5`. -/
def sqrtOk : Bool :=
  decide (d.slo * d.slo ≤ 5) && decide (0 ≤ d.shi) && decide (5 ≤ d.shi * d.shi)

/-- The Moebius coefficients are those of the partial quotients. -/
def mobOk : Bool :=
  (mob d.quots).p1 == d.P1 && (mob d.quots).p0 == d.P0 && (mob d.quots).q1 == d.Q1 &&
    (mob d.quots).q0 == d.Q0

/-- `(A + B√5)/D = (P₁ φ + P₀)/(Q₁ φ + Q₀)`, with `φ = (1 + √5)/2`. -/
def surdOk : Bool :=
  decide (0 < d.D) && (d.A * (d.Q1 + 2 * d.Q0) + 5 * d.B * d.Q1 == d.D * (d.P1 + 2 * d.P0)) &&
    (d.A * d.Q1 + d.B * (d.Q1 + 2 * d.Q0) == d.D * d.P1)

/-- The tail condition (`tail_convBound`) and `0 ≤ γ ≤ 1/2`. -/
def tailOk : Bool :=
  (d.P1 * d.Q0 - d.P0 * d.Q1 == 1 || d.P1 * d.Q0 - d.P0 * d.Q1 == -1) && decide (0 ≤ d.P1) &&
    decide (0 ≤ d.P0) && decide (0 < d.Q1) && decide (0 ≤ d.Q0) && decide (0 ≤ d.γ) &&
    decide (d.γ ≤ 1 / 2) && decide (d.γ * (3 * d.Q1 + 2 * d.Q0) ≤ d.P1 + d.Q1)

/-- The convergent bound at the convergents before the tail. -/
def prefixOk : Bool :=
  (convList d.quots).all fun c =>
    decide (d.γ ≤ ((c.den : ℚ) + |(c.num : ℚ)|) * quadLb d.rlo d.rhi c.den (-c.num))

/-- The full rational test. -/
def check : Bool :=
  d.sqrtOk && chainOk d.slo d.shi (d.A, d.B, d.D) d.steps &&
    (chainEnd (d.A, d.B, d.D) d.steps == (1, 1, 2)) && d.quots.all (fun a => decide (0 ≤ a)) &&
    d.mobOk && d.surdOk && d.tailOk && d.prefixOk

theorem rlo_le {d : CFData} (hD : 0 < d.D) (hlo : (d.slo : ℝ) ≤ √5) (hhi : √5 ≤ d.shi) :
    (d.rlo : ℝ) ≤ surd (d.A, d.B, d.D) := by
  have hD' : (0 : ℝ) < d.D := by exact_mod_cast hD
  unfold rlo surd
  split_ifs with hB
  · have hB' : (0 : ℝ) ≤ d.B := by exact_mod_cast hB
    push_cast
    exact div_le_div_of_nonneg_right (by nlinarith) hD'.le
  · have hB' : (d.B : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hB).le
    push_cast
    exact div_le_div_of_nonneg_right (by nlinarith) hD'.le

theorem le_rhi {d : CFData} (hD : 0 < d.D) (hlo : (d.slo : ℝ) ≤ √5) (hhi : √5 ≤ d.shi) :
    surd (d.A, d.B, d.D) ≤ d.rhi := by
  have hD' : (0 : ℝ) < d.D := by exact_mod_cast hD
  unfold rhi surd
  split_ifs with hB
  · have hB' : (0 : ℝ) ≤ d.B := by exact_mod_cast hB
    push_cast
    exact div_le_div_of_nonneg_right (by nlinarith) hD'.le
  · have hB' : (d.B : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hB).le
    push_cast
    exact div_le_div_of_nonneg_right (by nlinarith) hD'.le

/-- **Soundness of the continued-fraction certificate.** -/
theorem isDiophantine (h : d.check = true) :
    IsDiophantine (d.γ : ℝ) 1 ![surd (d.A, d.B, d.D), 1] := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hsq, hch⟩, hend⟩, hq⟩, hmob⟩, hsurd⟩, htail⟩, hpre⟩ := h
  -- the enclosure of `√5`
  simp only [sqrtOk, Bool.and_eq_true, decide_eq_true_eq] at hsq
  obtain ⟨⟨h1, h2⟩, h3⟩ := hsq
  have hlo : (d.slo : ℝ) ≤ √5 := Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast h1)
  have hhi : √5 ≤ d.shi :=
    Real.sqrt_le_iff.mpr ⟨by exact_mod_cast h2, by rw [sq]; exact_mod_cast h3⟩
  have h5 := sq_sqrt5
  -- the chain down to `φ`
  have hend' : chainEnd (d.A, d.B, d.D) d.steps = (1, 1, 2) := by simpa using hend
  have hφ : surd (1, 1, 2) = φ := by simp [surd, goldenRatio]
  have hchain : CFChain (surd (d.A, d.B, d.D)) d.quots φ := by
    have := chainOk_sound hlo hhi _ _ hch
    rwa [hend', hφ] at this
  have hq' : ∀ a ∈ d.quots, 0 ≤ a := by simpa using hq
  simp only [mobOk, Bool.and_eq_true, beq_iff_eq] at hmob
  obtain ⟨⟨⟨hp1, hp0⟩, hq1⟩, hq0⟩ := hmob
  simp only [surdOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsurd
  obtain ⟨⟨hD, hs1⟩, hs2⟩ := hsurd
  simp only [tailOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at htail
  obtain ⟨⟨⟨⟨⟨⟨⟨hdet, hP1⟩, hP0⟩, hQ1⟩, hQ0⟩, hγ0⟩, hγ12⟩, hγt⟩ := htail
  -- the Moebius form of `ξ`
  have hξ : surd (d.A, d.B, d.D) = (d.P1 * φ + d.P0) / (d.Q1 * φ + d.Q0) := by
    have hD' : (0 : ℝ) < d.D := by exact_mod_cast hD
    have hQ : (0 : ℝ) < d.Q1 * φ + d.Q0 := by
      have : (0 : ℝ) < d.Q1 := by exact_mod_cast hQ1
      have : (0 : ℝ) ≤ d.Q0 := by exact_mod_cast hQ0
      have := goldenRatio_pos
      positivity
    have hs1' : (d.A : ℝ) * (d.Q1 + 2 * d.Q0) + 5 * d.B * d.Q1 = d.D * (d.P1 + 2 * d.P0) := by
      exact_mod_cast hs1
    have hs2' : (d.A : ℝ) * d.Q1 + d.B * (d.Q1 + 2 * d.Q0) = d.D * d.P1 := by
      exact_mod_cast hs2
    unfold surd
    rw [div_eq_div_iff hD'.ne' hQ.ne', show φ = (1 + √5) / 2 from rfl]
    linear_combination (1 / 2 : ℝ) * hs1' + (1 / 2 : ℝ) * √5 * hs2' +
      (1 / 2 : ℝ) * d.B * d.Q1 * h5
  have hγ12' : ((d.γ : ℚ) : ℝ) ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).mpr hγ12
    push_cast at this
    exact this
  refine isDiophantine_of_convBound hγ12' fun n => ?_
  by_cases hn : n < d.quots.length
  · have hmem := convergent_mem_convList hchain hn
    have hc := List.all_eq_true.mp hpre _ hmem
    rw [decide_eq_true_eq] at hc
    exact convBound_of_quadLb (rlo_le hD hlo hhi) (le_rhi hD hlo hhi) hc
  · obtain ⟨m, rfl⟩ : ∃ m, n = d.quots.length + m := ⟨n - d.quots.length, by omega⟩
    rw [convergent_length_add hchain m, convergent_goldenRatio m]
    have hF1 : (0 : ℚ) < Nat.fib (m + 1) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
    have hF2 : (0 : ℚ) < Nat.fib (m + 2) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
    obtain ⟨-, hden, hev⟩ := cfEval_eq_mob hq' (x := (Nat.fib (m + 2) : ℚ) / Nat.fib (m + 1))
      (by positivity)
    simp only [hp1, hp0, hq1, hq0] at hev hden
    have hdet' : d.P1 * d.Q0 - d.P0 * d.Q1 = 1 ∨ d.P1 * d.Q0 - d.P0 * d.Q1 = -1 := hdet
    have hγ0' : (0 : ℝ) ≤ ((d.γ : ℚ) : ℝ) := by exact_mod_cast hγ0
    have hγt' : ((d.γ : ℚ) : ℝ) * (3 * d.Q1 + 2 * d.Q0) ≤ d.P1 + d.Q1 := by
      exact_mod_cast hγt
    have htl := tail_convBound hdet' hP1 hP0 hQ1 hQ0 hγ0' hγt' m
    rw [← hξ] at htl
    have hrat : cfEval d.quots ((Nat.fib (m + 2) : ℚ) / Nat.fib (m + 1)) =
        (((d.P1 * Nat.fib (m + 2) + d.P0 * Nat.fib (m + 1) : ℤ) : ℚ) /
          ((d.Q1 * Nat.fib (m + 2) + d.Q0 * Nat.fib (m + 1) : ℤ) : ℚ)) := by
      have hQ1q : (0 : ℚ) < d.Q1 := by exact_mod_cast hQ1
      have hQ0q : (0 : ℚ) ≤ d.Q0 := by exact_mod_cast hQ0
      have hX : (0 : ℚ) < d.Q1 * Nat.fib (m + 2) + d.Q0 * Nat.fib (m + 1) := by positivity
      rw [hev]
      push_cast
      field_simp
    rw [hrat]
    exact htl

end CFData

end KAM.Planetary.LG00.CF

end

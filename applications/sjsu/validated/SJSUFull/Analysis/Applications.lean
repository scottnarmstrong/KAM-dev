/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Pass
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
Numerically specialized statements. They reduce the Newtonian initial-value
problem to local pass data. This file does not create that data.
-/
public section
noncomputable section
namespace SJSUAnalysis
open Set
variable {d : ℕ} {κ : ℝ} {c m : Fin 3 → ℝ}

/-- The two-sided conclusion, including an error bound at all vertices. -/
@[expose] def Enclosed (κ : ℝ) (c : Fin 3 → ℝ) (x₀ : State d) (T : ℝ) (N : ℕ)
    (v v' : ℕ → Vertex (Configuration d)) : Prop :=
  ∃ x, x 0 = x₀ ∧ Follows (newton κ c) x (-T) T ∧
    (∀ y, y 0 = x₀ → Follows (newton κ c) y (-T) T → EqOn x y (Icc (-T) T)) ∧
    (∀ t ∈ Icc (-T) T, Apart (x t).1 2 1) ∧
    ∀ i, i ≤ N → ‖x (years i) - (v i).center‖ ≤ 1/10^12 ∧
      ‖x (-(years i)) - flip (v' i).center‖ ≤ 1/10^12

/-- The forward conclusion. -/
@[expose] def ForwardEnclosed (κ : ℝ) (c : Fin 3 → ℝ) (x₀ : State d) (T : ℝ) (N : ℕ)
    (v : ℕ → Vertex (Configuration d)) : Prop :=
  ∃ x, x 0 = x₀ ∧ Follows (newton κ c) x 0 T ∧
    (∀ y, y 0 = x₀ → Follows (newton κ c) y 0 T → EqOn x y (Icc 0 T)) ∧
    (∀ t ∈ Icc 0 T, Apart (x t).1 2 1) ∧
    ∀ i, i ≤ N → ‖x (years i) - (v i).center‖ ≤ 1/10^12

theorem MassTest.gravity {a : Tolerances} (hm : MassTest κ c m a) : κ ∈ Icc (0:ℝ) 40 :=
  ⟨le_trans (by norm_num) hm.gm.1, hm.gm.2⟩

private theorem factor (n : ℕ) : (2:ℝ)/2^n = 2*(1/2^n) := by rw [← mul_div_assoc, mul_one]

theorem planarMillion {z x₀ : State 2}
    {v v' : ℕ → Vertex (Configuration 2)} {j j' : ℕ → PathData 2}
    (hm : MassTest κ c m planarTolerance)
    (hp : Pass κ m z 4000000 v j planarTolerance 11000000 (18/2^60) (24/2^96) (1/2^160))
    (hn : Pass κ m (flip z) 4000000 v' j' planarTolerance 11000000 (18/2^60) (24/2^96) (1/2^160))
    (hx : ‖x₀-z‖ ≤ 1/10^22) :
    Enclosed κ c x₀ 1000000 4000000 v v' := by
  have hc := planarConstants
  rw [factor 160] at hc
  rw [show (1000000:ℝ) = years 4000000 by norm_num [years]]
  exact hc.passes (by decide) hm planarAdmissible (planarRegime hm.gravity hm.exact)
    millionTest (by norm_num) hp hn hx

theorem spatialMillion {z x₀ : State 3}
    {v v' : ℕ → Vertex (Configuration 3)} {j j' : ℕ → PathData 3}
    (hm : MassTest κ c m spatialTolerance)
    (hp : Pass κ m z 4000000 v j spatialTolerance 11000000 (18/2^60) (36/2^96) (1/2^160))
    (hn : Pass κ m (flip z) 4000000 v' j' spatialTolerance 11000000 (18/2^60) (36/2^96) (1/2^160))
    (hx : ‖x₀-z‖ ≤ 5/10^23) :
    Enclosed κ c x₀ 1000000 4000000 v v' := by
  have hc := spatialConstants
  rw [factor 160] at hc
  rw [show (1000000:ℝ) = years 4000000 by norm_num [years]]
  exact hc.passes (by decide) hm spatialAdmissible (spatialRegime hm.gravity hm.exact)
    millionTest (by norm_num) hp hn hx

theorem planarTenMillion {z x₀ : State 2}
    {v : ℕ → Vertex (Configuration 2)} {j : ℕ → PathData 2}
    (hm : MassTest κ c m tenMillionTolerance)
    (hp : Pass κ m z 40000000 v j tenMillionTolerance 110000000 (12/2^60) (24/2^96) (1/2^160))
    (hx : ‖x₀-z‖ ≤ 1/10^25) :
    ForwardEnclosed κ c x₀ 10000000 40000000 v := by
  have hc := tenMillionDesign
  rw [factor 160] at hc
  rw [show (10000000:ℝ) = years 40000000 by norm_num [years]]
  exact hc.forward (by decide) hm tenMillionAdmissible (planarRegime hm.gravity hm.exact)
    tenMillionTest (by norm_num) hp hx

theorem planarBillion {z x₀ : State 2}
    {v : ℕ → Vertex (Configuration 2)} {j : ℕ → PathData 2}
    (hm : MassTest κ c m billionTolerance)
    (hp : Pass κ m z 4000000000 v j billionTolerance 11000000000 (12/2^60) (24/2^104) (1/2^224))
    (hx : ‖x₀-z‖ ≤ 1/10^31) :
    ForwardEnclosed κ c x₀ 1000000000 4000000000 v := by
  have hc := billionDesign
  rw [factor 224] at hc
  rw [show (1000000000:ℝ) = years 4000000000 by norm_num [years]]
  exact hc.forward (by decide) hm billionAdmissible (planarRegime hm.gravity hm.exact)
    billionTest (by norm_num) hp hx

end SJSUAnalysis
end

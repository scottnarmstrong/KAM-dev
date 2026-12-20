/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Assembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-!
The constants 2 for the Lipschitz bound and 1 or 2 for the remainder
are uniform over the allowed masses and all the steps.
-/
public section
noncomputable section
namespace SJSUAnalysis
open Edge Set
variable {d : ℕ} {κ : ℝ} {c : Fin 3 → ℝ} {q : Configuration d}

structure Regime (d : ℕ) (κ : ℝ) (c : Fin 3 → ℝ) (Q : ℝ) : Prop where
  dim : d ≤ 3
  grav : κ ∈ Icc (0:ℝ) 40
  mass : ∀ i, c i ∈ Icc (0:ℝ) (1/1000)
  taylor : (1003/1000 * (120*d / (22/5)^4) +
    2/1000 * (120*d / (11/5)^4 * 4)) ≤ Q

theorem planarRegime (hk : κ ∈ Icc (0:ℝ) 40) (hc : ∀ i, c i ∈ Icc (0:ℝ) (1/1000)) :
    Regime 2 κ c 1 := ⟨by decide,hk,hc,by norm_num⟩

theorem spatialRegime (hk : κ ∈ Icc (0:ℝ) 40) (hc : ∀ i, c i ∈ Icc (0:ℝ) (1/1000)) :
    Regime 3 κ c 2 := ⟨by decide,hk,hc,by norm_num⟩

variable {Q : ℝ}
namespace Regime
variable (h : Regime d κ c Q) (hq : Distances q)
include h hq

omit hq in
private theorem linAux {f : Configuration d} {g : Mutual d} {z : ℝ}
    (hz : 0 ≤ z)
    (hf : ∀ i, ‖f i‖ ≤ 140 / (22/5)^3 * z)
    (hg : ∀ i k, i ≠ k → ‖g i k‖ ≤ 140 / (11/5)^3 * (2*z)) :
    ‖assemble c f g‖ ≤ 2*z := by
  apply (assemble_norm h.mass hf hg).trans
  linarith only [hz]

theorem forceLip {u v : Configuration d} (hu : ‖u‖ ≤ 1/100) (hv : ‖v‖ ≤ 1/100) :
    ‖newton κ c (q+u) - newton κ c (q+v)‖ ≤ 2*‖u-v‖ := by
  rw [newton_def,newton_def,assemble_sub]
  apply linAux h (norm_nonneg _)
  · intro i
    exact (gravity_lip h.dim h.grav (by norm_num) (hq.solarBound i)
      ((norm_le_pi_norm _ i).trans hu) ((norm_le_pi_norm _ i).trans hv)).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm (u-v) i) (by norm_num))
  · intro i k ne
    simp only [Pi.sub_apply,Pi.add_apply,add_sub_add_comm]
    have eq : ‖(u i - u k) - (v i - v k)‖ ≤ 2*‖u-v‖ := by
      rw [show (u i - u k) - (v i - v k) = (u-v) i - (u-v) k by
        simp only [Pi.sub_apply]; abel]
      exact pair_norm _ _ _
    exact (gravity_lip h.dim h.grav (by norm_num) (hq.pairBound ne)
      (pair_small hu i k) (pair_small hv i k)).trans
        (mul_le_mul_of_nonneg_left eq (by norm_num))

theorem operator (u : Configuration d) : ‖newtonJac κ c q u‖ ≤ 2*‖u‖ := by
  unfold newtonJac
  apply linAux h (norm_nonneg _)
  · intro i
    have hh : 22/5 ≤ len (q i) := by linarith only [hq.solarBound i]
    exact (norm_jac h.dim h.grav (by norm_num) hh _).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (by norm_num))
  · intro i k ne
    have hh : 11/5 ≤ len (q i - q k) := by linarith only [hq.pairBound ne]
    exact (norm_jac h.dim h.grav (by norm_num) hh _).trans
      (mul_le_mul_of_nonneg_left (pair_norm _ i k) (by norm_num))

theorem expansion {u : Configuration d} (hu : ‖u‖ ≤ 1/100) :
    ‖newton κ c (q+u) - newton κ c q - newtonJac κ c q u‖ ≤ Q * ‖u‖^2 := by
  rw [newton_def,newton_def,newtonJac,assemble_sub,assemble_sub]
  apply le_trans _ (mul_le_mul_of_nonneg_right h.taylor (sq_nonneg _))
  refine le_trans (assemble_norm (a := 120*d / (22/5)^4 * ‖u‖^2)
    (b := 120*d / (11/5)^4 * (2*‖u‖)^2) h.mass ?_ ?_) (by ring_nf; exact le_rfl)
  · intro i
    exact (gravity_expansion h.dim h.grav (by norm_num) (hq.solarBound i)
      ((norm_le_pi_norm _ i).trans hu)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i) 2) (by positivity))
  · intro i k ne
    simp only [Pi.sub_apply,Pi.add_apply,add_sub_add_comm]
    exact (gravity_expansion h.dim h.grav (by norm_num) (hq.pairBound ne)
      (pair_small hu _ _)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (pair_norm _ i k) 2) (by positivity))
end Regime
end SJSUAnalysis
end

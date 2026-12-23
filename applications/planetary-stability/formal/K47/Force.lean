/-
Copyright (c) 2026. All rights reserved.
Adapted from the SJSU gravitational estimates.
-/
module
public import K47.Assembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr

/-!
The constants 8 for the Lipschitz bound and 80 for the remainder
are uniform over the allowed masses and all the steps.
-/
public section
noncomputable section
namespace K47
open Edge Set
variable {n d : ℕ} {κ : ℝ} {c : Fin n → ℝ} {q : Positions n d}

/-- Bounds on the dimension and the scaled gravitational parameters. -/
structure Regime (d : ℕ) (κ : ℝ) (c : Fin n → ℝ) : Prop where
  dim : d ≤ 3
  grav : κ ∈ Icc (0:ℝ) (1/25)
  mass : MassBound c

namespace Regime
variable (h : Regime d κ c) (hq : Distances q)
include h

theorem taylor :
    6800/5000 * ((3/25)*d / (30/100)^4) +
    1800/5000 * ((3/25)*d / (50/100)^4 * 4) ≤ (80:ℝ) := by
  have hd : (d:ℝ) ≤ 3 := by exact_mod_cast h.dim
  calc
    _ ≤ 6800/5000 * ((3/25)*(3:ℝ) / (30/100)^4) +
          1800/5000 * ((3/25)*(3:ℝ) / (50/100)^4 * 4) := by gcongr
    _ ≤ _ := by norm_num

private theorem linear_aux {f : Positions n d} {g : Mutual n d} {z : ℝ}
    (hz : 0 ≤ z)
    (hf : ∀ i, ‖f i‖ ≤ (7/50) / (30/100)^3 * z)
    (hg : ∀ i k, i ≠ k → ‖g i k‖ ≤ (7/50) / (50/100)^3 * (2*z)) :
    ‖assemble c f g‖ ≤ 8*z := by
  apply (assemble_norm h.mass (by positivity) (by positivity) hf hg).trans
  linarith only [hz]

include hq

theorem force_lip {u v : Positions n d} (hu : ‖u‖ ≤ 1/1000) (hv : ‖v‖ ≤ 1/1000) :
    ‖newton κ c (q+u) - newton κ c (q+v)‖ ≤ 8*‖u-v‖ := by
  rw [newton_def,newton_def,assemble_sub]
  apply linear_aux h (norm_nonneg _)
  · intro i
    exact (gravity_lip h.dim h.grav (by norm_num) (hq.solar_bound i)
      ((norm_le_pi_norm _ i).trans hu) ((norm_le_pi_norm _ i).trans hv)).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm (u-v) i) (by norm_num))
  · intro i k ne
    simp only [Pi.sub_apply,Pi.add_apply,add_sub_add_comm]
    have eq : ‖(u i - u k) - (v i - v k)‖ ≤ 2*‖u-v‖ := by
      rw [show (u i - u k) - (v i - v k) = (u-v) i - (u-v) k by
        simp only [Pi.sub_apply]; abel]
      exact pair_norm _ _ _
    exact (gravity_lip h.dim h.grav (by norm_num) (hq.pair_bound ne)
      (pair_small hu i k) (pair_small hv i k)).trans
        (mul_le_mul_of_nonneg_left eq (by norm_num))

theorem operator (u : Positions n d) : ‖newtonJac κ c q u‖ ≤ 8*‖u‖ := by
  unfold newtonJac
  apply linear_aux h (norm_nonneg _)
  · intro i
    have hh : 30/100 ≤ len (q i) := by linarith only [hq.solar_bound i]
    exact (norm_jac h.dim h.grav (by norm_num) hh _).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (by norm_num))
  · intro i k ne
    have hh : 50/100 ≤ len (q i - q k) := by linarith only [hq.pair_bound ne]
    exact (norm_jac h.dim h.grav (by norm_num) hh _).trans
      (mul_le_mul_of_nonneg_left (pair_norm _ i k) (by norm_num))

theorem expansion {u : Positions n d} (hu : ‖u‖ ≤ 1/1000) :
    ‖newton κ c (q+u) - newton κ c q - newtonJac κ c q u‖ ≤ 80 * ‖u‖^2 := by
  rw [newton_def,newton_def,newtonJac,assemble_sub,assemble_sub]
  apply le_trans _ (mul_le_mul_of_nonneg_right h.taylor (sq_nonneg _))
  refine le_trans (assemble_norm (a := (3/25)*d / (30/100)^4 * ‖u‖^2)
    (b := (3/25)*d / (50/100)^4 * (2*‖u‖)^2) h.mass (by positivity) (by positivity) ?_ ?_)
      (by ring_nf; exact le_rfl)
  · intro i
    exact (gravity_expansion h.dim h.grav (by norm_num) (hq.solar_bound i)
      ((norm_le_pi_norm _ i).trans hu)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i) 2) (by positivity))
  · intro i k ne
    simp only [Pi.sub_apply,Pi.add_apply,add_sub_add_comm]
    exact (gravity_expansion h.dim h.grav (by norm_num) (hq.pair_bound ne)
      (pair_small hu _ _)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (pair_norm _ i k) 2) (by positivity))
end Regime

theorem jac_sub (κ : ℝ) (x u v : Vec d) : jac κ x u - jac κ x v = jac κ x (u-v) := by
  ext i
  simp only [jac,M,dot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib]
  ring

theorem newton_jac_sub (κ : ℝ) (c : Fin n → ℝ) (q u v : Positions n d) :
    newtonJac κ c q u - newtonJac κ c q v = newtonJac κ c q (u-v) := by
  rw [newtonJac,newtonJac,newtonJac,assemble_sub]
  congr 1
  · funext i
    exact jac_sub _ _ _ _
  · funext i k
    simp only [Pi.sub_apply, jac_sub]
    congr 1
    abel

theorem Regime.linear (h : Regime d κ c) (hq : Distances q) (u v : Positions n d) :
    ‖newtonJac κ c q u - newtonJac κ c q v‖ ≤ 8*‖u-v‖ := by
  rw [newton_jac_sub]
  exact h.operator hq (u-v)

end K47
end
end

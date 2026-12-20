/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Vector
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Conversion to the rescaled canonical variables. The physical year t is
related to the Hamiltonian time by τ = l t and κ = l².
-/
public section
noncomputable section
namespace SJSUAnalysis.Canonical
open Edge
variable {d : ℕ} {l μ : ℝ} {ν c : Fin 3 → ℝ}

structure Scaling (l μ : ℝ) (ν c : Fin 3 → ℝ) : Prop where
  time : 0 < l
  small : 0 < μ
  positive : ∀ i, 0 < ν i
  masses : ∀ i, c i = μ * ν i

@[expose] def weighted (c : Fin 3 → ℝ) (v : Configuration d) := ∑ i, c i • v i

/-- Minus the actual barycentric solar velocity. -/
@[expose] def reflex (c : Fin 3 → ℝ) (v : Configuration d) :=
  (1/(1+∑ i, c i)) • weighted c v

@[expose] def momentum (l : ℝ) (ν c : Fin 3 → ℝ) (v : Configuration d) : Configuration d :=
  fun i ↦ (ν i/l) • (v i-reflex c v)

@[expose] def speed (μ : ℝ) (ν : Fin 3 → ℝ) (p : Configuration d) : Configuration d :=
  fun i ↦ (1/ν i) • p i + μ • ∑ j, p j

@[expose] def toCanonical (l : ℝ) (ν c : Fin 3 → ℝ) (x : State d) : State d :=
  (x.1,momentum l ν c x.2)
@[expose] def toPhysical (l μ : ℝ) (ν : Fin 3 → ℝ) (z : State d) : State d :=
  (z.1,l • speed μ ν z.2)

namespace Scaling
variable (h : Scaling l μ ν c)
include h

theorem total : 0 < 1+∑ i, c i := by
  apply add_pos_of_pos_of_nonneg zero_lt_one
  exact Finset.sum_nonneg fun i _ ↦ by
    rw [h.masses i]
    exact mul_nonneg h.small.le (h.positive i).le

theorem remove_reflex (v : Configuration d) :
    ∑ i, c i • (v i - reflex c v) = reflex c v := by
  have he : (1+∑ i, c i) • reflex c v = weighted c v := by
    rw [reflex,smul_smul,mul_one_div_cancel h.total.ne', one_smul]
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul]
  change weighted c v - (∑ i, c i) • reflex c v = _
  rw [← he,add_smul,one_smul,add_sub_cancel_right]

theorem total_momentum (v : Configuration d) :
    μ • (∑ i, momentum l ν c v i) = (1/l) • reflex c v := by
  conv_rhs => rw [← h.remove_reflex v]
  rw [Finset.smul_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [momentum,smul_smul,smul_smul,h.masses]
  congr 1
  ring

theorem speed_eq (v : Configuration d) (i : Fin 3) :
    speed μ ν (momentum l ν c v) i = (1/l) • v i := by
  rw [speed,h.total_momentum,momentum,smul_smul]
  have hi := h.positive i
  have ht := h.time
  rw [show 1/ν i * (ν i/l) = 1/l by field_simp,← smul_add,sub_add_cancel]

theorem reflex_speed (p : Configuration d) :
    reflex c (l • speed μ ν p) = (l*μ) • ∑ i, p i := by
  have eq (i : Fin 3) :
      c i • (l • speed μ ν p i) = (l*μ) • p i + c i • ((l*μ) • ∑ j, p j) := by
    have hi := h.positive i
    rw [speed,smul_add,smul_add,smul_smul,smul_smul,
      show c i*l*(1/ν i) = l*μ by rw [h.masses]; field_simp]
    rw [smul_smul l]
  unfold reflex weighted
  simp only [Pi.smul_apply,eq,Finset.sum_add_distrib,← Finset.smul_sum,← Finset.sum_smul]
  have hsum (x : Vec d) : x + (∑ i, c i) • x = (1 + ∑ i, c i) • x := by rw [add_smul,one_smul]
  rw [hsum,smul_smul,one_div_mul_cancel h.total.ne',one_smul]

theorem inverse (z : State d) :
    toCanonical l ν c (toPhysical l μ ν z) = z := by
  refine Prod.ext rfl ?_
  funext i
  change (ν i/l) • ((l • speed μ ν z.2) i - reflex c (l • speed μ ν z.2)) = z.2 i
  rw [h.reflex_speed,Pi.smul_apply,speed,smul_add,smul_smul l μ,add_sub_cancel_right,
    smul_smul,smul_smul]
  have hi := h.positive i
  have ht := h.time
  rw [show ν i/l*l*(1/ν i) = 1 by field_simp,one_smul]

end Scaling
end SJSUAnalysis.Canonical
end

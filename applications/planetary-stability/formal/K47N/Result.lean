/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47N.Connect
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Continuous physical consequences of a verified path from the epoch

A half tick is 1/2048 of a Julian year. The bound on elapsed time
keeps the integration within the budget used for the 250-year test.
-/

@[expose] public section
noncomputable section
namespace K47N
open K47 K47.Log K47.Log.Binary K47.Barycentric K47.Packed Set

def Motion (x₀ : State 3) (T : ℝ) : Prop :=
  ∃ u : ℝ → Phase 4 3, u 0 = embed Data.masses x₀ ∧
    Follows (absolute (256^2*Data.kappa) Data.masses) u 0 T ∧
    (∀ v, v 0 = embed Data.masses x₀ →
      Follows (absolute (256^2*Data.kappa) Data.masses) v 0 T → EqOn u v (Icc 0 T)) ∧
    ∀ t ∈ Icc 0 T, barycenter Data.masses (u t).1 = 0 ∧
      barycenter Data.masses (u t).2 = 0 ∧ InBands (relative (u t).1)

variable {n d : ℕ}

theorem cost_le (cap : d ≤ 512000) :
    runBudget.C * (1/10^24 + stateUnit) + (256*((d:ℝ)/2048)) * runBudget.rate ≤
      runBudget.R := by
  apply le_trans _ capacity
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (Budget.rate_nonneg admissible)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2048)]
  norm_num
  exact_mod_cast cap

theorem Verified.inertial (h : Verified n d) (cap : d ≤ 512000)
    (x₀ : State 3) (box : ‖x₀ - initial‖ ≤ 1/10^24) : Motion x₀ (d/2048) := by
  obtain ⟨r,good⟩ := h.good
  have trace := good.trace_test
  have check := trace.checked admissible valid
  have finish : trace.mesh.time n = 256*((d:ℝ)/2048) := by
    simpa using trace.finish
  have loc (i : ℕ) (hi : i < n) (t : ℝ) (ht : t ∈ Icc 0 (trace.mesh.width i)) :
      NominalBands ((trace.mesh.arc i).state t).1 := by
    rw [trace.width,good.width hi] at ht
    exact Piece.nominal_bands (good.steps i hi) ht
  obtain ⟨x,ini,ode,unique,away,_,tube⟩ := physical_confinement
    check trace.initial finish trace.distances
    admissible (cost_le cap) x₀ box
  obtain ⟨u,h₀,du,uniq,rest⟩ := reconstruct Data.parameters.mass ini ode unique away
  refine ⟨u,h₀,du,uniq,fun t ht ↦ ⟨(rest t ht).1,(rest t ht).2.1,?_⟩⟩
  have rel : Follows acceleration (fun t ↦ observe (u t)) 0 (d/2048) :=
    map_orbit (relativeMap 3) (relative_law _ _) du
  have eq := unique _ ((congrArg observe h₀).trans (observe_embed _ _)) rel
  have hq : (x t).1 = relative (u t).1 := congrArg Prod.fst (eq ht)
  rw [← hq]
  have inside : 256*t ∈ Icc 0 (trace.mesh.time n) :=
    ⟨mul_nonneg (by norm_num) ht.1,
      by rw [finish];exact mul_le_mul_of_nonneg_left ht.2 (by norm_num)⟩
  obtain ⟨i,hi,s,hs,date⟩ := Mesh.locate check.start check.increasing check.positive inside
  have close := (tube i hi s hs).trans_lt
    (show runBudget.reach < 8/10^12 by norm_num [runBudget,Budget.reach,stateUnit])
  rw [← date,show 256*t/256 = t by ring] at close
  exact (loc i hi s hs).near close

theorem Verified.epoch (h : Verified n d) (cap : d ≤ 512000) :
    Motion initial (d/2048) :=
  h.inertial cap initial (by rw [sub_self,norm_zero]; norm_num)

end K47N
end
end

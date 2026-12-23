/-
Copyright (c) 2026. All rights reserved.
-/
module
public import Turn.Count
public import Shells
public import K47N.BulkProof
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The spatial five-body orbit and its transverse section counts

Positions in quarter AU, velocities in quarter AU per Julian year. The
crossing dates in Observed use the time variable 256 times elapsed years.
-/
@[expose] public section
noncomputable section
namespace K47N.Turn
open K47 K47.Log K47.Log.Binary K47.Barycentric K47.Packed Set

def Survey (x₀ : State 3) (T : ℝ) (k : Tally) : Prop :=
  ∃ u : ℝ → Phase 4 3, u 0 = embed Table7.ratios x₀ ∧
    Follows (absolute Table7.central Table7.ratios) u 0 T ∧
    (∀ v, v 0 = embed Table7.ratios x₀ →
      Follows (absolute Table7.central Table7.ratios) v 0 T → EqOn u v (Icc 0 T)) ∧
    (∀ t ∈ Icc 0 T, barycenter Table7.ratios (u t).1 = 0 ∧
      barycenter Table7.ratios (u t).2 = 0 ∧ Circumbinary (relative (u t).1) ∧
      Shells (relative (u t).1)) ∧
    Observed (fun t ↦ observe (u t)) T k

variable {k : Tally} {x₀ : State 3} {T : ℝ} {n d : ℕ}

theorem Survey.stable (h : Survey x₀ T k) : Stable x₀ T := by
  unfold Survey at h
  rw [Table7.mass_ratios,Table7.gravity] at h
  obtain ⟨u,h₀,ode,unique,safe,_⟩ := h
  exact ⟨u,h₀,ode,unique,fun t ht ↦
    ⟨(safe _ ht).1,(safe _ ht).2.1,(safe t ht).2.2.1⟩⟩

theorem marked_orbit {r : Tape} (good : r.Good n d) (mk : Marked r n k)
    (duration : d ≤ 512000) (box : ‖x₀ - initial‖ ≤ 1/10^24) :
    Survey x₀ (d/2048) k := by
  have trace := good.trace_test
  have check := trace.checked admissible Binary.valid
  have finish : trace.mesh.time n = 256*((d:ℝ)/2048) := by
    simpa using trace.finish
  have loc (i : ℕ) (hi : i < n) (t : ℝ) (ht : t ∈ Icc 0 (trace.mesh.width i)) :
      NominalBands ((trace.mesh.arc i).state t).1 := by
    rw [trace.width,good.width hi] at ht
    exact Piece.nominal_bands (good.steps i hi) ht
  obtain ⟨x,ini,ode,unique,away,vertex,tube⟩ := physical_confinement
    check trace.initial finish trace.distances admissible (cost_le duration) x₀ box
  obtain ⟨u,h₀,du,uniq,rest⟩ := reconstruct Data.parameters.mass ini ode unique away
  have rel : Follows acceleration (fun t ↦ observe (u t)) 0 (d/2048) :=
    map_orbit (relativeMap 3) (relative_law _ _) du
  have eq := unique _ ((congrArg observe h₀).trans (observe_embed _ _)) rel
  have safe (t : ℝ) (ht : t ∈ Icc 0 ((d:ℝ)/2048)) : InBands (relative (u t).1) := by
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
  unfold Survey
  rw [Table7.mass_ratios,Table7.gravity]
  refine ⟨u,h₀,du,uniq,?_,count_all good mk finish rel safe ?_⟩
  · intro t ht
    have s := circumbinary (safe t ht)
    exact ⟨(rest t ht).1,(rest t ht).2.1,s,s.shells⟩
  · intro j hj
    have time : trace.mesh.time j / 256 ∈ Icc 0 ((d:ℝ)/2048) := by
      refine ⟨div_nonneg (check.nonneg hj) (by norm_num),?_⟩
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 256),mul_comm]
      exact (check.mono hj le_rfl).trans_eq finish
    change ‖scale (1/256) (observe (u (trace.mesh.time j / 256))) -
      (trace.mesh.node j).center‖ ≤ _
    have same : x (trace.mesh.time j / 256) = observe (u (trace.mesh.time j / 256)) := eq time
    rw [← same]
    exact vertex j hj

theorem Counted.orbit {j : ℕ} {v w : Node} (a : Counted Bulk.test 0 j n v w k)
    (length : j ≤ 256000) (x₀ : State 3) (box : ‖x₀ - Table7.state‖ ≤ 1/10^24) :
    Survey x₀ (j/1024) k := by
  obtain ⟨r,good,mk⟩ := (a.walk Bulk.correct).good (a.anchored rfl)
  rw [Table7.at_epoch] at box
  have h := marked_orbit good mk (by omega) box
  rw [Nat.sub_zero,Nat.cast_mul,Nat.cast_ofNat,show 2*(j:ℝ)/2048 = j/1024 by ring] at h
  exact h

end K47N.Turn
end
end

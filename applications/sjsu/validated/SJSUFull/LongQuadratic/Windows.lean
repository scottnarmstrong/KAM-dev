/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Long.Observed
public import SJSUFull.Quadratic.Axis
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
Leave room for a displacement of up to 10⁻⁷ at a vertex. The stricter
observation windows in the long test already have sufficient margin.
-/

public section
noncomputable section
namespace SJSUQuadratic.Long
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.Edge SJSUAnalysis.PlanarRecords
open SJSUAnalysis.PlanarModel SJSUAnalysis.Canonical SJSURational Orbits
open SJSULong.Observed

@[expose] def inner (i : Fin 3) : Band :=
  let b := vertices i
  ⟨b.lo+1/10000,b.hi-1/10000,b.emin+2/100000,b.emax-2/100000⟩

theorem innerFits (i : Fin 3) : Fits (windows i) (inner i) := by
  fin_cases i <;> constructor <;>
    norm_num [inner,windows,SJSULong.Observed.window,three,vertices,Grid.lower,Grid.upper]

theorem expanded (i : Fin 3) : enlarge (inner i) = vertices i := by
  simp [enlarge,inner]

theorem upperLimit (i : Fin 3) : (inner i).hi ≤ 20 := by
  fin_cases i <;> norm_num [inner,three,vertices]

theorem atVertex {κ : ℝ} {c : Fin 3 → ℝ} {N : ℕ}
    {v : ℕ → Vertex (Configuration 2)} {i : ℕ} {z : State 2}
    (h : VertexReadings κ c windows N v) (hp : Physical κ c)
    (hi : i ≤ N) (hz : ‖z-(v i).center‖ ≤ tol) :
    Orbital.Bounded κ c vertices z := by
  intro k
  obtain ⟨η,ψ,hobs,ha,he⟩ := h i hi k
  have hs := h.nodes (by decide) hp innerFits i hi (v i).center (by
    rw [sub_self,norm_zero]; norm_num)
  have hc := close_of_obs (x := z.1 k) (y := z.2 k) hobs
    ((norm_le_pi_norm (z-(v i).center).1 k).trans ((fstNorm _).trans hz))
    ((norm_le_pi_norm (z-(v i).center).2 k).trans ((sndNorm _).trans hz))
  rw [← expanded k]
  exact hc.within (hp.planet k).1 (upperLimit k) (hs k)

end SJSUQuadratic.Long
end

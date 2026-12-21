/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shear.Accuracy
public import SJSUFull.Shear.Result
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The obstruction for the ordinary linear chain, assuming the prescribed
physical bands along the central orbit. No measured tangent values or
derivatives of a flow map are assumed.
-/

public section
noncomputable section
namespace SJSUShear
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.PlanarRecords
open SJSUAnalysis.Edge PlanarSummary Set

variable {T : ℕ} {κ ε D U V ρ : ℝ} {c : Fin 3 → ℝ} {x : ℝ → State 2}
variable {v : ℕ → Vertex (Configuration 2)} {j : ℕ → Jet (Configuration 2)}
variable {B C r : ℕ → ℝ}

private theorem stellar (i : Fin 3) : (9:ℝ)/2 ≤ (bands i).peri := by
  fin_cases i <;> norm_num [bands,three,asBand,targetJ,targetS,targetU,Band.peri]

private theorem betweenPlanets (i k : Fin 3) (hne : i ≠ k) : 3 ≤ separation bands i k := by
  fin_cases i <;> fin_cases k
  all_goals first
    | exact (hne rfl).elim
    | norm_num [separation,bands,three,asBand,targetJ,targetS,targetU,Band.peri,Band.apo,
        max_def]

theorem distances (motion : Motion κ c x 0 T) (hb : InBands κ c x 0 T)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) : SJSUAnalysis.Distances (x t).1 := by
  have hr (k : Fin 3) := ((hb t ht k).guarded (finalAllowed k)).radii
    (finalAllowed k) (motion.physics.pos k) (motion.positive t ht k)
  constructor
  · intro i
    rw [← len_sq]
    nlinarith [(stellar i).trans (hr i).1]
  · intro i k ne
    rw [← len_sq]
    nlinarith [(betweenPlanets i k ne).trans (pair_distance hr i k)]

/-- A necessary condition for this linear chain with all radii in physical
units. The bound concerns this scalar proof, not the maximal stable set. -/
theorem ceiling (ht : 2000 ≤ T) (motion : Motion κ c x 0 T) (hb : InBands κ c x 0 T)
    (masses : ∀ i, c i ≤ 1/1000)
    (chain : Chain (newton κ c) (4*T) v j B C r ε D 1 U V)
    (caps : Caps B C T) (prec : Precision (T:ℝ)⁻¹ ε D U V)
    (init : ‖x 0 - (v 0).center‖ ≤ U) (hp : 0 ≤ ρ) (input : ρ * C 0 ≤ r 0) :
    ρ < 400/(T:ℝ)^3 := by
  have reg := planarRegime (κ := κ) ⟨le_trans (by norm_num) motion.physics.solar.1,
    motion.physics.solar.2⟩ (c := c) (fun i ↦ ⟨motion.physics.mass i,masses i⟩)
  obtain ⟨P,inv⟩ := inverses chain
  have he : SJSUAnalysis.years (4*T) = T := by
    unfold SJSUAnalysis.years
    push_cast
    ring
  have hx : Follows (newton κ c) x 0 (SJSUAnalysis.years (4*T)) := he.symm ▸ motion.follows
  have hd : ∀ t ∈ Icc 0 (SJSUAnalysis.years (4*T)), SJSUAnalysis.Distances (x t).1 := by
    rw [he]
    exact distances motion hb
  have good := accuracy chain caps (Scale.inv ht) prec reg inv hx init hd
  exact planar ht motion hb (frameOfChain chain caps inv) good
    (recurrence chain prec.positions.1 hp input)

end SJSUShear
end
